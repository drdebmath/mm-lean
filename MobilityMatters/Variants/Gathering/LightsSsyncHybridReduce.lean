module

public import MobilityMatters.Variants.Gathering.LightsSsyncHybridDefs
public import MobilityMatters.Variants.Gathering.TwoColourAwareSegment

@[expose] public section

/-!
# gathering/lights-ssync: a two-colour reduction to Algorithm 1 under non-rigid SSYNC (hub task 915)

[Terai2023Gathering] Lemma 8 (p.14, ElectOneLDS, chirality needed in SSYNC; non-rigid case only
sketched): from every start with all lights A, some pre-rule brings every fair SSYNC run of the
hybrid program (non-rigid moves, `δ = 1`) to an onLDS invariant configuration (`Inv`) or a
singleton-A configuration. Any correct pre-rule is acceptable (it need not be ElectOneLDS); it may
use both colours and the chirality (`Equivariant` only asks orientation-preserving frames).
-/

namespace MobilityMatters.Survey.Gathering.LightsSsyncHybrid

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Schedule MobilityMatters.Assemble.Plane MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Problems MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.TwoColourAwareNative
open MobilityMatters.Variants.Gathering.TwoColourProgram

/-! ### The rule -/

/-- A configuration of the two-colour program. -/
abbrev RdCfg (n : ℕ) := Variants.Gathering.TwoColourProgram.Config n

/-- `x` is a diametral point of `S`: one end of a longest pair of `S`. -/
def rdDiam (S : Finset P) (x : P) : Prop :=
  ∃ y ∈ S, ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ dist x y

/-- The diametral points of `S`. -/
noncomputable def rdE (S : Finset P) : Finset P := S.filter (rdDiam S)

/-- The centroid of a finite set of points (each point counted once). -/
noncomputable def rdCent (T : Finset P) : P := ((T.card : ℝ)⁻¹) • ∑ y ∈ T, y

/-- `h` is a hub of `S`: it lies in every longest pair of `S`. -/
def rdHub (S : Finset P) (h : P) : Prop :=
  h ∈ S ∧ ∀ p ∈ S, ∀ q ∈ S, (∀ u ∈ S, ∀ w ∈ S, dist u w ≤ dist p q) → p = h ∨ q = h

/-- The diameter of a finite set: the length of its classical longest pair. -/
noncomputable def rdD (S : Finset P) : ℝ := dist (longestPair S).1 (longestPair S).2

/-- **The pre-rule** on the set `S` of occupied points, for a robot at `x` with colour `col`.
With `E` the diametral points of `S` and `c` the centroid of `E`:
(A) `c` occupied: the robots at `c` keep their colour, the others turn B, nobody moves;
(B) `c` free, some point not diametral: the robots off `E` move to `c`, the others stay;
(C) all points diametral and a hub `h`: the robots at `h` keep their colour, the others turn B;
(D) otherwise: every robot moves to `c`.
The rule reads only distances and centroids, so every similarity frame (with or without
reflection) reads it the same way; the chirality of the model is not needed.

| source | Lean | status |
|---|---|---|
| [Terai2023Gathering] Lemma 8 p.14 (reduction to onLDS before Algorithm 1 p.15; any correct rule, the source's ElectOneLDS is not used) | `exists_reducer` (global rule `rdRule`, local rule `rdLocal`) | PROVED |
| frame invariance (every frame, in particular the chirality frames) | `rd_equivariant` | PROVED |
| phases (A), (C): election by colours with frozen positions (fairness) | `rd_typeE_goal` | PROVED |
| phase (B): fixed centre, fairness | `rd_phaseB_goal` | PROVED |
| phase (D): potential `(n·D, number of points)` | `rd_phaseD_step`, `rd_typeM` | PROVED |
-/
noncomputable def rdRuleS (S : Finset P) (x : P) (col : Fin 2) : Fin 2 × P :=
  if rdCent (rdE S) ∈ S then (if x = rdCent (rdE S) then col else B, x)
  else if ¬ S ⊆ rdE S then (col, if x ∈ rdE S then x else rdCent (rdE S))
  else if ∃ h, rdHub S h then (if rdHub S x then col else B, x)
  else (col, rdCent (rdE S))

/-- The global reading of the pre-rule. -/
noncomputable def rdRule : GlobalRule := fun a b x col => rdRuleS (a ∪ b) x col

/-- The pre-rule on local data: the same formula, read in the robot's frame. -/
noncomputable def rdLocal : LocalRule := fun x col a b => rdRuleS (a ∪ b) x col

/-! ### Frames -/

/-- Comparing two distances in a frame is comparing them globally. -/
theorem rd_dist_image (F : Frame) (p q x y : P) :
    dist (F.toLocal p) (F.toLocal q) ≤ dist (F.toLocal x) (F.toLocal y) ↔
      dist p q ≤ dist x y := by
  rw [Frame.dist_toLocal, Frame.dist_toLocal]
  constructor
  · intro h
    exact le_of_mul_le_mul_left h F.scale_pos
  · intro h
    exact mul_le_mul_of_nonneg_left h F.scale_pos.le

/-- The linear part of a frame. -/
noncomputable def rdLin (F : Frame) (v : P) : P :=
  WithLp.toLp 2 (F.scale • F.R.mulVec (WithLp.ofLp v))

theorem rd_toLocal_eq (F : Frame) (x : P) : F.toLocal x = rdLin F (x - F.origin) := rfl

theorem rdLin_add (F : Frame) (u v : P) : rdLin F (u + v) = rdLin F u + rdLin F v := by
  apply WithLp.ofLp_injective
  simp only [rdLin, WithLp.ofLp_add, WithLp.ofLp_toLp, Matrix.mulVec_add, smul_add]

theorem rdLin_smul (F : Frame) (r : ℝ) (u : P) : rdLin F (r • u) = r • rdLin F u := by
  apply WithLp.ofLp_injective
  simp only [rdLin, WithLp.ofLp_smul, WithLp.ofLp_toLp, Matrix.mulVec_smul, smul_comm F.scale r]

theorem rdLin_zero (F : Frame) : rdLin F 0 = 0 := by
  simpa using rdLin_smul F 0 0

theorem rdLin_sum (F : Frame) (T : Finset P) (f : P → P) :
    rdLin F (∑ y ∈ T, f y) = ∑ y ∈ T, rdLin F (f y) := by
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, rdLin_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, rdLin_add, ih]

/-- A frame maps the centroid of a set to the centroid of the image. -/
theorem rdCent_image (F : Frame) {T : Finset P} (hT : T.Nonempty) :
    rdCent (T.image F.toLocal) = F.toLocal (rdCent T) := by
  have hinj := toLocal_injective F
  have hk : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_pos.ne'
  unfold rdCent
  rw [Finset.card_image_of_injective T hinj, Finset.sum_image hinj.injOn]
  simp only [rd_toLocal_eq]
  rw [← rdLin_sum F T (fun x => x - F.origin), ← rdLin_smul, Finset.sum_sub_distrib,
    Finset.sum_const, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ T.card F.origin, smul_smul,
    inv_mul_cancel₀ hk, one_smul]

theorem rdDiam_image (F : Frame) (S : Finset P) (x : P) :
    rdDiam (S.image F.toLocal) (F.toLocal x) ↔ rdDiam S x := by
  constructor
  · rintro ⟨y', hy', hmax⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
    refine ⟨y, hy, fun p hp q hq => ?_⟩
    have h := hmax _ (Finset.mem_image_of_mem _ hp) _ (Finset.mem_image_of_mem _ hq)
    exact (rd_dist_image F p q x y).mp h
  · rintro ⟨y, hy, hmax⟩
    refine ⟨F.toLocal y, Finset.mem_image_of_mem _ hy, fun p' hp' q' hq' => ?_⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hq'
    exact (rd_dist_image F p q x y).mpr (hmax p hp q hq)

theorem rdE_image (F : Frame) (S : Finset P) :
    rdE (S.image F.toLocal) = (rdE S).image F.toLocal := by
  ext z
  simp only [rdE, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hd⟩
    exact ⟨x, ⟨hx, (rdDiam_image F S x).mp hd⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hd⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, (rdDiam_image F S x).mpr hd⟩

theorem rdHub_image (F : Frame) (S : Finset P) (y : P) :
    rdHub (S.image F.toLocal) (F.toLocal y) ↔ rdHub S y := by
  have hinj := toLocal_injective F
  constructor
  · rintro ⟨hy, hall⟩
    refine ⟨hinj.mem_finset_image.mp hy, fun p hp q hq hmax => ?_⟩
    have h := hall (F.toLocal p) (Finset.mem_image_of_mem _ hp) (F.toLocal q)
      (Finset.mem_image_of_mem _ hq) (fun u' hu' w' hw' => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu'
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hw'
        exact (rd_dist_image F u w p q).mpr (hmax u hu w hw))
    rcases h with h1 | h1
    · exact Or.inl (hinj h1)
    · exact Or.inr (hinj h1)
  · rintro ⟨hy, hall⟩
    refine ⟨Finset.mem_image_of_mem _ hy, fun p' hp' q' hq' hmax => ?_⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hq'
    have h := hall p hp q hq (fun u hu w hw => (rd_dist_image F u w p q).mp
      (hmax _ (Finset.mem_image_of_mem _ hu) _ (Finset.mem_image_of_mem _ hw)))
    rcases h with h1 | h1
    · exact Or.inl (congrArg _ h1)
    · exact Or.inr (congrArg _ h1)

/-! ### Longest pairs -/

theorem rd_le_D {S : Finset P} {x y : P} (hx : x ∈ S) (hy : y ∈ S) : dist x y ≤ rdD S :=
  (longestPair_spec S ⟨x, hx⟩).2.2 x hx y hy

theorem rd_lp_mem {S : Finset P} (hS : S.Nonempty) :
    (longestPair S).1 ∈ S ∧ (longestPair S).2 ∈ S :=
  ⟨(longestPair_spec S hS).1, (longestPair_spec S hS).2.1⟩

theorem rd_D_nonneg (S : Finset P) : 0 ≤ rdD S := dist_nonneg

theorem rd_mem_E {S : Finset P} (hS : S.Nonempty) (x : P) :
    x ∈ rdE S ↔ x ∈ S ∧ ∃ y ∈ S, rdD S ≤ dist x y := by
  rw [rdE, Finset.mem_filter]
  constructor
  · rintro ⟨hx, y, hy, h⟩
    exact ⟨hx, y, hy, h _ (rd_lp_mem hS).1 _ (rd_lp_mem hS).2⟩
  · rintro ⟨hx, y, hy, h⟩
    exact ⟨hx, y, hy, fun p hp q hq => (rd_le_D hp hq).trans h⟩

theorem rd_E_sub (S : Finset P) : rdE S ⊆ S := Finset.filter_subset _ _

theorem rd_E_nonempty {S : Finset P} (hS : S.Nonempty) : (rdE S).Nonempty :=
  ⟨(longestPair S).1, (rd_mem_E hS _).mpr ⟨(rd_lp_mem hS).1, _, (rd_lp_mem hS).2, le_rfl⟩⟩

/-- A point that is not a hub misses some longest pair. -/
theorem rd_not_hub {S : Finset P} {v : P} (hv : v ∈ S) (h : ¬ rdHub S v) :
    ∃ p ∈ S, ∃ q ∈ S, rdD S ≤ dist p q ∧ p ≠ v ∧ q ≠ v := by
  by_contra hcon
  apply h
  refine ⟨hv, fun p hp q hq hmax => ?_⟩
  by_contra hne
  push Not at hne
  apply hcon
  exact ⟨p, hp, q, hq, hmax _ (rd_lp_mem ⟨v, hv⟩).1 _ (rd_lp_mem ⟨v, hv⟩).2, hne.1, hne.2⟩

theorem rd_nonempty_of_noncol {S : Finset P} (hnc : ¬ Collinear ℝ (S : Set P)) :
    S.Nonempty := by
  rcases S.eq_empty_or_nonempty with h | h
  · exact absurd (by rw [h, Finset.coe_empty]; exact collinear_empty ℝ P) hnc
  · exact h

theorem rd_D_pos {S : Finset P} (hnc : ¬ Collinear ℝ (S : Set P)) : 0 < rdD S := by
  obtain ⟨x, hx⟩ := rd_nonempty_of_noncol hnc
  by_contra hle
  push Not at hle
  apply hnc
  have hsub : (S : Set P) ⊆ {x} := by
    intro y hy
    have h1 := rd_le_D (Finset.mem_coe.mp hy) hx
    exact dist_le_zero.mp (h1.trans hle)
  exact (collinear_singleton ℝ x).subset hsub

theorem rd_exists_ne {S : Finset P} (hnc : ¬ Collinear ℝ (S : Set P)) (p : P) :
    ∃ x ∈ S, x ≠ p := by
  by_contra hcon
  push Not at hcon
  exact hnc ((collinear_singleton ℝ p).subset fun y hy => hcon y (Finset.mem_coe.mp hy))

/-! ### Frame invariance of the rule -/

theorem rdRuleS_image (F : Frame) {S : Finset P} (hS : S.Nonempty) (x : P) (col : Fin 2) :
    rdRuleS (S.image F.toLocal) (F.toLocal x) col =
      ((rdRuleS S x col).1, F.toLocal (rdRuleS S x col).2) := by
  have hinj := toLocal_injective F
  have hE : rdE (S.image F.toLocal) = (rdE S).image F.toLocal := rdE_image F S
  have hc : rdCent (rdE (S.image F.toLocal)) = F.toLocal (rdCent (rdE S)) := by
    rw [hE, rdCent_image F (rd_E_nonempty hS)]
  have hmem : ∀ y, F.toLocal y ∈ S.image F.toLocal ↔ y ∈ S := fun y => hinj.mem_finset_image
  have hmemE : ∀ y, F.toLocal y ∈ (rdE S).image F.toLocal ↔ y ∈ rdE S :=
    fun y => hinj.mem_finset_image
  have hsub : S.image F.toLocal ⊆ (rdE S).image F.toLocal ↔ S ⊆ rdE S :=
    Finset.image_subset_image_iff hinj
  have hhub : ∀ y, rdHub (S.image F.toLocal) (F.toLocal y) ↔ rdHub S y := rdHub_image F S
  have hex : (∃ g, rdHub (S.image F.toLocal) g) ↔ ∃ g, rdHub S g := by
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hg.1
      exact ⟨y, (hhub y).mp hg⟩
    · rintro ⟨y, hy⟩
      exact ⟨F.toLocal y, (hhub y).mpr hy⟩
  unfold rdRuleS
  rw [hc, hE]
  by_cases h1 : rdCent (rdE S) ∈ S
  · rw [ite_eq_left ((hmem _).mpr h1), ite_eq_left h1]
    by_cases h2 : x = rdCent (rdE S)
    · rw [ite_eq_left (congrArg F.toLocal h2), ite_eq_left h2]
    · rw [ite_eq_right (show ¬ F.toLocal x = F.toLocal (rdCent (rdE S)) from
        fun h' => h2 (hinj h')), ite_eq_right h2]
  · rw [ite_eq_right (show F.toLocal (rdCent (rdE S)) ∉ S.image F.toLocal from
      fun h' => h1 ((hmem _).mp h')), ite_eq_right h1]
    by_cases h3 : S ⊆ rdE S
    · rw [ite_eq_right (show ¬¬ (S.image F.toLocal ⊆ (rdE S).image F.toLocal) from
        fun h' => h' (hsub.mpr h3)), ite_eq_right (show ¬¬ (S ⊆ rdE S) from fun h' => h' h3)]
      by_cases h4 : ∃ g, rdHub S g
      · rw [ite_eq_left (hex.mpr h4), ite_eq_left h4]
        by_cases h5 : rdHub S x
        · rw [ite_eq_left ((hhub x).mpr h5), ite_eq_left h5]
        · rw [ite_eq_right (show ¬ rdHub (S.image F.toLocal) (F.toLocal x) from
            fun h' => h5 ((hhub x).mp h')), ite_eq_right h5]
      · rw [ite_eq_right (show ¬ ∃ g, rdHub (S.image F.toLocal) g from fun h' => h4 (hex.mp h')),
          ite_eq_right h4]
    · rw [ite_eq_left (show ¬ (S.image F.toLocal ⊆ (rdE S).image F.toLocal) from
        fun h' => h3 (hsub.mp h')), ite_eq_left h3]
      by_cases h6 : x ∈ rdE S
      · rw [ite_eq_left ((hmemE x).mpr h6), ite_eq_left h6]
      · rw [ite_eq_right (show F.toLocal x ∉ (rdE S).image F.toLocal from
          fun h' => h6 ((hmemE x).mp h')), ite_eq_right h6]

/-- **Frame invariance**: the local rule read in any frame is the global rule. -/
theorem rd_equivariant : Equivariant rdLocal rdRule := by
  intro F _ a b x c hx
  have hS : (a ∪ b).Nonempty := ⟨x, hx⟩
  show ((rdRuleS (a.image F.toLocal ∪ b.image F.toLocal) (F.toLocal x) c).1,
      F.toGlobal (rdRuleS (a.image F.toLocal ∪ b.image F.toLocal) (F.toLocal x) c).2) =
    rdRuleS (a ∪ b) x c
  rw [← Finset.image_union, rdRuleS_image F hS, Frame.toGlobal_toLocal]

/-! ### Plane geometry -/

/-- Distance of two points on segments towards a common point `c`. -/
theorem rd_dist_contract (c x y : P) {r s : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) :
    dist (c + r • (x - c)) (c + s • (y - c)) ≤
      r * s * dist x y + r * (1 - s) * dist x c + (1 - r) * s * dist y c := by
  have h : (c + r • (x - c)) - (c + s • (y - c)) =
      (r * s) • (x - y) + (r * (1 - s)) • (x - c) - ((1 - r) * s) • (y - c) := by
    module
  simp only [dist_eq_norm]
  rw [h]
  calc ‖(r * s) • (x - y) + (r * (1 - s)) • (x - c) - ((1 - r) * s) • (y - c)‖
      ≤ ‖(r * s) • (x - y) + (r * (1 - s)) • (x - c)‖ + ‖((1 - r) * s) • (y - c)‖ :=
        norm_sub_le _ _
    _ ≤ ‖(r * s) • (x - y)‖ + ‖(r * (1 - s)) • (x - c)‖ + ‖((1 - r) * s) • (y - c)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ = r * s * ‖x - y‖ + r * (1 - s) * ‖x - c‖ + (1 - r) * s * ‖y - c‖ := by
        rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hr0 hs0),
          Real.norm_of_nonneg (mul_nonneg hr0 (sub_nonneg.2 hs1)),
          Real.norm_of_nonneg (mul_nonneg (sub_nonneg.2 hr1) hs0)]

/-- A point of the segment from `x` to `c` is `c + r • (x - c)` with `0 ≤ r ≤ 1`. -/
theorem rd_mem_segment_contract {x c z : P} (h : z ∈ segment ℝ x c) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ z = c + r • (x - c) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  refine ⟨a, ha, by linarith, ?_⟩
  have hb' : b = 1 - a := by linarith
  subst hb'
  module

/-- `#T · |cent T - y| ≤ Σ_{z ∈ T} |z - y|`. -/
theorem rd_card_mul_dist_cent {T : Finset P} (hT : T.Nonempty) (y : P) :
    (T.card : ℝ) * dist (rdCent T) y ≤ ∑ z ∈ T, dist z y := by
  have hk : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_pos.ne'
  have h : (T.card : ℝ) • (rdCent T - y) = ∑ z ∈ T, (z - y) := by
    unfold rdCent
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hk, one_smul, Finset.sum_sub_distrib,
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ T.card y]
  calc (T.card : ℝ) * dist (rdCent T) y = ‖(T.card : ℝ) • (rdCent T - y)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), dist_eq_norm]
    _ = ‖∑ z ∈ T, (z - y)‖ := by rw [h]
    _ ≤ ∑ z ∈ T, ‖z - y‖ := norm_sum_le _ _
    _ = ∑ z ∈ T, dist z y := by simp only [dist_eq_norm]

/-- The centroid of a set is closer to each of its points than the set's diameter, by a factor
`(#T - 1) / #T`. -/
theorem rd_cent_far {T : Finset P} {D : ℝ} {y : P} (hy : y ∈ T) (hle : ∀ z ∈ T, dist z y ≤ D) :
    (T.card : ℝ) * dist (rdCent T) y ≤ ((T.card : ℝ) - 1) * D := by
  have hT : T.Nonempty := ⟨y, hy⟩
  have hcard : ((T.erase y).card : ℝ) + 1 = T.card := by
    exact_mod_cast Finset.card_erase_add_one hy
  have hsum : ∑ z ∈ T, dist z y ≤ ((T.erase y).card : ℝ) * D := by
    rw [← Finset.add_sum_erase T _ hy, dist_self, zero_add]
    have h := Finset.sum_le_card_nsmul (T.erase y) (fun z => dist z y) D
      (fun z hz => hle z (Finset.mem_of_mem_erase hz))
    rwa [nsmul_eq_mul] at h
  have h1 := rd_card_mul_dist_cent hT y
  have hce : ((T.erase y).card : ℝ) = T.card - 1 := by linarith
  rw [hce] at hsum
  linarith

theorem rd_dist_cent_lt_of_mem {T : Finset P} {D : ℝ} (hD : 0 < D) {y : P} (hy : y ∈ T)
    (hle : ∀ z ∈ T, dist z y ≤ D) : dist (rdCent T) y < D := by
  have hT : T.Nonempty := ⟨y, hy⟩
  have hk : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT.card_pos
  have h := rd_cent_far hy hle
  by_contra hcon
  push Not at hcon
  have h2 := mul_le_mul_of_nonneg_left hcon hk.le
  nlinarith

theorem rd_dist_cent_lt_of_lt {T : Finset P} (hT : T.Nonempty) {D : ℝ} {y : P}
    (hlt : ∀ z ∈ T, dist z y < D) : dist (rdCent T) y < D := by
  have hk : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT.card_pos
  have h1 := rd_card_mul_dist_cent hT y
  have h2 : ∑ z ∈ T, dist z y < ∑ z ∈ T, D := Finset.sum_lt_sum_of_nonempty hT hlt
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  by_contra hcon
  push Not at hcon
  have h3 := mul_le_mul_of_nonneg_left hcon hk.le
  linarith

theorem rd_comb_le {r s d₁ d₂ d₃ D : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (h₁ : d₁ ≤ D) (h₂ : d₂ ≤ D) (h₃ : d₃ ≤ D) (h₁' : 0 ≤ d₁) :
    r * s * d₁ + r * (1 - s) * d₂ + (1 - r) * s * d₃ ≤ D := by
  have e1 := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hr0 hs0)
  have e2 := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hr0 (sub_nonneg.2 hs1))
  have e3 := mul_le_mul_of_nonneg_left h₃ (mul_nonneg (sub_nonneg.2 hr1) hs0)
  have e4 := mul_nonneg (mul_nonneg (sub_nonneg.2 hr1) (sub_nonneg.2 hs1)) (h₁'.trans h₁)
  nlinarith

theorem rd_comb_lt {r s d₁ d₂ d₃ D : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (h₁ : d₁ < D) (h₂ : d₂ < D) (h₃ : d₃ < D) (h₁' : 0 ≤ d₁) :
    r * s * d₁ + r * (1 - s) * d₂ + (1 - r) * s * d₃ < D := by
  have m1 : d₁ ≤ max d₁ (max d₂ d₃) := le_max_left _ _
  have m2 : d₂ ≤ max d₁ (max d₂ d₃) := (le_max_left _ _).trans (le_max_right _ _)
  have m3 : d₃ ≤ max d₁ (max d₂ d₃) := (le_max_right _ _).trans (le_max_right _ _)
  have hMD : max d₁ (max d₂ d₃) < D := max_lt h₁ (max_lt h₂ h₃)
  have hle := rd_comb_le hr0 hr1 hs0 hs1 m1 m2 m3 h₁'
  linarith

/-- The arithmetic of a phase-(D) round with `R > 1`. -/
theorem rd_arith_D {r s d₁ d₂ d₃ D R N : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ 1 - 1 / R) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hR : 0 < R) (hRD : R ≤ D) (hN : R ≤ N * (D - R)) (hN0 : 0 ≤ N)
    (h₁ : d₁ ≤ D) (h₂ : d₂ ≤ R) (h₃ : d₃ ≤ R) :
    N * (r * s * d₁ + r * (1 - s) * d₂ + (1 - r) * s * d₃) ≤ N * D - 1 := by
  have hR1 : 0 < 1 / R := by positivity
  have hr1 : r ≤ 1 := by linarith
  have hk1 : 1 ≤ (1 - r) * R := by
    have h := mul_le_mul_of_nonneg_right (show 1 / R ≤ 1 - r by linarith) hR.le
    rwa [div_mul_cancel₀ (1 : ℝ) hR.ne'] at h
  have hsum : r * s * d₁ + r * (1 - s) * d₂ + (1 - r) * s * d₃ ≤ r * D + (1 - r) * R := by
    have e1 := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hr0 hs0)
    have e2 := mul_le_mul_of_nonneg_left (h₂.trans hRD) (mul_nonneg hr0 (sub_nonneg.2 hs1))
    have e3 := mul_le_mul_of_nonneg_left h₃ (mul_nonneg (sub_nonneg.2 hr1) hs0)
    have e5 : s * R ≤ R := by nlinarith
    have e4 := mul_le_mul_of_nonneg_left e5 (sub_nonneg.2 hr1)
    nlinarith
  have hmain : 1 ≤ N * ((1 - r) * (D - R)) := by
    have h := mul_le_mul_of_nonneg_left hN (sub_nonneg.2 hr1)
    nlinarith
  have h := mul_le_mul_of_nonneg_left hsum hN0
  nlinarith

/-- A finite collinear set lies on a segment. -/
theorem rd_collinear_segment {s : Finset P} (hc : Collinear ℝ (s : Set P)) :
    ∃ p q : P, ∀ x ∈ s, x ∈ segment ℝ p q := by
  rcases s.eq_empty_or_nonempty with h | hs
  · exact ⟨0, 0, fun x hx => by rw [h] at hx; exact absurd hx (Finset.notMem_empty x)⟩
  obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).1 hc
  choose! r hr using fun x (hx : x ∈ s) => hv x (Finset.mem_coe.mpr hx)
  obtain ⟨a, ha, hamin⟩ := s.exists_min_image r hs
  obtain ⟨b, hb, hbmax⟩ := s.exists_max_image r hs
  refine ⟨a, b, fun x hx => ?_⟩
  have hxa : r a ≤ r x := hamin x hx
  have hxb : r x ≤ r b := hbmax x hx
  have ex : x = r x • v + p₀ := (hr x hx).trans (vadd_eq_add _ _)
  have ea : a = r a • v + p₀ := (hr a ha).trans (vadd_eq_add _ _)
  have eb : b = r b • v + p₀ := (hr b hb).trans (vadd_eq_add _ _)
  rcases eq_or_lt_of_le (hxa.trans hxb) with hab | hab
  · have hra : r x = r a := le_antisymm (by rw [hab]; exact hxb) hxa
    have hxa' : x = a := by rw [ex, ea, hra]
    rw [hxa']
    exact left_mem_segment ℝ _ _
  · have hne : r b - r a ≠ 0 := (sub_pos.mpr hab).ne'
    refine ⟨(r b - r x) / (r b - r a), (r x - r a) / (r b - r a),
      div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith), ?_, ?_⟩
    · rw [← add_div, div_eq_one_iff_eq hne]
      ring
    · have h1 : (r b - r x) / (r b - r a) * r a + (r x - r a) / (r b - r a) * r b = r x := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hne]
        ring
      have h2 : (r b - r x) / (r b - r a) + (r x - r a) / (r b - r a) = 1 := by
        rw [← add_div, div_eq_one_iff_eq hne]
        ring
      calc ((r b - r x) / (r b - r a)) • a + ((r x - r a) / (r b - r a)) • b
          = ((r b - r x) / (r b - r a)) • (r a • v + p₀) +
              ((r x - r a) / (r b - r a)) • (r b • v + p₀) := by rw [← ea, ← eb]
        _ = ((r b - r x) / (r b - r a) * r a + (r x - r a) / (r b - r a) * r b) • v +
              ((r b - r x) / (r b - r a) + (r x - r a) / (r b - r a)) • p₀ := by module
        _ = r x • v + p₀ := by rw [h1, h2, one_smul]
        _ = x := ex.symm

/-! ### Configurations -/

theorem rd_supp_union {n : ℕ} (cfg : RdCfg n) :
    support cfg A ∪ support cfg B = seenSet cfg := by
  ext x
  rw [Finset.mem_union, mem_support_iff, mem_support_iff, mem_seenSet_iff]
  constructor
  · rintro (⟨j, _, hj⟩ | ⟨j, _, hj⟩) <;> exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    rcases colour_cases (cfg j).2 with hc | hc
    · exact Or.inl ⟨j, hc, hj⟩
    · exact Or.inr ⟨j, hc, hj⟩

theorem rd_suppB_of_allA {n : ℕ} {cfg : RdCfg n} (hA : ∀ i, (cfg i).2 = A) :
    support cfg B = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨j, hj, -⟩ := (mem_support_iff cfg B x).mp hx
  rw [hA j] at hj
  exact absurd hj (by decide)

/-- A collinear all-A configuration satisfies the onLDS invariant. -/
theorem rd_inv_of_allA {n : ℕ} [NeZero n] {cfg : RdCfg n} (hA : ∀ i, (cfg i).2 = A)
    (hc : Collinear ℝ ((seenSet cfg : Finset P) : Set P)) : Inv cfg := by
  obtain ⟨p, q, hpq⟩ := rd_collinear_segment hc
  exact ⟨isLongestPair_spans hpq (ends_isLongestPair cfg), Or.inl (rd_suppB_of_allA hA)⟩

theorem rd_card_le {n : ℕ} (cfg : RdCfg n) : (seenSet cfg).card ≤ n := by
  unfold seenSet
  exact Finset.card_image_le.trans (by simp)

theorem rd_stopPoint_self (p : P) (τ δ : ℝ) : stopPoint p p τ δ = p := by
  unfold stopPoint
  split_ifs <;> simp

/-! ### Evaluating the rule -/

/-- The elected point of phases (A) and (C). -/
def RdElect (S : Finset P) (p : P) : Prop :=
  (rdCent (rdE S) ∈ S ∧ p = rdCent (rdE S)) ∨ (rdCent (rdE S) ∉ S ∧ S ⊆ rdE S ∧ rdHub S p)

/-- In a non-collinear set of diametral points there is at most one hub. -/
theorem rd_hub_unique {S : Finset P} (hS : S ⊆ rdE S) (hnc : ¬ Collinear ℝ (S : Set P))
    {h₁ h₂ : P} (h1 : rdHub S h₁) (h2 : rdHub S h₂) : h₁ = h₂ := by
  by_contra hne
  apply hnc
  have hsub : (S : Set P) ⊆ {h₁, h₂} := by
    intro x hx
    have hxE := hS (Finset.mem_coe.mp hx)
    obtain ⟨-, y, hy, hmax⟩ := Finset.mem_filter.mp hxE
    rcases h1.2 x (Finset.mem_coe.mp hx) y hy hmax with hx1 | hy1
    · exact Or.inl hx1
    · rcases h2.2 x (Finset.mem_coe.mp hx) y hy hmax with hx2 | hy2
      · exact Or.inr hx2
      · exact absurd (hy1.symm.trans hy2) hne
  exact (collinear_pair ℝ h₁ h₂).subset hsub

theorem rd_rule_elect {S : Finset P} {p : P} (he : RdElect S p)
    (hnc : ¬ Collinear ℝ (S : Set P)) (x : P) (col : Fin 2) :
    rdRuleS S x col = (if x = p then col else B, x) := by
  rcases he with ⟨hc, rfl⟩ | ⟨hc, hS, hp⟩
  · unfold rdRuleS
    rw [ite_eq_left hc]
  · unfold rdRuleS
    rw [ite_eq_right hc, ite_eq_right (not_not.mpr hS), ite_eq_left ⟨p, hp⟩]
    by_cases hx : x = p
    · subst hx
      rw [ite_eq_left hp, ite_eq_left rfl]
    · rw [ite_eq_right (fun h' => hx (rd_hub_unique hS hnc h' hp)), ite_eq_right hx]

theorem rd_rule_B {S : Finset P} (hc : rdCent (rdE S) ∉ S) (hB : ¬ S ⊆ rdE S) (x : P)
    (col : Fin 2) : rdRuleS S x col = (col, if x ∈ rdE S then x else rdCent (rdE S)) := by
  unfold rdRuleS
  rw [ite_eq_right hc, ite_eq_left hB]

theorem rd_rule_D {S : Finset P} (hc : rdCent (rdE S) ∉ S) (hS : S ⊆ rdE S)
    (hh : ¬ ∃ h, rdHub S h) (x : P) (col : Fin 2) : rdRuleS S x col = (col, rdCent (rdE S)) := by
  unfold rdRuleS
  rw [ite_eq_right hc, ite_eq_right (not_not.mpr hS), ite_eq_right hh]

/-! ### Runs -/

/-- A run of the hybrid program with the pre-rule `rdRule`. -/
structure RdRun (n : ℕ) (σ : RoundSchedule (Fin n)) (cfg : ℕ → RdCfg n)
    (τ : ℕ → Fin n → ℝ) : Prop where
  ssync : IsSSync σ
  step : ∀ t, IsHybridStep rdRule 1 (σ t) (τ t) (cfg t) (cfg (t + 1))

/-- The target of the reduction. -/
abbrev RdGoal {n : ℕ} (cfg : ℕ → RdCfg n) : Prop := ∃ T, Inv (cfg T) ∨ SingletonA (cfg T)

theorem rd_persist {G : Prop} (Q : ℕ → Prop) (hQ : ∀ s, Q s → G ∨ Q (s + 1)) {t : ℕ}
    (ht : Q t) : ∀ k, G ∨ Q (t + k) := by
  intro k
  induction k with
  | zero => exact Or.inr ht
  | succ k ih =>
    rcases ih with hg | hq
    · exact Or.inl hg
    · exact hQ _ hq

/-- One round of the pre-rule, robot by robot. -/
theorem rd_step_pre {n : ℕ} {σ : RoundSchedule (Fin n)} {cfg : ℕ → RdCfg n}
    {τ : ℕ → Fin n → ℝ} (hr : RdRun n σ cfg τ) {t : ℕ}
    (hn : ¬ InAlg1 (support (cfg t) A) (support (cfg t) B)) (i : Fin n) :
    cfg (t + 1) i = if i ∈ σ t then
      (stopPoint (cfg t i).1 (rdRuleS (seenSet (cfg t)) (cfg t i).1 (cfg t i).2).2 (τ t i) 1,
        (rdRuleS (seenSet (cfg t)) (cfg t i).1 (cfg t i).2).1) else cfg t i := by
  by_cases hi : i ∈ σ t
  · rw [ite_eq_left hi, (hr.step t).pre hn i hi]
    simp only [rdRule, rd_supp_union]
  · rw [ite_eq_right hi, (hr.step t).idle i hi]

/-- A round in which the rule keeps every colour. -/
theorem rd_step_keep {n : ℕ} {σ : RoundSchedule (Fin n)} {cfg : ℕ → RdCfg n}
    {τ : ℕ → Fin n → ℝ} (hr : RdRun n σ cfg τ) {t : ℕ} (hA : ∀ i, (cfg t i).2 = A)
    (hn : ¬ InAlg1 (support (cfg t) A) (support (cfg t) B)) (f : P → P)
    (hf : ∀ x col, rdRuleS (seenSet (cfg t)) x col = (col, f x)) :
    (∀ i, (cfg (t + 1) i).2 = A) ∧ (∀ i, (cfg (t + 1) i).1 =
      if i ∈ σ t then stopPoint (cfg t i).1 (f (cfg t i).1) (τ t i) 1 else (cfg t i).1) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [rd_step_pre hr hn i]
    by_cases hi : i ∈ σ t
    · rw [ite_eq_left hi, hf]
      exact hA i
    · rw [ite_eq_right hi]
      exact hA i
  · rw [rd_step_pre hr hn i]
    by_cases hi : i ∈ σ t
    · rw [ite_eq_left hi, ite_eq_left hi, hf]
    · rw [ite_eq_right hi, ite_eq_right hi]

/-- A round of an election phase: positions frozen, robots off `p` turn B when active. -/
theorem rd_step_elect {n : ℕ} {σ : RoundSchedule (Fin n)} {cfg : ℕ → RdCfg n}
    {τ : ℕ → Fin n → ℝ} (hr : RdRun n σ cfg τ) {t : ℕ}
    (hn : ¬ InAlg1 (support (cfg t) A) (support (cfg t) B)) (p : P)
    (hf : ∀ x col, rdRuleS (seenSet (cfg t)) x col = (if x = p then col else B, x)) (i : Fin n) :
    (cfg (t + 1) i).1 = (cfg t i).1 ∧
      (cfg (t + 1) i).2 = if i ∈ σ t ∧ (cfg t i).1 ≠ p then B else (cfg t i).2 := by
  rw [rd_step_pre hr hn i]
  by_cases hi : i ∈ σ t
  · rw [ite_eq_left hi, hf]
    refine ⟨rd_stopPoint_self _ _ _, ?_⟩
    by_cases hp : (cfg t i).1 = p
    · rw [ite_eq_left hp, ite_eq_right (fun h' => h'.2 hp)]
    · rw [ite_eq_right hp, ite_eq_left ⟨hi, hp⟩]
  · rw [ite_eq_right hi, ite_eq_right (fun h' => hi h'.1)]
    exact ⟨rfl, rfl⟩

/-! ### Phases (A) and (C): election with frozen positions -/

/-- An election configuration: positions `S`, elected point `p`, the robots at `p` are A. -/
structure RdTypeE {n : ℕ} (cfg : RdCfg n) (S : Finset P) (p : P) : Prop where
  seen : seenSet cfg = S
  noncol : ¬ Collinear ℝ (S : Set P)
  elect : RdElect S p
  atp : ∀ i, (cfg i).1 = p → (cfg i).2 = A

/-- The A robots away from `p`. -/
noncomputable def rdAset {n : ℕ} (cfg : RdCfg n) (p : P) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (cfg i).2 = A ∧ (cfg i).1 ≠ p)

theorem rd_mem_Aset {n : ℕ} {cfg : RdCfg n} {p : P} {i : Fin n} :
    i ∈ rdAset cfg p ↔ (cfg i).2 = A ∧ (cfg i).1 ≠ p := by
  simp only [rdAset, Finset.mem_filter, Finset.mem_univ, true_and]

theorem rd_typeE_inAlg1 {n : ℕ} {cfg : RdCfg n} {S : Finset P} {p : P} (hE : RdTypeE cfg S p)
    (hin : InAlg1 (support cfg A) (support cfg B)) : SingletonA cfg := by
  rcases hin with hc | h1
  · rw [rd_supp_union, hE.seen] at hc
    exact absurd hc hE.noncol
  · exact h1

theorem rd_typeE_single {n : ℕ} {cfg : RdCfg n} {S : Finset P} {p : P} (hE : RdTypeE cfg S p)
    (h0 : ∀ i, (cfg i).2 = A → (cfg i).1 = p) : SingletonA cfg := by
  have hpS : p ∈ S := by
    rcases hE.elect with ⟨hc, rfl⟩ | ⟨-, -, hp⟩
    · exact hc
    · exact hp.1
  have hsA : support cfg A = {p} := by
    ext x
    rw [mem_support_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact h0 j hj
    · rintro rfl
      rw [← hE.seen] at hpS
      obtain ⟨j, hj⟩ := (mem_seenSet_iff cfg _).mp hpS
      exact ⟨j, hE.atp j hj, hj⟩
  refine ⟨by rw [hsA, Finset.card_singleton], ?_⟩
  obtain ⟨x, hxS, hxp⟩ := rd_exists_ne hE.noncol p
  rw [← hE.seen] at hxS
  obtain ⟨j, hj⟩ := (mem_seenSet_iff cfg _).mp hxS
  refine ⟨x, (mem_support_iff cfg B x).mpr ⟨j, ?_, hj⟩⟩
  rcases colour_cases (cfg j).2 with hc | hc
  · exact absurd (hj.symm.trans (h0 j hc)) hxp
  · exact hc

theorem rd_typeE_step {n : ℕ} {σ : RoundSchedule (Fin n)} {cfg : ℕ → RdCfg n}
    {τ : ℕ → Fin n → ℝ} (hr : RdRun n σ cfg τ) {t : ℕ} {S : Finset P} {p : P}
    (hE : RdTypeE (cfg t) S p) (hn : ¬ InAlg1 (support (cfg t) A) (support (cfg t) B)) :
    RdTypeE (cfg (t + 1)) S p ∧ (∀ i, (cfg (t + 1) i).1 = (cfg t i).1) ∧
      (∀ i, (cfg (t + 1) i).2 = A → (cfg t i).2 = A) ∧
      (∀ i ∈ σ t, (cfg t i).1 ≠ p → (cfg (t + 1) i).2 = B) := by
  have hf : ∀ x col, rdRuleS (seenSet (cfg t)) x col = (if x = p then col else B, x) := by
    intro x col
    rw [hE.seen]
    exact rd_rule_elect hE.elect hE.noncol x col
  have hst := fun i => rd_step_elect hr hn p hf i
  have hpos : ∀ i, (cfg (t + 1) i).1 = (cfg t i).1 := fun i => (hst i).1
  have hseen : seenSet (cfg (t + 1)) = seenSet (cfg t) := by
    simp only [seenSet, hpos]
  refine ⟨⟨hseen.trans hE.seen, hE.noncol, hE.elect, fun i hi => ?_⟩, hpos, fun i hi => ?_,
    fun i hi hp => ?_⟩
  · rw [(hst i).2, ite_eq_right (fun h' => h'.2 (by rw [← hpos i]; exact hi))]
    exact hE.atp i (by rw [← hpos i]; exact hi)
  · rw [(hst i).2] at hi
    split_ifs at hi with h'
    · exact absurd hi (by decide)
    · exact hi
  · rw [(hst i).2, ite_eq_left ⟨hi, hp⟩]

/-- **Election phases end in a singleton-A configuration** (fairness). -/
theorem rd_typeE_goal {n : ℕ} {σ : RoundSchedule (Fin n)} {cfg : ℕ → RdCfg n}
    {τ : ℕ → Fin n → ℝ} (hr : RdRun n σ cfg τ) :
    ∀ (N t : ℕ) (S : Finset P) (p : P), RdTypeE (cfg t) S p → (rdAset (cfg t) p).card ≤ N →
      RdGoal cfg := by
  intro N
  induction N with
  | zero =>
    intro t S p hE hN
    refine ⟨t, Or.inr (rd_typeE_single hE fun i hi => ?_)⟩
    by_contra hne
    have hmem : i ∈ rdAset (cfg t) p := rd_mem_Aset.mpr ⟨hi, hne⟩
    have h0 : (rdAset (cfg t) p).card = 0 := Nat.le_zero.mp hN
    rw [Finset.card_eq_zero] at h0
    rw [h0] at hmem
    exact Finset.notMem_empty i hmem
  | succ N ih =>
    intro t S p hE hN
    by_cases h0 : ∀ i, (cfg t i).2 = A → (cfg t i).1 = p
    · exact ⟨t, Or.inr (rd_typeE_single hE h0)⟩
    push Not at h0
    obtain ⟨j, hjA, hjp⟩ := h0
    obtain ⟨t', ht', hj'⟩ := hr.ssync.2 j t
    have hper := rd_persist (G := RdGoal cfg)
      (fun s => RdTypeE (cfg s) S p ∧ (∀ i, (cfg s i).1 = (cfg t i).1) ∧
        rdAset (cfg s) p ⊆ rdAset (cfg t) p)
      (fun s hs => by
        by_cases hin : InAlg1 (support (cfg s) A) (support (cfg s) B)
        · exact Or.inl ⟨s, Or.inr (rd_typeE_inAlg1 hs.1 hin)⟩
        obtain ⟨hE', hpos', hcolA, -⟩ := rd_typeE_step hr hs.1 hin
        refine Or.inr ⟨hE', fun i => (hpos' i).trans (hs.2.1 i), fun i hi => hs.2.2 ?_⟩
        rw [rd_mem_Aset] at hi ⊢
        exact ⟨hcolA i hi.1, by rw [← hpos' i]; exact hi.2⟩)
      ⟨hE, fun i => rfl, Finset.Subset.refl _⟩ (t' - t)
    rw [Nat.add_sub_of_le ht'] at hper
    rcases hper with hg | ⟨hEt', hpost', hsubt'⟩
    · exact hg
    by_cases hin : InAlg1 (support (cfg t') A) (support (cfg t') B)
    · exact ⟨t', Or.inr (rd_typeE_inAlg1 hEt' hin)⟩
    obtain ⟨hE', hpos', hcolA, hBcol⟩ := rd_typeE_step hr hEt' hin
    refine ih (t' + 1) S p hE' ?_
    have hjmem : j ∈ rdAset (cfg t) p := rd_mem_Aset.mpr ⟨hjA, hjp⟩
    have hsub2 : rdAset (cfg (t' + 1)) p ⊆ (rdAset (cfg t) p).erase j := by
      intro i hi
      rw [rd_mem_Aset] at hi
      rw [Finset.mem_erase]
      refine ⟨?_, hsubt' (rd_mem_Aset.mpr ⟨hcolA i hi.1, by rw [← hpos' i]; exact hi.2⟩)⟩
      intro hij
      rw [hij] at hi
      have hB := hBcol j hj' (by rw [hpost' j]; exact hjp)
      rw [hB] at hi
      exact absurd hi.1 (by decide)
    have h1 := Finset.card_le_card hsub2
    rw [Finset.card_erase_of_mem hjmem] at h1
    omega

/-- From an all-A configuration with an elected point, the run reaches singleton-A. -/
theorem rd_allA_goal_of_elect {n : ℕ} {σ : RoundSchedule (Fin n)} {cfg : ℕ → RdCfg n}
    {τ : ℕ → Fin n → ℝ} (hr : RdRun n σ cfg τ) {s : ℕ} (hA : ∀ i, (cfg s i).2 = A) {p : P}
    (hnc : ¬ Collinear ℝ ((seenSet (cfg s) : Finset P) : Set P))
    (he : RdElect (seenSet (cfg s)) p) : RdGoal cfg :=
  rd_typeE_goal hr _ s _ p ⟨rfl, hnc, he, fun i _ => hA i⟩ le_rfl

/-! ### Phase (B): non-diametral robots move to a fixed centre -/

theorem rd_phaseB_step {n : ℕ} {σ : RoundSchedule (Fin n)} {cfg : ℕ → RdCfg n}
    {τ : ℕ → Fin n → ℝ} (hr : RdRun n σ cfg τ) {t : ℕ} {S E : Finset P} {c : P}
    (hSdef : seenSet (cfg t) = S) (hEdef : rdE S = E) (hcdef : rdCent E = c)
    (hA : ∀ i, (cfg t i).2 = A) (hn : ¬ InAlg1 (support (cfg t) A) (support (cfg t) B))
    (hc : c ∉ S) (hB : ¬ S ⊆ E) :
    (∀ i, (cfg (t + 1) i).2 = A) ∧ rdE (seenSet (cfg (t + 1))) = E ∧
    (∀ i, (cfg t i).1 ∉ E → (cfg (t + 1) i).1 ∉ E ∧
      dist (cfg (t + 1) i).1 c ≤ dist (cfg t i).1 c ∧
      (i ∈ σ t → (cfg (t + 1) i).1 = stopPoint (cfg t i).1 c (τ t i) 1)) := by
  have hmemS : ∀ i, (cfg t i).1 ∈ S := fun i => hSdef ▸ own_mem_seenSet (cfg t) i
  have hnc : ¬ Collinear ℝ (S : Set P) := by
    intro hcol
    apply hn
    left
    rw [rd_supp_union, hSdef]
    exact hcol
  have hSne : S.Nonempty := rd_nonempty_of_noncol hnc
  have hD : 0 < rdD S := rd_D_pos hnc
  have hES : E ⊆ S := hEdef ▸ rd_E_sub S
  have hEne : E.Nonempty := hEdef ▸ rd_E_nonempty hSne
  have hmemE : ∀ x, x ∈ E ↔ x ∈ S ∧ ∃ y ∈ S, rdD S ≤ dist x y :=
    fun x => hEdef ▸ rd_mem_E hSne x
  have hnonD : ∀ x ∈ S, x ∉ E → ∀ y ∈ S, dist x y < rdD S := by
    intro x hx hxE y hy
    by_contra hle
    push Not at hle
    exact hxE ((hmemE x).mpr ⟨hx, y, hy, hle⟩)
  have hcS : ∀ y ∈ S, dist c y < rdD S := by
    intro y hy
    rw [← hcdef]
    by_cases hyE : y ∈ E
    · exact rd_dist_cent_lt_of_mem hD hyE (fun z hz => rd_le_D (hES hz) hy)
    · exact rd_dist_cent_lt_of_lt hEne
        (fun z hz => by rw [dist_comm]; exact hnonD y hy hyE z (hES hz))
  have hf : ∀ x col, rdRuleS (seenSet (cfg t)) x col = (col, if x ∈ E then x else c) := by
    intro x col
    rw [hSdef, rd_rule_B (S := S) (by rw [hEdef, hcdef]; exact hc) (by rw [hEdef]; exact hB),
      hEdef, hcdef]
  obtain ⟨hA', hpos⟩ := rd_step_keep hr hA hn _ hf
  have hpos' : ∀ i, (cfg (t + 1) i).1 = if i ∈ σ t then
      stopPoint (cfg t i).1 (if (cfg t i).1 ∈ E then (cfg t i).1 else c) (τ t i) 1
      else (cfg t i).1 := hpos
  have hform : ∀ i, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ (cfg (t + 1) i).1 = c + r • ((cfg t i).1 - c) ∧
      ((cfg t i).1 ∈ E → (cfg (t + 1) i).1 = (cfg t i).1) := by
    intro i
    rw [hpos' i]
    by_cases hi : i ∈ σ t
    · rw [ite_eq_left hi]
      by_cases hxE : (cfg t i).1 ∈ E
      · rw [ite_eq_left hxE, rd_stopPoint_self]
        exact ⟨1, zero_le_one, le_rfl, by simp, fun _ => rfl⟩
      · rw [ite_eq_right hxE]
        obtain ⟨r, hr0, hr1, hr⟩ :=
          rd_mem_segment_contract (stopPoint_mem_segment (cfg t i).1 c (τ t i) 1)
        exact ⟨r, hr0, hr1, hr, fun h' => absurd h' hxE⟩
    · rw [ite_eq_right hi]
      exact ⟨1, zero_le_one, le_rfl, by simp, fun _ => rfl⟩
  have hK : ∀ i j, dist (cfg (t + 1) i).1 (cfg (t + 1) j).1 ≤ rdD S ∧
      ((cfg t i).1 ∉ E ∨ (cfg t j).1 ∉ E →
        dist (cfg (t + 1) i).1 (cfg (t + 1) j).1 < rdD S) := by
    intro i j
    obtain ⟨ri, hri0, hri1, hi, -⟩ := hform i
    obtain ⟨rj, hrj0, hrj1, hj, -⟩ := hform j
    have hb := rd_dist_contract c (cfg t i).1 (cfg t j).1 hri0 hri1 hrj0 hrj1
    rw [← hi, ← hj] at hb
    have d1 : dist (cfg t i).1 (cfg t j).1 ≤ rdD S := rd_le_D (hmemS i) (hmemS j)
    have d2 : dist (cfg t i).1 c < rdD S := by rw [dist_comm]; exact hcS _ (hmemS i)
    have d3 : dist (cfg t j).1 c < rdD S := by rw [dist_comm]; exact hcS _ (hmemS j)
    refine ⟨hb.trans (rd_comb_le hri0 hri1 hrj0 hrj1 d1 d2.le d3.le dist_nonneg), fun hor => ?_⟩
    have d1' : dist (cfg t i).1 (cfg t j).1 < rdD S := by
      rcases hor with h' | h'
      · exact hnonD _ (hmemS i) h' _ (hmemS j)
      · rw [dist_comm]
        exact hnonD _ (hmemS j) h' _ (hmemS i)
    exact hb.trans_lt (rd_comb_lt hri0 hri1 hrj0 hrj1 d1' d2 d3 dist_nonneg)
  have hEocc : ∀ e ∈ E, ∃ k, (cfg t k).1 = e ∧ (cfg (t + 1) k).1 = e := by
    intro e he
    obtain ⟨k, hk⟩ := (mem_seenSet_iff (cfg t) e).mp (by rw [hSdef]; exact hES he)
    obtain ⟨-, -, -, -, hstay⟩ := hform k
    exact ⟨k, hk, (hstay (by rw [hk]; exact he)).trans hk⟩
  have hl1E : (longestPair S).1 ∈ E :=
    (hmemE _).mpr ⟨(rd_lp_mem hSne).1, _, (rd_lp_mem hSne).2, le_rfl⟩
  have hl2E : (longestPair S).2 ∈ E :=
    (hmemE _).mpr ⟨(rd_lp_mem hSne).2, _, (rd_lp_mem hSne).1, by rw [dist_comm]; exact le_rfl⟩
  have hback : ∀ i, (cfg (t + 1) i).1 ∈ rdE (seenSet (cfg (t + 1))) → (cfg t i).1 ∈ E := by
    intro i hi'
    have hS'ne : (seenSet (cfg (t + 1))).Nonempty := ⟨_, own_mem_seenSet _ i⟩
    obtain ⟨-, w, hw, hwD⟩ := (rd_mem_E hS'ne _).mp hi'
    obtain ⟨j, rfl⟩ := (mem_seenSet_iff _ w).mp hw
    by_contra hxi
    obtain ⟨a, -, ha⟩ := hEocc _ hl1E
    obtain ⟨b, -, hb⟩ := hEocc _ hl2E
    have h1 : rdD S ≤ rdD (seenSet (cfg (t + 1))) := by
      have h := rd_le_D (S := seenSet (cfg (t + 1))) (own_mem_seenSet _ a) (own_mem_seenSet _ b)
      rw [ha, hb] at h
      exact h
    have h2 := (hK i j).2 (Or.inl hxi)
    linarith
  have hE' : rdE (seenSet (cfg (t + 1))) = E := by
    obtain ⟨k₀, -, -⟩ := hEocc _ hl1E
    have hS'ne : (seenSet (cfg (t + 1))).Nonempty := ⟨_, own_mem_seenSet _ k₀⟩
    have hDle : rdD (seenSet (cfg (t + 1))) ≤ rdD S := by
      obtain ⟨h1, h2⟩ := rd_lp_mem hS'ne
      obtain ⟨a, ha⟩ := (mem_seenSet_iff _ _).mp h1
      obtain ⟨b, hb⟩ := (mem_seenSet_iff _ _).mp h2
      have h := (hK a b).1
      rw [ha, hb] at h
      exact h
    ext z
    constructor
    · intro hz
      obtain ⟨i, rfl⟩ := (mem_seenSet_iff _ z).mp (rd_E_sub _ hz)
      have hxi := hback i hz
      obtain ⟨-, -, -, -, hstay⟩ := hform i
      rw [hstay hxi]
      exact hxi
    · intro hz
      obtain ⟨k, -, hk'⟩ := hEocc z hz
      refine (rd_mem_E hS'ne z).mpr ⟨(mem_seenSet_iff _ z).mpr ⟨k, hk'⟩, ?_⟩
      obtain ⟨-, y, hy, hyD⟩ := (hmemE z).mp hz
      have hyE : y ∈ E := (hmemE y).mpr ⟨hy, z, hES hz, by rw [dist_comm]; exact hyD⟩
      obtain ⟨m, -, hm'⟩ := hEocc y hyE
      exact ⟨y, (mem_seenSet_iff _ y).mpr ⟨m, hm'⟩, hDle.trans hyD⟩
  refine ⟨hA', hE', fun i hiE => ⟨fun h' => hiE (hback i (by rw [hE']; exact h')), ?_,
    fun hi => ?_⟩⟩
  · rw [hpos' i]
    by_cases hi : i ∈ σ t
    · rw [ite_eq_left hi, ite_eq_right hiE]
      exact dist_stopPoint_le one_pos
    · exact le_of_eq (by rw [ite_eq_right hi])
  · rw [hpos' i, ite_eq_left hi, ite_eq_right hiE]

/-- **Phase (B) ends** (fairness): a fixed non-diametral robot reaches the centre, or the run
becomes collinear. -/
theorem rd_phaseB_goal {n : ℕ} [NeZero n] {σ : RoundSchedule (Fin n)} {cfg : ℕ → RdCfg n}
    {τ : ℕ → Fin n → ℝ} (hr : RdRun n σ cfg τ) (E : Finset P) (c : P) (hcE : rdCent E = c)
    (j : Fin n) :
    ∀ k : ℕ, ∀ t, (∀ i, (cfg t i).2 = A) → rdE (seenSet (cfg t)) = E →
      c ∉ seenSet (cfg t) → (cfg t j).1 ∉ E → dist (cfg t j).1 c ≤ k → RdGoal cfg := by
  have hexit : ∀ s, (∀ i, (cfg s i).2 = A) → rdE (seenSet (cfg s)) = E →
      c ∈ seenSet (cfg s) → RdGoal cfg := by
    intro s hA hE hcS
    by_cases hcol : Collinear ℝ ((seenSet (cfg s) : Finset P) : Set P)
    · exact ⟨s, Or.inl (rd_inv_of_allA hA hcol)⟩
    · exact rd_allA_goal_of_elect hr hA hcol (p := c)
        (Or.inl ⟨by rw [hE, hcE]; exact hcS, by rw [hE, hcE]⟩)
  have hone : ∀ s, (∀ i, (cfg s i).2 = A) → rdE (seenSet (cfg s)) = E →
      c ∉ seenSet (cfg s) → (cfg s j).1 ∉ E →
      RdGoal cfg ∨ ((∀ i, (cfg (s + 1) i).2 = A) ∧ rdE (seenSet (cfg (s + 1))) = E ∧
        c ∉ seenSet (cfg (s + 1)) ∧ (cfg (s + 1) j).1 ∉ E ∧
        dist (cfg (s + 1) j).1 c ≤ dist (cfg s j).1 c ∧
        (j ∈ σ s → dist (cfg (s + 1) j).1 c ≤ dist (cfg s j).1 c - 1)) := by
    intro s hA hE hcS hjE
    by_cases hin : InAlg1 (support (cfg s) A) (support (cfg s) B)
    · left
      refine ⟨s, Or.inl (rd_inv_of_allA hA ?_)⟩
      rcases hin with hcol | ⟨-, hB⟩
      · rwa [rd_supp_union] at hcol
      · rw [rd_suppB_of_allA hA] at hB
        exact absurd hB Finset.not_nonempty_empty
    have hsubE : ¬ seenSet (cfg s) ⊆ E := fun hsub => hjE (hsub (own_mem_seenSet _ j))
    obtain ⟨hA', hE', hmove⟩ := rd_phaseB_step hr rfl hE hcE hA hin hcS hsubE
    obtain ⟨hjE', hjd, hjact⟩ := hmove j hjE
    by_cases hcS' : c ∈ seenSet (cfg (s + 1))
    · exact Or.inl (hexit (s + 1) hA' hE' hcS')
    refine Or.inr ⟨hA', hE', hcS', hjE', hjd, fun hj => ?_⟩
    have hpos := hjact hj
    have hne : stopPoint (cfg s j).1 c (τ s j) 1 ≠ c := by
      intro heq
      apply hcS'
      rw [← heq, ← hpos]
      exact own_mem_seenSet _ j
    rw [hpos]
    exact (stopPoint_progress one_pos hne).2
  intro k
  induction k with
  | zero =>
    intro t hA hE hcS hjE hk
    exfalso
    have h0 : dist (cfg t j).1 c ≤ 0 := by exact_mod_cast hk
    have h1 : (cfg t j).1 = c := dist_le_zero.mp h0
    exact hcS (h1 ▸ own_mem_seenSet _ j)
  | succ k ih =>
    intro t hA hE hcS hjE hk
    obtain ⟨t', ht', hj'⟩ := hr.ssync.2 j t
    have hper := rd_persist (G := RdGoal cfg)
      (fun s => (∀ i, (cfg s i).2 = A) ∧ rdE (seenSet (cfg s)) = E ∧
        c ∉ seenSet (cfg s) ∧ (cfg s j).1 ∉ E ∧ dist (cfg s j).1 c ≤ ((k + 1 : ℕ) : ℝ))
      (fun s hs => (hone s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1).imp id
        (fun h' => ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1.trans hs.2.2.2.2⟩))
      ⟨hA, hE, hcS, hjE, hk⟩ (t' - t)
    rw [Nat.add_sub_of_le ht'] at hper
    rcases hper with hg | ⟨hA1, hE1, hcS1, hjE1, hd1⟩
    · exact hg
    rcases hone t' hA1 hE1 hcS1 hjE1 with hg | ⟨hA2, hE2, hcS2, hjE2, -, hd2⟩
    · exact hg
    refine ih (t' + 1) hA2 hE2 hcS2 hjE2 ?_
    have h3 := hd2 hj'
    push_cast at hd1
    linarith

/-! ### Phase (D): every robot moves to the centroid -/

/-- **One phase-(D) round**: if the next configuration is again in phase (D), then `n·D` drops
by `1`, or `D` does not grow and a point disappears. -/
theorem rd_phaseD_step {n : ℕ} {σ : RoundSchedule (Fin n)} {cfg : ℕ → RdCfg n}
    {τ : ℕ → Fin n → ℝ} (hr : RdRun n σ cfg τ) {t : ℕ} {S : Finset P} {c : P}
    (hSdef : seenSet (cfg t) = S) (hcdef : rdCent (rdE S) = c)
    (hA : ∀ i, (cfg t i).2 = A) (hn : ¬ InAlg1 (support (cfg t) A) (support (cfg t) B))
    (hc : c ∉ S) (hS : S ⊆ rdE S) (hh : ¬ ∃ g, rdHub S g) :
    (∀ i, (cfg (t + 1) i).2 = A) ∧
    (seenSet (cfg (t + 1)) ⊆ rdE (seenSet (cfg (t + 1))) →
      (n : ℝ) * rdD (seenSet (cfg (t + 1))) ≤ n * rdD S - 1 ∨
      (rdD (seenSet (cfg (t + 1))) ≤ rdD S ∧ (seenSet (cfg (t + 1))).card < S.card)) := by
  have hmemS : ∀ i, (cfg t i).1 ∈ S := fun i => hSdef ▸ own_mem_seenSet (cfg t) i
  have hnc : ¬ Collinear ℝ (S : Set P) := by
    intro hcol
    apply hn
    left
    rw [rd_supp_union, hSdef]
    exact hcol
  have hSne : S.Nonempty := rd_nonempty_of_noncol hnc
  have hD : 0 < rdD S := rd_D_pos hnc
  have hES : rdE S = S := Finset.Subset.antisymm (rd_E_sub S) hS
  have hcS : ∀ y ∈ S, dist c y < rdD S := by
    intro y hy
    rw [← hcdef]
    exact rd_dist_cent_lt_of_mem hD (hS hy) (fun z hz => rd_le_D (rd_E_sub S hz) hy)
  have hf : ∀ x col, rdRuleS (seenSet (cfg t)) x col = (col, c) := by
    intro x col
    rw [hSdef, rd_rule_D (S := S) (by rw [hcdef]; exact hc) hS hh, hcdef]
  obtain ⟨hA', hpos⟩ := rd_step_keep hr hA hn (fun _ => c) hf
  have hpos' : ∀ i, (cfg (t + 1) i).1 =
      if i ∈ σ t then stopPoint (cfg t i).1 c (τ t i) 1 else (cfg t i).1 := hpos
  refine ⟨hA', fun hsub' => ?_⟩
  generalize hS'def : seenSet (cfg (t + 1)) = S' at hsub' ⊢
  have hmemS' : ∀ i, (cfg (t + 1) i).1 ∈ S' :=
    fun i => hS'def ▸ own_mem_seenSet (cfg (t + 1)) i
  have hS'mem : ∀ z ∈ S', ∃ i, (cfg (t + 1) i).1 = z :=
    fun z hz => (mem_seenSet_iff (cfg (t + 1)) z).mp (by rw [hS'def]; exact hz)
  obtain ⟨y₀, hy₀, hmax⟩ := S.exists_max_image (fun y => dist y c) hSne
  have hmax' : ∀ i, dist (cfg t i).1 c ≤ dist y₀ c := fun i => hmax _ (hmemS i)
  have hcardpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
  have hcardn : (S.card : ℝ) ≤ n := by
    have h := rd_card_le (cfg t)
    rw [hSdef] at h
    exact_mod_cast h
  have hfar : (S.card : ℝ) * dist y₀ c ≤ ((S.card : ℝ) - 1) * rdD S := by
    have h1 := rd_cent_far (T := rdE S) (hS hy₀) (fun z hz => rd_le_D (rd_E_sub S hz) hy₀)
    rw [hcdef, dist_comm] at h1
    have hcard : (rdE S).card = S.card := by rw [hES]
    rw [hcard] at h1
    exact h1
  have hy₀c : y₀ ≠ c := fun h' => hc (h' ▸ hy₀)
  have hR0 : 0 < dist y₀ c := dist_pos.mpr hy₀c
  have hRD : dist y₀ c ≤ rdD S := by
    by_contra hlt
    push Not at hlt
    have h := mul_lt_mul_of_pos_left hlt hcardpos
    nlinarith
  obtain ⟨i₀, hi₀⟩ := hr.ssync.1 t
  by_cases hR1 : dist y₀ c ≤ 1
  · -- every active robot reaches the centroid
    right
    have hreach : ∀ i ∈ σ t, (cfg (t + 1) i).1 = c := by
      intro i hi
      rw [hpos' i, ite_eq_left hi]
      exact stopPoint_eq_target_of_dist_le one_pos ((hmax' i).trans hR1)
    have hidle : ∀ i, i ∉ σ t → (cfg (t + 1) i).1 = (cfg t i).1 := by
      intro i hi
      rw [hpos' i, ite_eq_right hi]
    obtain ⟨U, hUdef⟩ : ∃ U : Finset P,
        U = (Finset.univ.filter (fun i => i ∉ σ t)).image (fun i => (cfg t i).1) := ⟨_, rfl⟩
    have hmemU : ∀ u, u ∈ U ↔ ∃ i, i ∉ σ t ∧ (cfg t i).1 = u := by
      intro u
      rw [hUdef]
      simp
    have hUS : U ⊆ S := by
      intro u hu
      obtain ⟨i, -, rfl⟩ := (hmemU u).mp hu
      exact hmemS i
    have hUS' : U ⊆ S' := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := (hmemU u).mp hu
      rw [← hidle i hi]
      exact hmemS' i
    have hS'sub : S' ⊆ insert c U := by
      intro z hz
      obtain ⟨i, rfl⟩ := hS'mem z hz
      by_cases hi : i ∈ σ t
      · rw [hreach i hi]
        exact Finset.mem_insert_self _ _
      · rw [hidle i hi]
        exact Finset.mem_insert_of_mem ((hmemU _).mpr ⟨i, hi, rfl⟩)
    have hcS' : c ∈ S' := by
      rw [← hreach i₀ hi₀]
      exact hmemS' i₀
    have hS'ne : S'.Nonempty := ⟨c, hcS'⟩
    have hcS'lt : ∀ w ∈ S', dist c w < rdD S := by
      intro w hw
      rcases Finset.mem_insert.mp (hS'sub hw) with h' | hwU
      · rw [h', dist_self]
        exact hD
      · exact hcS w (hUS hwU)
    have hpair : ∀ u ∈ S', ∀ w ∈ S', dist u w ≤ rdD S := by
      intro u hu w hw
      rcases Finset.mem_insert.mp (hS'sub hu) with h' | huU
      · rw [h']
        exact (hcS'lt w hw).le
      · rcases Finset.mem_insert.mp (hS'sub hw) with h'' | hwU
        · rw [h'', dist_comm]
          exact (hcS _ (hUS huU)).le
        · exact rd_le_D (hUS huU) (hUS hwU)
    have hDle : rdD S' ≤ rdD S := by
      obtain ⟨h1, h2⟩ := rd_lp_mem hS'ne
      exact hpair _ h1 _ h2
    refine ⟨hDle, ?_⟩
    have hnoU : ∀ p ∈ U, ∀ q ∈ U, dist p q < rdD S := by
      intro p hp q hq
      by_contra hpq
      push Not at hpq
      obtain ⟨-, w, hw, hwD⟩ := (rd_mem_E hS'ne c).mp (hsub' hcS')
      have h1 : dist p q ≤ rdD S' := rd_le_D (hUS' hp) (hUS' hq)
      have h2 := hcS'lt w hw
      linarith
    obtain ⟨hl1, hl2⟩ := rd_lp_mem hSne
    obtain ⟨v₁, hv₁S, hv₁U⟩ : ∃ v ∈ S, v ∉ U := by
      by_cases h1 : (longestPair S).1 ∈ U
      · refine ⟨(longestPair S).2, hl2, fun h2 => ?_⟩
        have h3 : rdD S < rdD S := hnoU _ h1 _ h2
        exact lt_irrefl _ h3
      · exact ⟨_, hl1, h1⟩
    obtain ⟨p, hp, q, hq, hpqD, hpv, hqv⟩ := rd_not_hub hv₁S (fun hv => hh ⟨v₁, hv⟩)
    obtain ⟨v₂, hv₂S, hv₂U, hv₂ne⟩ : ∃ v ∈ S, v ∉ U ∧ v ≠ v₁ := by
      by_cases h1 : p ∈ U
      · refine ⟨q, hq, fun h2 => ?_, hqv⟩
        have h3 := hnoU _ h1 _ h2
        linarith
      · exact ⟨p, hp, h1, hpv⟩
    have hUsub : U ⊆ (S.erase v₁).erase v₂ := by
      intro u hu
      refine Finset.mem_erase.mpr ⟨fun h' => hv₂U (h' ▸ hu),
        Finset.mem_erase.mpr ⟨fun h' => hv₁U (h' ▸ hu), hUS hu⟩⟩
    have hc1 := Finset.card_le_card hUsub
    have hc2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hv₂ne, hv₂S⟩)
    have hc3 := Finset.card_erase_add_one hv₁S
    have hc4 := (Finset.card_le_card hS'sub).trans (Finset.card_insert_le c U)
    omega
  · -- every active robot travels at least `1` towards the centroid
    left
    push Not at hR1
    have hform : ∀ i, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ (i ∈ σ t → r ≤ 1 - 1 / dist y₀ c) ∧
        (cfg (t + 1) i).1 = c + r • ((cfg t i).1 - c) := by
      intro i
      rw [hpos' i]
      by_cases hi : i ∈ σ t
      · rw [ite_eq_left hi]
        obtain ⟨r, hr0, hr1, hr⟩ :=
          stopPoint_remaining_fraction (τ t i) one_pos hR1 (hmax' i)
        have h1R : 0 ≤ 1 / dist y₀ c := by positivity
        exact ⟨r, hr0, by linarith, fun _ => hr1, hr⟩
      · rw [ite_eq_right hi]
        exact ⟨1, zero_le_one, le_rfl, fun h' => absurd h' hi, by simp⟩
    obtain ⟨r₀, h00, h01, h0a, h0⟩ := hform i₀
    obtain ⟨-, w, hw, hwD⟩ := (rd_mem_E ⟨_, hmemS' i₀⟩ _).mp (hsub' (hmemS' i₀))
    obtain ⟨j, rfl⟩ := hS'mem w hw
    obtain ⟨rj, hj0, hj1, -, hj⟩ := hform j
    have hb := rd_dist_contract c (cfg t i₀).1 (cfg t j).1 h00 h01 hj0 hj1
    rw [← h0, ← hj] at hb
    have hN : dist y₀ c ≤ (n : ℝ) * (rdD S - dist y₀ c) := by
      have h1 : dist y₀ c ≤ ((S.card : ℝ) - 1) * (rdD S - dist y₀ c) := by nlinarith
      have h2 : ((S.card : ℝ) - 1) * (rdD S - dist y₀ c) ≤ n * (rdD S - dist y₀ c) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hRD)
      linarith
    have key := rd_arith_D h00 (h0a hi₀) hj0 hj1 hR0 hRD hN (Nat.cast_nonneg n)
      (rd_le_D (hmemS i₀) (hmemS j)) (hmax' i₀) (hmax' j)
    have hmul : (n : ℝ) * rdD S' ≤ n * dist (cfg (t + 1) i₀).1 (cfg (t + 1) j).1 :=
      mul_le_mul_of_nonneg_left hwD (Nat.cast_nonneg n)
    have hmul2 := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)
    linarith

/-! ### The whole reduction -/

theorem rd_nonD_goal {n : ℕ} [NeZero n] {σ : RoundSchedule (Fin n)} {cfg : ℕ → RdCfg n}
    {τ : ℕ → Fin n → ℝ} (hr : RdRun n σ cfg τ) {t : ℕ} (hA : ∀ i, (cfg t i).2 = A)
    (hnD : ¬ (rdCent (rdE (seenSet (cfg t))) ∉ seenSet (cfg t) ∧
      seenSet (cfg t) ⊆ rdE (seenSet (cfg t)) ∧ ¬ ∃ g, rdHub (seenSet (cfg t)) g)) :
    RdGoal cfg := by
  by_cases hcol : Collinear ℝ ((seenSet (cfg t) : Finset P) : Set P)
  · exact ⟨t, Or.inl (rd_inv_of_allA hA hcol)⟩
  by_cases hcA : rdCent (rdE (seenSet (cfg t))) ∈ seenSet (cfg t)
  · exact rd_allA_goal_of_elect hr hA hcol (Or.inl ⟨hcA, rfl⟩)
  by_cases hsub : seenSet (cfg t) ⊆ rdE (seenSet (cfg t))
  · have hh : ∃ g, rdHub (seenSet (cfg t)) g := by
      by_contra hh
      exact hnD ⟨hcA, hsub, hh⟩
    obtain ⟨g, hg⟩ := hh
    exact rd_allA_goal_of_elect hr hA hcol (Or.inr ⟨hcA, hsub, hg⟩)
  · obtain ⟨x, hxS, hxE⟩ := Finset.not_subset.mp hsub
    obtain ⟨j, hj⟩ := (mem_seenSet_iff _ x).mp hxS
    obtain ⟨k, hk⟩ := exists_nat_ge (dist (cfg t j).1 (rdCent (rdE (seenSet (cfg t)))))
    exact rd_phaseB_goal hr (rdE (seenSet (cfg t))) _ rfl j k t hA rfl hcA
      (by rw [hj]; exact hxE) hk

/-- **Every all-A configuration leads to `Inv` or singleton-A**, by induction on the phase-(D)
potential `(n·D, number of points)`. -/
theorem rd_typeM {n : ℕ} [NeZero n] {σ : RoundSchedule (Fin n)} {cfg : ℕ → RdCfg n}
    {τ : ℕ → Fin n → ℝ} (hr : RdRun n σ cfg τ) :
    ∀ k m : ℕ, ∀ t, (∀ i, (cfg t i).2 = A) → (n : ℝ) * rdD (seenSet (cfg t)) ≤ k →
      (seenSet (cfg t)).card ≤ m → RdGoal cfg := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro t hA hk hm
      by_cases hcol : Collinear ℝ ((seenSet (cfg t) : Finset P) : Set P)
      · exact ⟨t, Or.inl (rd_inv_of_allA hA hcol)⟩
      by_cases hD : rdCent (rdE (seenSet (cfg t))) ∉ seenSet (cfg t) ∧
          seenSet (cfg t) ⊆ rdE (seenSet (cfg t)) ∧ ¬ ∃ g, rdHub (seenSet (cfg t)) g
      swap
      · exact rd_nonD_goal hr hA hD
      have hin : ¬ InAlg1 (support (cfg t) A) (support (cfg t) B) := by
        rintro (hc | ⟨-, hB⟩)
        · rw [rd_supp_union] at hc
          exact hcol hc
        · rw [rd_suppB_of_allA hA] at hB
          exact Finset.not_nonempty_empty hB
      obtain ⟨hA', hdec⟩ := rd_phaseD_step hr rfl rfl hA hin hD.1 hD.2.1 hD.2.2
      by_cases hcol' : Collinear ℝ ((seenSet (cfg (t + 1)) : Finset P) : Set P)
      · exact ⟨t + 1, Or.inl (rd_inv_of_allA hA' hcol')⟩
      by_cases hD' : rdCent (rdE (seenSet (cfg (t + 1)))) ∉ seenSet (cfg (t + 1)) ∧
          seenSet (cfg (t + 1)) ⊆ rdE (seenSet (cfg (t + 1))) ∧
          ¬ ∃ g, rdHub (seenSet (cfg (t + 1))) g
      swap
      · exact rd_nonD_goal hr hA' hD'
      rcases hdec hD'.2.1 with hlt | ⟨hle, hcard⟩
      · have hD'0 : 0 ≤ (n : ℝ) * rdD (seenSet (cfg (t + 1))) :=
          mul_nonneg (Nat.cast_nonneg _) (rd_D_nonneg _)
        have hk1 : 1 ≤ k := by
          have h1 : (1 : ℝ) ≤ k := by linarith
          exact_mod_cast h1
        refine ihk (k - 1) (by omega) n (t + 1) hA' ?_ (rd_card_le _)
        rw [Nat.cast_sub hk1, Nat.cast_one]
        linarith
      · refine ihm _ (lt_of_lt_of_le hcard hm) (t + 1) hA' ?_ le_rfl
        have h1 : (n : ℝ) * rdD (seenSet (cfg (t + 1))) ≤ n * rdD (seenSet (cfg t)) :=
          mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
        linarith

theorem exists_reducer : ∃ (e : LocalRule) (D : GlobalRule), Equivariant e D ∧
    ∀ (n : ℕ), 3 ≤ n → ∀ (σ : RoundSchedule (Fin n)), IsSSync σ →
      ∀ (cfg : ℕ → Variants.Gathering.TwoColourProgram.Config n) (τ : ℕ → Fin n → ℝ),
        (∀ t, IsHybridStep D 1 (σ t) (τ t) (cfg t) (cfg (t + 1))) →
        (∀ i, (cfg 0 i).2 = A) →
        ∃ T, Inv (cfg T) ∨ SingletonA (cfg T) := by
  refine ⟨rdLocal, rdRule, rd_equivariant, ?_⟩
  intro n hn σ hσ cfg τ hstep h0
  have : NeZero n := ⟨by omega⟩
  obtain ⟨k, hk⟩ := exists_nat_ge ((n : ℝ) * rdD (seenSet (cfg 0)))
  exact rd_typeM ⟨hσ, hstep⟩ k _ 0 h0 hk le_rfl

end MobilityMatters.Survey.Gathering.LightsSsyncHybrid
