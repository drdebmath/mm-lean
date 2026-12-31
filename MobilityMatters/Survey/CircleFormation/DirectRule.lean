module

public import MobilityMatters.Survey.CircleFormation.DirectRuleGeometry
public import MobilityMatters.Plane.SmallestDisk

@[expose] public section

/-!
# The direct rule for circle formation (our own program)

One oblivious, deterministic rule for every team size, for ASYNC robots without chirality and with
non-rigid moves (hub task #6903, contract of 24 Dec 2026).  It is **our own program**: not the
algorithm of [Flocchini2017Uniform], [Defago2002Circle] or [Defago2008NonUniform].

`C` is the smallest enclosing circle of the snapshot, with centre `c` and radius `R`; a *ray* starts
at `c`.  A robot at `p` does the first that applies:
1. `p` is on `C` (or `R = 0`): stay.
2. A robot is at `c`: if it is `p`, go to a point of `C` on an unoccupied ray; otherwise stay.
3. A robot strictly inside `C` is farther out on the ray of `p`: stay.
4. The point of `C` on the ray of `p` is free: go there.
5. Otherwise go to a point of `C` whose direction differs from that of `p`, by at most a quarter of
   the distance of directions to every robot on another ray (and at most `1/2`, which follows from
   that as soon as another ray is occupied, since distances of directions are at most `2`).

The choices in 2 and 5 are made in the robot's own frame.  Only the relation `Choice` is used in the
proof, and it is invariant under similarities (`Choice.of_map`), reflections included.

| statement | Lean name | status |
|---|---|---|
| the rule as a relation between snapshot and destination | `Choice` | DEFINED |
| every snapshot has a destination | `exists_choice` | PROVED |
| the relation does not depend on the frame | `Choice.of_map` | PROVED |
| the program and its specification in every frame | `ruleDest`, `ruleDest_spec` | DEFINED, PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.CircleFormation.DirectRule

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

/-- A robot strictly inside the circle of radius `R` is farther out than `u` on the ray of `u`. -/
def FartherInside (R : ℝ) (V : Set P) (u : P) : Prop :=
  ∃ v ∈ V, dir v = dir u ∧ ‖u‖ < ‖v‖ ∧ ‖v‖ < R

/-- **The rule**, relative to the centre: from the occupied vectors `V` the robot at `u` may choose
the destination `D`. -/
structure Choice (R : ℝ) (V : Set P) (u D : P) : Prop where
  /-- step 1 -/
  onCircle : ‖u‖ = R → D = u
  /-- step 2, the robot at the centre -/
  centre : ‖u‖ ≠ R → u = 0 → ‖D‖ = R ∧ ∀ v ∈ V, v ≠ 0 → dir v ≠ dir D
  /-- step 2, the other robots -/
  waitCentre : ‖u‖ ≠ R → u ≠ 0 → (0 : P) ∈ V → D = u
  /-- step 3 -/
  waitRay : ‖u‖ ≠ R → u ≠ 0 → (0 : P) ∉ V → FartherInside R V u → D = u
  /-- step 4 -/
  radial : ‖u‖ ≠ R → u ≠ 0 → (0 : P) ∉ V → ¬ FartherInside R V u → R • dir u ∉ V → D = R • dir u
  /-- step 5 -/
  lateral : ‖u‖ ≠ R → u ≠ 0 → (0 : P) ∉ V → ¬ FartherInside R V u → R • dir u ∈ V →
    ‖D‖ = R ∧ dir D ≠ dir u ∧ ‖dir D - dir u‖ ≤ 1 / 2 ∧
      ∀ v ∈ V, dir v ≠ dir u → ‖dir D - dir u‖ ≤ ‖dir v - dir u‖ / 4

/-! ## Every snapshot has a destination -/

/-- Unit vectors different from a unit vector `a` exist arbitrarily close to it. -/
theorem exists_unit_near {a : P} (ha : ‖a‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : P, ‖d‖ = 1 ∧ d ≠ a ∧ ‖d - a‖ ≤ ε := by
  let b : P := !₂[-a 1, a 0]
  have hab : inner ℝ a b = (0 : ℝ) := by
    simp [b, PiLp.inner_apply, Fin.sum_univ_two]; ring
  have hb : ‖b‖ = 1 := by
    rw [EuclideanSpace.norm_eq] at ha ⊢
    simp only [Fin.sum_univ_two, b] at ha ⊢
    rw [← ha]; congr 1; simp; ring
  let z : P := a + (ε / 2) • b
  have hiz : inner ℝ a z = (1 : ℝ) := by
    simp only [z]
    rw [inner_add_right, real_inner_smul_right, hab, real_inner_self_eq_norm_sq, ha]; norm_num
  have hz0 : z ≠ 0 := ne_zero_of_inner_pos (h := a) (by rw [hiz]; norm_num)
  have hza : ‖z - a‖ = ε / 2 := by
    simp only [z, add_sub_cancel_left]
    rw [norm_smul, hb, mul_one, Real.norm_of_nonneg (by linarith)]
  have h1 : 1 ≤ ‖z‖ := by
    have := real_inner_le_norm a z
    rwa [hiz, ha, one_mul] at this
  have h2 : ‖z‖ ≤ 1 + ε / 2 := by
    have := norm_add_le a ((ε / 2) • b)
    rw [ha, norm_smul, hb, mul_one, Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ ε / 2)] at this
    exact this
  refine ⟨dir z, norm_dir hz0, fun he => ?_, ?_⟩
  · have hz := eq_smul_of_dir he
    have h3 := congrArg (fun v => inner ℝ a v) hz
    simp only [real_inner_smul_right, hiz, real_inner_self_eq_norm_sq, ha] at h3
    have h4 : ‖z‖ = 1 := by linarith
    rw [h4, one_smul] at hz
    rw [hz, sub_self, norm_zero] at hza
    linarith
  · have h3 : ‖dir z - z‖ = ‖z‖ - 1 := by
      have : dir z - z = (1 - ‖z‖) • dir z := by
        rw [sub_smul, norm_smul_dir, one_smul]
      rw [this, norm_smul, norm_dir hz0, mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      ring
    calc ‖dir z - a‖ = ‖(dir z - z) + (z - a)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ ε := by rw [h3, hza]; linarith

/-- Finitely many vectors leave a gap around a direction. -/
theorem exists_gap {V : Set P} (hV : V.Finite) (a : P) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ v ∈ V, dir v ≠ a → ε ≤ ‖dir v - a‖ / 4 := by
  induction V, hV using Set.Finite.induction_on with
  | empty => exact ⟨1 / 2, by norm_num, le_rfl, by simp⟩
  | @insert v V _ _ ih =>
    obtain ⟨ε, h0, h1, h2⟩ := ih
    by_cases hv : dir v = a
    · exact ⟨ε, h0, h1, fun w hw hwa => by
        rcases hw with rfl | hw
        · exact absurd hv hwa
        · exact h2 w hw hwa⟩
    · have hp : 0 < ‖dir v - a‖ / 4 := by
        have := norm_pos_iff.2 (sub_ne_zero.2 hv); linarith
      refine ⟨min ε (‖dir v - a‖ / 4), lt_min h0 hp, (min_le_left _ _).trans h1, fun w hw hwa => ?_⟩
      rcases hw with rfl | hw
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h2 w hw hwa)

/-- **The rule always has a destination.** -/
theorem exists_choice {R : ℝ} {V : Set P} (hV : V.Finite) {u : P} (hu : ‖u‖ ≤ R) :
    ∃ D, Choice R V u D := by
  by_cases h1 : ‖u‖ = R
  · exact ⟨u, fun _ => rfl, fun h => absurd h1 h, fun h => absurd h1 h, fun h => absurd h1 h,
      fun h => absurd h1 h, fun h => absurd h1 h⟩
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg u) (lt_of_le_of_ne hu h1)
  have hRd : ∀ d : P, ‖d‖ = 1 → ‖R • d‖ = R ∧ dir (R • d) = d := fun d hd =>
    ⟨by rw [norm_smul, hd, mul_one, Real.norm_of_nonneg hR.le], dir_smul_unit hd hR⟩
  by_cases h2 : u = 0
  · let a : P := !₂[1, 0]
    have ha : ‖a‖ = 1 := by simp [a, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    obtain ⟨ε, h0, -, hgap⟩ := exists_gap hV a
    obtain ⟨d, hd, hda, hde⟩ : ∃ d : P, ‖d‖ = 1 ∧ (d ≠ a) ∧ ‖d - a‖ ≤ ε := exists_unit_near ha h0
    refine ⟨R • d, fun h => absurd h h1, fun _ _ => ⟨(hRd d hd).1, fun v hv _ => ?_⟩,
      fun _ h => absurd h2 h, fun _ h => absurd h2 h, fun _ h => absurd h2 h,
      fun _ h => absurd h2 h⟩
    rw [(hRd d hd).2]
    intro he
    have h3 := hgap v hv (he ▸ hda)
    rw [he] at h3
    have : 0 < ‖d - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hda)
    linarith
  by_cases h3 : (0 : P) ∈ V
  · exact ⟨u, fun _ => rfl, fun _ h => absurd h h2, fun _ _ _ => rfl, fun _ _ h => absurd h3 h,
      fun _ _ h => absurd h3 h, fun _ _ h => absurd h3 h⟩
  by_cases h4 : FartherInside R V u
  · exact ⟨u, fun _ => rfl, fun _ h => absurd h h2, fun _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ _ h => absurd h4 h, fun _ _ _ h => absurd h4 h⟩
  by_cases h5 : R • dir u ∈ V
  · obtain ⟨ε, h0, hε, hgap⟩ := exists_gap hV (dir u)
    obtain ⟨d, hd, hda, hde⟩ := exists_unit_near (norm_dir h2) h0
    refine ⟨R • d, fun h => absurd h h1, fun _ h => absurd h h2, fun _ _ h => absurd h h3,
      fun _ _ _ h => absurd h h4, fun _ _ _ _ h => absurd h5 h, fun _ _ _ _ _ => ?_⟩
    rw [(hRd d hd).2]
    exact ⟨(hRd d hd).1, hda, hde.trans hε, fun v hv hva => hde.trans (hgap v hv hva)⟩
  · exact ⟨R • dir u, fun h => absurd h h1, fun _ h => absurd h h2, fun _ _ h => absurd h h3,
      fun _ _ _ h => absurd h h4, fun _ _ _ _ _ => rfl, fun _ _ _ _ h => absurd h h5⟩

/-! ## The rule does not depend on the frame -/

/-- **Similarity invariance**: a destination chosen in the image of the snapshot under a linear map
that multiplies lengths by `s > 0` is the image of a destination of the snapshot itself. -/
theorem Choice.of_map {L : P →ₗ[ℝ] P} {s : ℝ} (hs : 0 < s) (hL : ∀ v, ‖L v‖ = s * ‖v‖)
    {R : ℝ} {V : Set P} {u D : P} (h : Choice (s * R) (L '' V) (L u) (L D)) : Choice R V u D := by
  have inj : Function.Injective L := by
    intro x y hxy
    have h1 := hL (x - y)
    rw [map_sub, hxy, sub_self, norm_zero] at h1
    rcases mul_eq_zero.1 h1.symm with h2 | h2
    · exact absurd h2 hs.ne'
    · exact sub_eq_zero.1 (norm_eq_zero.1 h2)
  have hdir : ∀ v, dir (L v) = s⁻¹ • L (dir v) := by
    intro v
    rw [dir, dir, hL, map_smul, smul_smul, mul_inv]
  have hsub : ∀ v w, ‖dir (L v) - dir (L w)‖ = ‖dir v - dir w‖ := by
    intro v w
    rw [hdir, hdir, ← smul_sub, ← map_sub, norm_smul, hL, norm_inv, Real.norm_of_nonneg hs.le,
      ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  have hdeq : ∀ v w, dir (L v) = dir (L w) ↔ dir v = dir w := by
    intro v w
    rw [← sub_eq_zero, ← norm_eq_zero, hsub, norm_eq_zero, sub_eq_zero]
  have hnR : ∀ v, ‖L v‖ = s * R ↔ ‖v‖ = R := fun v => by
    rw [hL]; exact mul_right_inj' hs.ne'
  have h0 : ∀ v, L v = 0 ↔ v = 0 := fun v =>
    ⟨fun e => inj (e.trans (map_zero L).symm), fun e => by rw [e, map_zero]⟩
  have h0V : (0 : P) ∈ L '' V ↔ (0 : P) ∈ V := by
    rw [← inj.mem_set_image (s := V) (a := 0), map_zero]
  have hF : FartherInside (s * R) (L '' V) (L u) ↔ FartherInside R V u := by
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, a, b, c⟩
      rw [hL, hL] at b
      rw [hL] at c
      exact ⟨v, hv, (hdeq _ _).1 a, lt_of_mul_lt_mul_left b hs.le, lt_of_mul_lt_mul_left c hs.le⟩
    · rintro ⟨v, hv, a, b, c⟩
      refine ⟨_, ⟨v, hv, rfl⟩, (hdeq _ _).2 a, ?_, ?_⟩
      · rw [hL, hL]; exact mul_lt_mul_of_pos_left b hs
      · rw [hL]; exact mul_lt_mul_of_pos_left c hs
  have hpt : (s * R) • dir (L u) = L (R • dir u) := by
    rw [hdir, smul_smul, map_smul]; congr 1; field_simp
  have hptV : (s * R) • dir (L u) ∈ L '' V ↔ R • dir u ∈ V := by
    rw [hpt, inj.mem_set_image]
  refine ⟨fun a => inj (h.onCircle ((hnR _).2 a)), fun a b => ?_, fun a b c => ?_,
    fun a b c d => ?_, fun a b c d e => ?_, fun a b c d e => ?_⟩
  · obtain ⟨p, q⟩ := h.centre (mt (hnR _).1 a) ((h0 _).2 b)
    exact ⟨(hnR _).1 p, fun v hv hv0 he =>
      q _ ⟨v, hv, rfl⟩ (mt (h0 _).1 hv0) ((hdeq _ _).2 he)⟩
  · exact inj (h.waitCentre (mt (hnR _).1 a) (mt (h0 _).1 b) (h0V.2 c))
  · exact inj (h.waitRay (mt (hnR _).1 a) (mt (h0 _).1 b) (mt h0V.1 c) (hF.2 d))
  · refine inj ((h.radial (mt (hnR _).1 a) (mt (h0 _).1 b) (mt h0V.1 c) (mt hF.1 d)
      (mt hptV.1 e)).trans hpt)
  · obtain ⟨p, q, r, t⟩ := h.lateral (mt (hnR _).1 a) (mt (h0 _).1 b) (mt h0V.1 c) (mt hF.1 d)
      (hptV.2 e)
    rw [hsub] at r t
    refine ⟨(hnR _).1 p, mt (hdeq _ _).2 q, r, fun v hv hvu => ?_⟩
    have := t _ ⟨v, hv, rfl⟩ (mt (hdeq _ _).1 hvu)
    rwa [hsub] at this

/-! ## The program -/

/-- The destinations of the robot at `p` in the snapshot `S`, as points. -/
def ChoiceAt (S : Finset P) (p D : P) : Prop :=
  Choice (radius S) ((fun x => x - center S) '' (S : Set P)) (p - center S) (D - center S)

open Classical in
/-- **The program**: a destination allowed by the rule, chosen in the robot's own coordinates. -/
noncomputable def ruleDest (S : Finset P) (p : P) : P :=
  if h : ∃ D, ChoiceAt S p D then Classical.choose h else p

/-- **The program follows the rule in every frame.** -/
theorem ruleDest_spec (F : Frame) {S : Finset P} {p : P} (hp : p ∈ S) :
    ChoiceAt S p (F.toGlobal (ruleDest (S.image F.toLocal) (F.toLocal p))) := by
  have hS : S.Nonempty := ⟨p, hp⟩
  have hp' : F.toLocal p ∈ S.image F.toLocal := Finset.mem_image_of_mem _ hp
  have ex : ∃ D, ChoiceAt (S.image F.toLocal) (F.toLocal p) D := by
    obtain ⟨D, hD⟩ := exists_choice (V := (fun x => x - center (S.image F.toLocal)) ''
      ((S.image F.toLocal : Finset P) : Set P)) ((Finset.finite_toSet _).image _)
      (u := F.toLocal p - center (S.image F.toLocal)) (R := radius (S.image F.toLocal))
      (by rw [← dist_eq_norm]; exact (isSED_center ⟨_, hp'⟩).1 _ hp')
    exact ⟨D + center (S.image F.toLocal), by rw [ChoiceAt, add_sub_cancel_right]; exact hD⟩
  have hD : ChoiceAt (S.image F.toLocal) (F.toLocal p)
      (ruleDest (S.image F.toLocal) (F.toLocal p)) := by
    rw [ruleDest, dite_eq_left ex]; exact Classical.choose_spec ex
  generalize ruleDest (S.image F.toLocal) (F.toLocal p) = D at hD ⊢
  have hlin : ∀ x y, F.toLocal x - F.toLocal y = linF F (x - y) := fun x y => by
    rw [toLocal_eq_linF, toLocal_eq_linF, ← map_sub]; congr 1; abel
  have hnorm : ∀ v, ‖linF F v‖ = F.scale * ‖v‖ := fun v => by
    have := frame_dist F v 0
    rwa [dist_eq_norm, hlin, sub_zero, dist_zero_right] at this
  refine Choice.of_map (L := linF F) F.scale_pos hnorm ?_
  rw [ChoiceAt, center_frame F hS, radius_frame F hS] at hD
  convert hD using 1
  · ext x
    simp only [Set.mem_image, Finset.coe_image, Finset.mem_coe]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨_, ⟨y, hy, rfl⟩, hlin _ _⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨_, ⟨y, hy, rfl⟩, (hlin _ _).symm⟩
  · exact (hlin _ _).symm
  · rw [← hlin, Frame.toLocal_toGlobal]

end MobilityMatters.Survey.CircleFormation.DirectRule
