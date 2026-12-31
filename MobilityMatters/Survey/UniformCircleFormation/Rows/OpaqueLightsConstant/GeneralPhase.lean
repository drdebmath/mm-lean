module

public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant.Contract
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant.CirclePhase
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Geometry.Euclidean.Basic
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Ordinal.Basic

@[expose] public section

/-!
# UCF, opaque lights, ASYNC, phase 3: from a circle, robots not all equivalent (split of hub task #6287)

| Source | Lean name | Status |
|---|---|---|
| [Feletti2024Optimal] sect. 6, Lemmas 3 to 7 (periodic configurations) | `general_phase` | PROVED |

At least seven robots on a circle that no group of symmetries makes all equivalent.

The statement is the one of the paper; the algorithm is our own. The robots split into a group `U`
(at least three, at most half of the team) and the group `A` of the others, by a choice that does
not depend on the frame (`exists_roles`). The slots are a regular polygon on the concentric circle
of radius `27 r`; they depend only on `A` and on the cyclic order (`Plan`). A robot keeps its
private memory in its *position*: it moves to a point from which the vector to any one landmark
encodes, by a fixed function `memF` (`exists_memory`, by choice), its next destination. `A` loads
its memory while `U` stands still on the circle, and flies in three hops with `U` as landmarks;
then `U` flies with `A` as landmarks. The colours are a group and a level (`GCol`, 20 colours), and
a level opens only when the robots are at the levels it needs (`GW.Req`). The phase takes 14
epochs. The rule uses exact real positions and the axiom of choice, as the model allows; it is not
a finite-precision algorithm.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant

open MobilityMatters.Plane
open MobilityMatters.Assemble.PlaneEvents

/-- The unit vector at the angle `t`. -/
noncomputable def dir (t : ℝ) : P := !₂[Real.cos t, Real.sin t]

/-- `g` is a **similarity** of the plane. -/
def IsSim (g : P ≃ P) : Prop := ∃ k : ℝ, 0 < k ∧ ∀ x y, dist (g x) (g y) = k * dist x y

/-- The rank of `x` in `S` by the angle `θ`. -/
noncomputable def rk (θ : P → ℝ) (S : Finset P) (x : P) : ℕ :=
  (S.filter fun y => θ y ≤ θ x).card

/-- **The plan**: `T x` is the slot of the point `x` of `S`, on the circle of radius `27 r`. The slots
keep the cyclic order of `S`, and the mean angle between a point of `A` and its slot is `0`. -/
def Plan (o : P) (r : ℝ) (A S : Finset P) (T : P → P) : Prop :=
  ∃ θ : P → ℝ, (∀ x ∈ S, x = o + r • dir (θ x)) ∧
    (∀ x ∈ S, ∀ y ∈ S, |θ x - θ y| < 2 * Real.pi) ∧
    ∀ x ∈ S, T x = o + (27 * r) • dir (2 * Real.pi * rk θ S x / S.card +
      (∑ a ∈ A, (θ a - 2 * Real.pi * rk θ S a / S.card)) / A.card)

/-- Fewer than continuum many finite sets of reals do not cover a set of continuum many reals. -/
theorem mem_exists_not_mem {A : Type} (hA : Cardinal.mk A < Cardinal.continuum) (s : A → Set ℝ)
    (hs : ∀ a, (s a).Finite) (I : Set ℝ) (hI : Cardinal.continuum ≤ Cardinal.mk I) :
    ∃ l ∈ I, ∀ a, l ∉ s a := by
  by_contra hcon
  push Not at hcon
  have hsub : I ⊆ ⋃ a, s a := fun l hl => Set.mem_iUnion.2 (hcon l hl)
  have h1 : Cardinal.mk (⋃ a, s a) ≤ Cardinal.mk A * Cardinal.aleph0 :=
    (Cardinal.mk_iUnion_le s).trans
      (mul_le_mul_right (ciSup_le' fun a => (hs a).lt_aleph0.le) _)
  have h2 : Cardinal.mk A * Cardinal.aleph0 < Cardinal.continuum :=
    Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hA Cardinal.aleph0_lt_continuum
  exact absurd (hI.trans ((Cardinal.mk_le_mk_of_subset hsub).trans h1)) (not_le.2 h2)

open Classical in
/-- Abstract form: at most continuum many tasks can choose parameters with disjoint key sets, so one
function gives every task its value on its keys. -/
theorem mem_abstract {ι K V : Type} [Nonempty V] (hι : Cardinal.mk ι ≤ Cardinal.continuum)
    (I : ι → Set ℝ) (hI : ∀ i, Cardinal.continuum ≤ Cardinal.mk (I i))
    (keys : ι → ℝ → Finset K) (hfin : ∀ i k, {l | l ∈ I i ∧ k ∈ keys i l}.Finite)
    (val : ι → ℝ → V) :
    ∃ F : K → V, ∀ i, ∃ l ∈ I i, ∀ k ∈ keys i l, F k = val i l := by
  obtain ⟨r, wo, hr⟩ := Cardinal.exists_ord_eq ι
  have step : ∀ i (f : ∀ j, r j i → ℝ), ∃ l ∈ I i, ∀ j (h : r j i), ∀ k ∈ keys j (f j h),
      k ∉ keys i l := by
    intro i f
    have hA : Cardinal.mk {j // r j i} < Cardinal.continuum :=
      lt_of_lt_of_le (Cardinal.card_typein_lt i hr) hι
    obtain ⟨l, hl, h⟩ := mem_exists_not_mem hA
      (fun j => ⋃ k ∈ keys j.1 (f j.1 j.2), {l | l ∈ I i ∧ k ∈ keys i l})
      (fun j => (keys j.1 (f j.1 j.2)).finite_toSet.biUnion fun k _ => hfin i k) (I i) (hI i)
    refine ⟨l, hl, fun j hj k hk hk' => h ⟨j, hj⟩ ?_⟩
    simp only [Set.mem_iUnion]
    exact ⟨k, hk, hl, hk'⟩
  choose g hgI hg using step
  let c : ι → ℝ := wo.wf.fix g
  have hc : ∀ i, c i = g i fun j _ => c j := fun i => wo.wf.fix_eq g i
  have hdis : ∀ i j, r j i → ∀ k ∈ keys j (c j), k ∉ keys i (c i) := by
    intro i j hji k hk
    rw [hc i]
    exact hg i (fun j _ => c j) j hji k hk
  have huniq : ∀ i j k, k ∈ keys i (c i) → k ∈ keys j (c j) → i = j := by
    intro i j k hi hj
    rcases trichotomous_of r i j with h | h | h
    · exact absurd hj (hdis j i h k hi)
    · exact h
    · exact absurd hi (hdis i j h k hj)
  refine ⟨fun k => if h : ∃ i, k ∈ keys i (c i) then val h.choose (c h.choose)
    else Classical.arbitrary V, fun i => ⟨c i, ?_, fun k hk => ?_⟩⟩
  · rw [hc i]; exact hgI i _
  · have h : ∃ i, k ∈ keys i (c i) := ⟨i, hk⟩
    simp only [dite_eq_left h]
    rw [huniq _ _ k h.choose_spec hk]

/-- The plane has continuum many points. -/
theorem mem_mk_plane : Cardinal.mk P = Cardinal.continuum := by
  apply le_antisymm
  · have h : Function.Injective fun x : P => (x 0, x 1) := by
      intro x y h
      simp only [Prod.mk.injEq] at h
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    have := Cardinal.mk_le_of_injective h
    simpa [Cardinal.mk_real] using this
  · have h : Function.Injective fun l : ℝ => (!₂[l, 0] : P) := by
      intro x y h
      simpa using congrArg (fun p : P => p 0) h
    simpa [Cardinal.mk_real] using Cardinal.mk_le_of_injective h

/-- `dir` is injective on an open interval of length at most `2π`. -/
theorem mem_dir_injOn {a b : ℝ} (h : b ≤ a + 2 * Real.pi) : Set.InjOn dir (Set.Ioo a b) := by
  intro s hs t ht hst
  have h0 : Real.cos s = Real.cos t := by simpa [dir] using congrArg (fun p : P => p 0) hst
  have h1 : Real.sin s = Real.sin t := by simpa [dir] using congrArg (fun p : P => p 1) hst
  have h2 : Real.cos (s - t) = 1 := by
    rw [Real.cos_sub, h0, h1]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hs.1, ht.2]) (by linarith [hs.2, ht.1])).1 h2
  linarith

/-- The path of a task: a line (`true`) or a circle (`false`). -/
noncomputable def mem_path (k : Bool) (o v : P) (r l : ℝ) : P :=
  if k then o + l • v else o + r • dir l

open Classical in
/-- One memory function serves every task whose path is injective on its interval. -/
theorem mem_paths : ∃ F : P → P × Finset P, ∀ (k : Bool) (o v : P) (r a b : ℝ), a < b →
    Set.InjOn (mem_path k o v r) (Set.Ioo a b) → ∀ (Q : Finset P) (t : P) (W : Finset P),
    ∃ l ∈ Set.Ioo a b, ∀ q ∈ Q, F (q - mem_path k o v r l) =
      (t - mem_path k o v r l, W.image fun x => x - mem_path k o v r l) := by
  let T := Bool × P × P × ℝ × ℝ × ℝ × Finset P × P × Finset P
  let pa : T → ℝ → P := fun i => mem_path i.1 i.2.1 i.2.2.1 i.2.2.2.1
  let J : T → Set ℝ := fun i => Set.Ioo i.2.2.2.2.1 i.2.2.2.2.2.1
  let G : T → Prop := fun i => i.2.2.2.2.1 < i.2.2.2.2.2.1 ∧ Set.InjOn (pa i) (J i)
  have hinf : Infinite P := by
    rw [Cardinal.infinite_iff, mem_mk_plane]; exact Cardinal.aleph0_le_continuum
  have hT : Cardinal.mk T ≤ Cardinal.continuum := by
    simp [T, Cardinal.mk_prod, mem_mk_plane, Cardinal.mk_real, Cardinal.mk_finset_of_infinite]
  obtain ⟨F, hF⟩ := mem_abstract (ι := {i : T // G i}) (V := P × Finset P)
    ((Cardinal.mk_subtype_le _).trans hT) (fun i => J i.1)
    (fun i => (Cardinal.mk_Ioo_real i.2.1).ge)
    (fun i l => i.1.2.2.2.2.2.2.1.image fun q => q - pa i.1 l)
    (by
      intro i k
      refine (i.1.2.2.2.2.2.2.1.finite_toSet.biUnion (t := fun q => {l | l ∈ J i.1 ∧ q - pa i.1 l = k})
        fun q _ => Set.Subsingleton.finite ?_).subset ?_
      · intro l hl m hm
        exact i.2.2 hl.1 hm.1 (sub_right_injective (hl.2.trans hm.2.symm))
      · intro l hl
        obtain ⟨q, hq, h⟩ := Finset.mem_image.1 hl.2
        simp only [Set.mem_iUnion]
        exact ⟨q, hq, hl.1, h⟩)
    (fun i l => (i.1.2.2.2.2.2.2.2.1 - pa i.1 l, i.1.2.2.2.2.2.2.2.2.image fun x => x - pa i.1 l))
  refine ⟨F, fun k o v r a b hab hinj Q t W => ?_⟩
  obtain ⟨l, hl, h⟩ := hF ⟨(k, o, v, r, a, b, Q, t, W), hab, hinj⟩
  exact ⟨l, hl, fun q hq => h _ (Finset.mem_image_of_mem _ hq)⟩

open Classical in
/-- **A memory in the position**: one function `F` such that on every line and on every circle, in every
interval, there is a point from which `F` reads a given target and a given finite set at all of `Q`. -/
theorem exists_memory : ∃ F : P → P × Finset P,
  (∀ (o v : P) (a b : ℝ), v ≠ 0 → a < b → ∀ (Q : Finset P) (t : P) (W : Finset P),
    ∃ l, a < l ∧ l < b ∧ ∀ q ∈ Q, F (q - (o + l • v)) = (t - (o + l • v), W.image fun x => x - (o + l • v))) ∧
  (∀ (o : P) (r a b : ℝ), 0 < r → a < b → ∀ (Q : Finset P) (t : P) (W : Finset P),
    ∃ l, a < l ∧ l < b ∧ ∀ q ∈ Q, F (q - (o + r • dir l)) = (t - (o + r • dir l), W.image fun x => x - (o + r • dir l))) := by
  obtain ⟨F, hF⟩ := mem_paths
  refine ⟨F, fun o v a b hv hab Q t W => ?_, fun o r a b hr hab Q t W => ?_⟩
  · obtain ⟨l, hl, h⟩ := hF true o v 0 a b hab (by
      intro s _ u _ h
      simp only [mem_path, ite_true] at h
      exact smul_left_injective ℝ hv (add_left_cancel h)) Q t W
    exact ⟨l, hl.1, hl.2, by simpa [mem_path] using h⟩
  · have hpi := Real.pi_pos
    obtain ⟨l, hl, h⟩ := hF false o 0 r a (min b (a + 2 * Real.pi))
      (lt_min hab (by linarith)) (by
      intro s hs u hu h
      simp only [mem_path, Bool.false_eq_true, ite_false] at h
      exact mem_dir_injOn (min_le_right _ _) hs hu
        (smul_right_injective P hr.ne' (add_left_cancel h))) Q t W
    exact ⟨l, hl.1, hl.2.trans_le (min_le_left _ _), by simpa [mem_path] using h⟩

/-- The identity is a similarity. -/
theorem role_sim_refl : IsSim (Equiv.refl P) := ⟨1, one_pos, fun x y => by simp⟩

/-- A composition of similarities is a similarity. -/
theorem role_sim_trans {g h : P ≃ P} (hg : IsSim g) (hh : IsSim h) : IsSim (g.trans h) := by
  obtain ⟨k, hk, hg⟩ := hg
  obtain ⟨m, hm, hh⟩ := hh
  exact ⟨m * k, mul_pos hm hk, fun x y => by simp [hh, hg, mul_assoc]⟩

/-- The inverse of a similarity is a similarity. -/
theorem role_sim_symm {g : P ≃ P} (hg : IsSim g) : IsSim g.symm := by
  obtain ⟨k, hk, hg⟩ := hg
  refine ⟨k⁻¹, inv_pos.2 hk, fun x y => ?_⟩
  have := hg (g.symm x) (g.symm y)
  simp only [Equiv.apply_symm_apply] at this
  rw [this, inv_mul_cancel_left₀ hk.ne']

open Classical in
/-- The image under a composition. -/
theorem role_image_trans (g h : P ≃ P) (S : Finset P) :
    S.image (g.trans h) = (S.image g).image h := by
  rw [Finset.image_image]; rfl

open Classical in
/-- The inverse undoes the image. -/
theorem role_image_symm (g : P ≃ P) (S : Finset P) : (S.image g).image g.symm = S := by
  rw [Finset.image_image]; simp

open Classical in
/-- `B` is a possible choice in `S`: large enough, at most half, and kept by the symmetries of `S`. -/
def role_Valid (S B : Finset P) : Prop :=
  B ⊆ S ∧ 3 ≤ B.card ∧ 2 * B.card ≤ S.card ∧
    ∀ g : P ≃ P, IsSim g → S.image g = S → B.image g = B

open Classical in
/-- The type of the pair `(S, B)`: all its images under similarities. -/
def role_Ty (S B : Finset P) : Set (Finset P × Finset P) :=
  {p | ∃ g : P ≃ P, IsSim g ∧ p = (S.image g, B.image g)}

open Classical in
/-- Choices are carried along by similarities. -/
theorem role_valid_image {S B : Finset P} (h : role_Valid S B) {g : P ≃ P} (hg : IsSim g) :
    role_Valid (S.image g) (B.image g) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨Finset.image_subset_image h1, ?_, ?_, fun k hk hS => ?_⟩
  · rwa [Finset.card_image_of_injective _ g.injective]
  · rwa [Finset.card_image_of_injective _ g.injective, Finset.card_image_of_injective _ g.injective]
  · have := h4 ((g.trans k).trans g.symm) (role_sim_trans (role_sim_trans hg hk) (role_sim_symm hg))
      (by rw [role_image_trans, role_image_trans, hS, role_image_symm])
    rw [role_image_trans, role_image_trans] at this
    have h5 := congrArg (Finset.image g) this
    rwa [← role_image_trans g.symm g, Equiv.symm_trans_self, Equiv.coe_refl, Finset.image_id] at h5

open Classical in
/-- The type does not change under similarities. -/
theorem role_ty_image (S B : Finset P) {g : P ≃ P} (hg : IsSim g) :
    role_Ty (S.image g) (B.image g) = role_Ty S B := by
  ext p
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨g.trans k, role_sim_trans hg hk, by rw [role_image_trans, role_image_trans]⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨g.symm.trans k, role_sim_trans (role_sim_symm hg) hk, ?_⟩
    rw [role_image_trans, role_image_trans, role_image_symm, role_image_symm]

open Classical in
/-- A choice is determined by its type. -/
theorem role_unique {S B B' : Finset P} (h' : role_Valid S B')
    (h : role_Ty S B = role_Ty S B') : B = B' := by
  have h0 : (S, B) ∈ role_Ty S B := ⟨Equiv.refl P, role_sim_refl, by simp⟩
  rw [h] at h0
  obtain ⟨g, hg, h1⟩ := h0
  simp only [Prod.mk.injEq] at h1
  rw [h1.2]
  exact h'.2.2.2 g hg h1.1.symm

open Classical in
/-- The types of the choices in `S` are the types of the choices in an image of `S`. -/
theorem role_types_image (S : Finset P) {g : P ≃ P} (hg : IsSim g) :
    (fun t => ∃ B, role_Valid (S.image g) B ∧ t = role_Ty (S.image g) B) =
      fun t => ∃ B, role_Valid S B ∧ t = role_Ty S B := by
  funext t
  apply propext
  constructor
  · rintro ⟨B, hB, rfl⟩
    have h1 := role_valid_image hB (role_sim_symm hg)
    have h2 := role_ty_image (S.image g) B (role_sim_symm hg)
    rw [role_image_symm] at h1 h2
    exact ⟨_, h1, h2.symm⟩
  · rintro ⟨B, hB, rfl⟩
    exact ⟨_, role_valid_image hB hg, (role_ty_image S B hg).symm⟩

open Classical in
/-- An equivariant selection of a choice, wherever there is one. -/
theorem role_select : ∃ sel : Finset P → Finset P, ∀ S, (∃ B, role_Valid S B) →
    role_Valid S (sel S) ∧ ∀ g : P ≃ P, IsSim g → sel (S.image g) = (sel S).image g := by
  let pick : Finset P → Set (Finset P × Finset P) := fun S =>
    Classical.epsilon fun t => ∃ B, role_Valid S B ∧ t = role_Ty S B
  let sel : Finset P → Finset P := fun S =>
    Classical.epsilon fun B => role_Valid S B ∧ role_Ty S B = pick S
  have key : ∀ S, (∃ B, role_Valid S B) → role_Valid S (sel S) ∧ role_Ty S (sel S) = pick S := by
    rintro S ⟨B, hB⟩
    obtain ⟨B', hB', h⟩ := Classical.epsilon_spec
      (p := fun t => ∃ B, role_Valid S B ∧ t = role_Ty S B) ⟨_, B, hB, rfl⟩
    exact Classical.epsilon_spec (p := fun B => role_Valid S B ∧ role_Ty S B = pick S)
      ⟨B', hB', h.symm⟩
  refine ⟨sel, fun S hS => ⟨(key S hS).1, fun g hg => ?_⟩⟩
  have h1 := key S hS
  have h2 := key (S.image g) (hS.imp' _ fun B hB => role_valid_image hB hg)
  have hp : pick (S.image g) = pick S := by
    simp only [pick]
    rw [role_types_image S hg]
  refine role_unique (role_valid_image h1.1 hg) ?_
  rw [h2.2, role_ty_image S _ hg, h1.2, hp]

/-- **Counting**: a partition of at least seven points into at least two classes, with sizes within a
factor two of each other, has a union of classes with at least three and at most half of the points. -/
theorem role_comb {α : Type} [DecidableEq α] (S : Finset α) (orb : α → Finset α)
    (h1 : ∀ x ∈ S, orb x ⊆ S) (h2 : ∀ x ∈ S, x ∈ orb x)
    (h3 : ∀ x ∈ S, ∀ y ∈ orb x, orb y = orb x)
    (h4 : ∀ x ∈ S, ∀ y ∈ S, (orb x).card ≤ 2 * (orb y).card)
    (h5 : ∃ x ∈ S, ∃ y ∈ S, y ∉ orb x) (h7 : 7 ≤ S.card) :
    ∃ B ⊆ S, 3 ≤ B.card ∧ 2 * B.card ≤ S.card ∧ ∀ b ∈ B, orb b ⊆ B := by
  have hdis : ∀ x ∈ S, ∀ y ∈ S, orb x ≠ orb y → Disjoint (orb x) (orb y) := by
    intro x hx y hy hne
    rw [Finset.disjoint_left]
    intro z hz hz'
    exact hne ((h3 x hx z hz).symm.trans (h3 y hy z hz'))
  have hone : ∀ x ∈ S, ∀ b ∈ orb x, orb b ⊆ orb x := fun x hx b hb => (h3 x hx b hb).subset
  have htwo : ∀ x ∈ S, ∀ y ∈ S, ∀ b ∈ orb x ∪ orb y, orb b ⊆ orb x ∪ orb y := by
    intro x hx y hy b hb
    rcases Finset.mem_union.1 hb with h | h
    · exact (hone x hx b h).trans Finset.subset_union_left
    · exact (hone y hy b h).trans Finset.subset_union_right
  obtain ⟨u, hu, v, hv, huv⟩ := h5
  have hother : ∀ x ∈ S, ∃ y ∈ S, orb x ≠ orb y := by
    intro x hx
    by_contra hcon
    push Not at hcon
    exact huv ((hcon u hu).symm.trans (hcon v hv) ▸ h2 v hv)
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image S (fun x => (orb x).card) ⟨u, hu⟩
  obtain ⟨y, hy, hxy⟩ := hother x hx
  have hcu := Finset.card_union_of_disjoint (hdis x hx y hy hxy)
  have hle := Finset.card_le_card (Finset.union_subset (h1 x hx) (h1 y hy))
  have hpos : 0 < (orb x).card := Finset.card_pos.2 ⟨x, h2 x hx⟩
  have hmy := hmin y hy
  by_cases hm3 : 3 ≤ (orb x).card
  · exact ⟨orb x, h1 x hx, hm3, by omega, hone x hx⟩
  by_cases hm1 : (orb x).card = 1
  · by_cases hex : ∃ z ∈ S, (orb z).card = 2
    · obtain ⟨z, hz, hz2⟩ := hex
      have hne : orb x ≠ orb z := fun h => by rw [h] at hm1; omega
      have hc := Finset.card_union_of_disjoint (hdis x hx z hz hne)
      exact ⟨orb x ∪ orb z, Finset.union_subset (h1 x hx) (h1 z hz), by omega, by omega,
        htwo x hx z hz⟩
    · obtain ⟨B, hBS, hB⟩ := Finset.exists_subset_card_eq (show 3 ≤ S.card by omega)
      refine ⟨B, hBS, by omega, by omega, fun b hb c hc => ?_⟩
      have hbS := hBS hb
      have ha := h4 b hbS x hx
      have hb0 : 0 < (orb b).card := Finset.card_pos.2 ⟨b, h2 b hbS⟩
      have hb2 : (orb b).card ≠ 2 := fun h => hex ⟨b, hbS, h⟩
      have : c = b := Finset.card_le_one.1 (by omega) c hc b (h2 b hbS)
      rwa [this]
  have hm2 : (orb x).card = 2 := by omega
  by_cases hex3 : ∃ z ∈ S, (orb z).card = 3
  · obtain ⟨z, hz, hz3⟩ := hex3
    exact ⟨orb z, h1 z hz, by omega, by omega, hone z hz⟩
  have hsize : ∀ z ∈ S, (orb z).card = 2 ∨ (orb z).card = 4 := by
    intro z hz
    have ha := h4 z hz x hx
    have hb := hmin z hz
    have hc : (orb z).card ≠ 3 := fun h => hex3 ⟨z, hz, h⟩
    omega
  have heven : 2 ∣ S.card := by
    rw [Finset.card_eq_sum_card_image orb S]
    refine Finset.dvd_sum fun b hb => ?_
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hb
    have : (S.filter fun a => orb a = orb z) = orb z := by
      ext a
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2 ▸ h2 a h.1, fun h => ⟨h1 z hz h, h3 z hz a h⟩⟩
    rw [this]
    rcases hsize z hz with h | h <;> omega
  have h8 : 8 ≤ S.card := by omega
  rcases hsize y hy with h | h
  · exact ⟨orb x ∪ orb y, Finset.union_subset (h1 x hx) (h1 y hy), by omega, by omega,
      htwo x hx y hy⟩
  · exact ⟨orb y, h1 y hy, by omega, by omega, hone y hy⟩

open Classical in
/-- A similarity that keeps a finite set of at least two points keeps all distances. -/
theorem role_isometry {S : Finset P} (hS : 1 < S.card) {g : P ≃ P} (hg : IsSim g)
    (h : S.image g = S) (x y : P) : dist (g x) (g y) = dist x y := by
  obtain ⟨k, hk, hg⟩ := hg
  have hsum : ∀ f : P → ℝ, ∑ a ∈ S, f a = ∑ a ∈ S, f (g a) := by
    intro f
    conv_lhs => rw [← h]
    exact Finset.sum_image fun a _ b _ hab => g.injective hab
  have h1 : ∑ a ∈ S, ∑ b ∈ S, dist a b = k * ∑ a ∈ S, ∑ b ∈ S, dist a b := by
    refine (hsum fun a => ∑ b ∈ S, dist a b).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => (hsum fun b => dist (g a) b).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => hg a b
  have h2 : 0 < ∑ a ∈ S, ∑ b ∈ S, dist a b := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hS
    refine Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => dist_nonneg) ⟨a, ha, ?_⟩
    exact Finset.sum_pos' (fun b _ => dist_nonneg) ⟨b, hb, dist_pos.2 hab⟩
  have h3 : k = 1 := by
    have : (k - 1) * ∑ a ∈ S, ∑ b ∈ S, dist a b = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h h2.ne'
  rw [hg, h3, one_mul]

/-- At most two points of a circle have a given distance from a point other than its centre. -/
theorem role_two_points {T : Finset P} {o c : P} {r d : ℝ} (hoc : o ≠ c)
    (h : ∀ x ∈ T, dist x o = r ∧ dist x c = d) : T.card ≤ 2 := by
  by_contra hcon
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 (not_le.1 hcon)
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (V := P) (by simp) hoc hxy
    (h x hx).1 (h y hy).1 (h z hz).1 (h x hx).2 (h y hy).2 (h z hz).2 with h | h
  · exact hxz h.symm
  · exact hyz h.symm

open Classical in
/-- The orbit of `x` under the similarities that keep `S`. -/
noncomputable def role_orb (S : Finset P) (x : P) : Finset P :=
  S.filter fun y => ∃ g : P ≃ P, IsSim g ∧ S.image g = S ∧ g x = y

open Classical in
/-- A similarity that keeps `S` maps points of `S` into `S`. -/
theorem role_maps {S : Finset P} {g : P ≃ P} (h : S.image g = S) {x : P} (hx : x ∈ S) : g x ∈ S := by
  have := Finset.mem_image_of_mem g hx
  rwa [h] at this

open Classical in
/-- Orbit sizes are within a factor two of each other. -/
theorem role_orb_card {S : Finset P} {o : P} {r : ℝ} (hr : 0 < r) (hS : ∀ x ∈ S, dist x o = r)
    (h7 : 7 ≤ S.card) (x y : P) (hy : y ∈ S) :
    (role_orb S x).card ≤ 2 * (role_orb S y).card := by
  have hch : ∀ z, ∃ g : P ≃ P, z ∈ role_orb S x → IsSim g ∧ S.image g = S ∧ g x = z := by
    intro z
    by_cases hz : z ∈ role_orb S x
    · obtain ⟨g, hg⟩ := (Finset.mem_filter.1 hz).2
      exact ⟨g, fun _ => hg⟩
    · exact ⟨Equiv.refl P, fun h => absurd h hz⟩
  choose G hG using hch
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun z => G z y) (fun z hz => ?_) 2 ?_
  · obtain ⟨a, b, -⟩ := hG z hz
    exact Finset.mem_filter.2 ⟨role_maps b hy, G z, a, b, rfl⟩
  · intro w hw
    have hwS := hS w (Finset.mem_filter.1 hw).1
    have how : o ≠ w := by
      rintro rfl
      rw [dist_self] at hwS
      exact hr.ne hwS
    refine role_two_points (r := r) (d := dist x y) how fun z hz => ?_
    obtain ⟨hz, hzw⟩ := Finset.mem_filter.1 hz
    obtain ⟨a, b, c⟩ := hG z hz
    refine ⟨hS z (Finset.mem_filter.1 hz).1, ?_⟩
    have := role_isometry (by omega) a b x y
    rwa [c, hzw] at this

open Classical in
/-- A set of at least seven points on a circle that are not all equivalent has a choice. -/
theorem role_exists_valid {S : Finset P} {o : P} {r : ℝ} (hr : 0 < r) (hS : ∀ x ∈ S, dist x o = r)
    (h7 : 7 ≤ S.card) (hne : ¬ AllEquivalent S) : ∃ B, role_Valid S B := by
  have hback : ∀ {g : P ≃ P}, S.image g = S → S.image g.symm = S := by
    intro g h
    have := role_image_symm g S
    rwa [h] at this
  obtain ⟨B, hBS, h3, h2, hB⟩ := role_comb S (role_orb S) (fun x _ => Finset.filter_subset _ _)
    (fun x hx => Finset.mem_filter.2 ⟨hx, Equiv.refl P, role_sim_refl, by simp, rfl⟩)
    (by
      intro x hx y hy
      obtain ⟨-, g, hg, hgS, rfl⟩ := Finset.mem_filter.1 hy
      ext z
      simp only [role_orb, Finset.mem_filter]
      refine and_congr_right fun _ => ⟨?_, ?_⟩
      · rintro ⟨k, hk, hkS, rfl⟩
        exact ⟨g.trans k, role_sim_trans hg hk, by rw [role_image_trans, hgS, hkS], rfl⟩
      · rintro ⟨k, hk, hkS, rfl⟩
        exact ⟨g.symm.trans k, role_sim_trans (role_sim_symm hg) hk,
          by rw [role_image_trans, hback hgS, hkS], by simp⟩)
    (fun x _ y hy => role_orb_card hr hS h7 x y hy)
    (by
      by_contra hcon
      push Not at hcon
      refine hne fun x hx y hy => ?_
      obtain ⟨-, g, hg, hgS, hxy⟩ := Finset.mem_filter.1 (hcon x hx y hy)
      exact ⟨g, fun a ha => role_maps hgS ha, hxy,
        fun a _ b _ => role_isometry (by omega) hg hgS a b⟩)
    h7
  refine ⟨B, hBS, h3, h2, fun g hg hgS => ?_⟩
  refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_of_injective _ g.injective).ge
  intro z hz
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hz
  exact hB b hb (Finset.mem_filter.2 ⟨role_maps hgS (hBS hb), g, hg, hgS, rfl⟩)

open Classical in
/-- **Roles**: a selection, equivariant under similarities, of at least three and at most half of the
points of every set of at least seven points on a circle that are not all equivalent. -/
theorem exists_roles : ∃ sel : Finset P → Finset P, ∀ (S : Finset P) (o : P) (r : ℝ), 0 < r →
  (∀ x ∈ S, dist x o = r) → 7 ≤ S.card → ¬ AllEquivalent S →
  sel S ⊆ S ∧ 3 ≤ (sel S).card ∧ 2 * (sel S).card ≤ S.card ∧
  ∀ g : P ≃ P, IsSim g → sel (S.image g) = (sel S).image g := by
  obtain ⟨sel, h⟩ := role_select
  refine ⟨sel, fun S o r hr hS h7 hne => ?_⟩
  obtain ⟨⟨h1, h2, h3, -⟩, h4⟩ := h S (role_exists_valid hr hS h7 hne)
  exact ⟨h1, h2, h3, h4⟩

/-- Equal directions have angles that differ by a multiple of `2π`. -/
theorem plan_dir_eq {s t : ℝ} (h : dir s = dir t) : ∃ k : ℤ, s - t = 2 * Real.pi * k := by
  have h0 := congrArg (fun v : P => v 0) h
  have h1 := congrArg (fun v : P => v 1) h
  simp only [dir, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h0 h1)

/-- `dir` has period `2π`. -/
theorem plan_dir_add (t : ℝ) (k : ℤ) : dir (t + 2 * Real.pi * k) = dir t := by
  have h : t + 2 * Real.pi * k = t + k * (2 * Real.pi) := by ring
  rw [h, dir, dir, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The chord between two points of a circle. -/
theorem plan_chord (o : P) {r : ℝ} (hr : 0 < r) (s t : ℝ) :
    dist (o + r • dir s) (o + r • dir t) = 2 * r * |Real.sin ((s - t) / 2)| := by
  have h : (r * Real.cos s - r * Real.cos t) ^ 2 + (r * Real.sin s - r * Real.sin t) ^ 2
      = (2 * r * |Real.sin ((s - t) / 2)|) ^ 2 := by
    have h1 : Real.cos (s - t) = 1 - 2 * Real.sin ((s - t) / 2) ^ 2 := by
      have h2 := Real.cos_two_mul ((s - t) / 2)
      have h3 := Real.sin_sq_add_cos_sq ((s - t) / 2)
      rw [show 2 * ((s - t) / 2) = s - t by ring] at h2
      linarith
    rw [Real.cos_sub] at h1
    rw [mul_pow, sq_abs]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq s + r ^ 2 * Real.sin_sq_add_cos_sq t
      - 2 * r ^ 2 * h1
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  simp only [dir, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, add_sub_add_left_eq_sub]
  rw [h, Real.sqrt_sq (by positivity)]

/-- The point at the angle `t` is at the distance `r` from the centre. -/
theorem dist_dir (o : P) {r : ℝ} (hr : 0 < r) (t : ℝ) : dist (o + r • dir t) o = r := by
  have h : (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t
  rw [dist_eq_norm, add_sub_cancel_left, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  simp only [dir, PiLp.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul]
  rw [h, Real.sqrt_sq hr.le]

/-- Two numbers with square sum `1` are a cosine and a sine. -/
theorem plan_cos_sin {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ t, a = Real.cos t ∧ b = Real.sin t := by
  have hn : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, h, Real.sqrt_one]
  have h0 : (⟨a, b⟩ : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  refine ⟨Complex.arg ⟨a, b⟩, ?_, ?_⟩
  · rw [Complex.cos_arg h0, hn, div_one]
  · rw [Complex.sin_arg, hn, div_one]

/-- Each point of the circle has an angle. -/
theorem exists_dir {o x : P} {r : ℝ} (h : dist x o = r) : ∃ t, x = o + r • dir t := by
  have hr : 0 ≤ r := h ▸ dist_nonneg
  rcases hr.eq_or_lt with h0 | hr
  · refine ⟨0, ?_⟩
    rw [← h0] at h ⊢
    rw [dist_eq_zero.1 h, zero_smul, add_zero]
  have h2 : (x 0 - o 0) ^ 2 + (x 1 - o 1) ^ 2 = r ^ 2 := by
    rw [← h, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
      Real.sq_sqrt (by positivity)]
  obtain ⟨t, ha, hb⟩ := plan_cos_sin (a := (x 0 - o 0) / r) (b := (x 1 - o 1) / r) (by
    rw [div_pow, div_pow, ← add_div, h2, div_self (by positivity)])
  refine ⟨t, ?_⟩
  ext i
  fin_cases i
  · simp [dir, ← ha]
    field_simp
    ring
  · simp [dir, ← hb]
    field_simp
    ring

/-- Each point of the circle has an angle within `π` of `0`, `-π` excluded. -/
theorem plan_exists_dir {o x : P} {r : ℝ} (h : dist x o = r) :
    ∃ t, x = o + r • dir t ∧ -Real.pi < t ∧ t ≤ Real.pi := by
  obtain ⟨t, ht⟩ := exists_dir h
  have h1 := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) t
  have h2 := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) t
  refine ⟨toIocMod Real.two_pi_pos (-Real.pi) t, ?_, h1.1, by linarith [h1.2]⟩
  have h3 : toIocMod Real.two_pi_pos (-Real.pi) t +
      2 * Real.pi * (toIocDiv Real.two_pi_pos (-Real.pi) t : ℤ) = t := by
    rw [zsmul_eq_mul] at h2
    linarith
  rw [← plan_dir_add _ (toIocDiv Real.two_pi_pos (-Real.pi) t), h3]
  exact ht

/-- A plan exists for all points of a circle. -/
theorem Plan.exists {o : P} {r : ℝ} (hr : 0 < r) (A S : Finset P) (h : ∀ x ∈ S, dist x o = r) :
    ∃ T, Plan o r A S T := by
  classical
  have _ := hr
  have h1 : ∀ x : P, ∃ t : ℝ, x ∈ S → x = o + r • dir t ∧ -Real.pi < t ∧ t ≤ Real.pi := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨t, ht⟩ := plan_exists_dir (h x hx)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose θ hθ using h1
  refine ⟨_, θ, fun x hx => (hθ x hx).1, fun x hx y hy => ?_, fun x _ => rfl⟩
  have hx := (hθ x hx).2
  have hy := (hθ y hy).2
  rw [abs_lt]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- The rank as a sum of integer parts. -/
theorem plan_rk {θ : P → ℝ} {S : Finset P} (h : ∀ x ∈ S, ∀ y ∈ S, |θ x - θ y| < 2 * Real.pi)
    {x : P} (hx : x ∈ S) :
    (rk θ S x : ℤ) = ∑ y ∈ S, (1 + ⌊(θ x - θ y) / (2 * Real.pi)⌋) := by
  have hp := Real.two_pi_pos
  rw [rk, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have h1 := abs_lt.1 (h x hx y hy)
  split_ifs with hle
  · have : ⌊(θ x - θ y) / (2 * Real.pi)⌋ = 0 := by
      rw [Int.floor_eq_iff, le_div_iff₀ hp, div_lt_iff₀ hp]
      push_cast
      constructor <;> linarith [h1.1, h1.2]
    rw [this]; rfl
  · have : ⌊(θ x - θ y) / (2 * Real.pi)⌋ = -1 := by
      rw [Int.floor_eq_iff, le_div_iff₀ hp, div_lt_iff₀ hp]
      push_cast
      constructor <;> linarith [h1.1, h1.2, not_le.1 hle]
    rw [this]; rfl

/-- A displacement whose chord is at most a third of the chord of `a` is less than `a / 2`. -/
theorem plan_gap_aux {a d : ℝ} (ha : 0 < a) (ha' : a < 2 * Real.pi) (hd : |d| ≤ Real.pi)
    (h : 3 * |Real.sin (d / 2)| ≤ |Real.sin (a / 2)|) : |d| < a / 2 := by
  by_contra hcon
  have hcon := not_lt.1 hcon
  have h0 : 0 < Real.sin (a / 4) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h1 : Real.sin (a / 4) ≤ Real.sin (|d| / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have h2 : Real.sin (|d| / 2) ≤ |Real.sin (d / 2)| := by
    rcases abs_cases d with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e]; exact le_abs_self _
    · rw [e, neg_div, Real.sin_neg]; exact neg_le_abs _
  have h3 : |Real.sin (a / 2)| ≤ 2 * Real.sin (a / 4) := by
    rw [show a / 2 = 2 * (a / 4) by ring, Real.sin_two_mul, abs_mul, abs_of_pos (by linarith)]
    exact mul_le_of_le_one_right (by linarith) (Real.abs_cos_le_one _)
  linarith

/-- Small displacements stay below half the angular gap on both sides. -/
theorem plan_gap {a d : ℝ} (ha : 0 < a) (ha' : a < 2 * Real.pi) (hd : |d| ≤ Real.pi)
    (h : 3 * |Real.sin (d / 2)| ≤ |Real.sin (a / 2)|) :
    |d| < a / 2 ∧ |d| < (2 * Real.pi - a) / 2 := by
  refine ⟨plan_gap_aux ha ha' hd h, plan_gap_aux (by linarith) (by linarith) hd ?_⟩
  rw [show (2 * Real.pi - a) / 2 = Real.pi - a / 2 by ring, Real.sin_pi_sub]
  exact h

/-- Small displacements of two angles do not change the integer part of their difference. -/
theorem plan_floor {a b d e : ℝ} (hne : a ≠ b) (hab : |a - b| < 2 * Real.pi)
    (hd : |d| ≤ Real.pi) (he : |e| ≤ Real.pi)
    (h1 : 3 * |Real.sin (d / 2)| ≤ |Real.sin ((a - b) / 2)|)
    (h2 : 3 * |Real.sin (e / 2)| ≤ |Real.sin ((a - b) / 2)|) :
    ⌊(a - b + (d - e)) / (2 * Real.pi)⌋ = ⌊(a - b) / (2 * Real.pi)⌋ := by
  have hp := Real.two_pi_pos
  have hab := abs_lt.1 hab
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hs : |Real.sin ((a - b) / 2)| = |Real.sin ((b - a) / 2)| := by
      rw [show (a - b) / 2 = -((b - a) / 2) by ring, Real.sin_neg, abs_neg]
    rw [hs] at h1 h2
    have g1 := plan_gap (by linarith) (by linarith) hd h1
    have g2 := plan_gap (by linarith) (by linarith) he h2
    simp only [abs_lt] at g1 g2
    obtain ⟨⟨_, _⟩, _, _⟩ := g1
    obtain ⟨⟨_, _⟩, _, _⟩ := g2
    trans (-1 : ℤ)
    · rw [Int.floor_eq_iff, le_div_iff₀ hp, div_lt_iff₀ hp]
      push_cast
      constructor <;> linarith
    · symm
      rw [Int.floor_eq_iff, le_div_iff₀ hp, div_lt_iff₀ hp]
      push_cast
      constructor <;> linarith
  · have g1 := plan_gap (by linarith) (by linarith) hd h1
    have g2 := plan_gap (by linarith) (by linarith) he h2
    simp only [abs_lt] at g1 g2
    obtain ⟨⟨_, _⟩, _, _⟩ := g1
    obtain ⟨⟨_, _⟩, _, _⟩ := g2
    trans (0 : ℤ)
    · rw [Int.floor_eq_iff, le_div_iff₀ hp, div_lt_iff₀ hp]
      push_cast
      constructor <;> linarith
    · symm
      rw [Int.floor_eq_iff, le_div_iff₀ hp, div_lt_iff₀ hp]
      push_cast
      constructor <;> linarith

open Classical in
/-- **Stability**: small moves of the points outside `A` do not change the slots. -/
theorem Plan.stable {n : ℕ} {c q : Fin n → P} (hc : Function.Injective c) {o : P} {r : ℝ}
    (hr : 0 < r) (A : Finset (Fin n)) (hne : A.Nonempty)
    (h1 : ∀ i, dist (c i) o = r) (h2 : ∀ i, dist (q i) o = r) (h3 : ∀ i ∈ A, q i = c i)
    (h4 : ∀ i j, i ≠ j → 3 * dist (q i) (c i) ≤ dist (c j) (c i)) {T T' : P → P}
    (h : Plan o r (A.image c) (Finset.univ.image c) T)
    (h' : Plan o r (A.image q) (Finset.univ.image q) T') : ∀ i, T' (q i) = T (c i) := by
  have _ := h1
  have _ := h2
  have hp := Real.two_pi_pos
  have hq : Function.Injective q := by
    intro i j hij
    by_contra hij'
    have a1 := h4 i j hij'
    have a2 := h4 j i (Ne.symm hij')
    have a3 := dist_triangle (c j) (q j) (c i)
    rw [← hij, dist_comm (c j) (q i)] at a3
    rw [← hij, dist_comm (c i)] at a2
    have a4 : 0 < dist (c j) (c i) := dist_pos.2 fun e => hij' (hc e).symm
    linarith
  obtain ⟨θ, e1, s1, t1⟩ := h
  obtain ⟨η, e2, s2, t2⟩ := h'
  have mc : ∀ i, c i ∈ Finset.univ.image c := fun i => Finset.mem_image_of_mem c (Finset.mem_univ i)
  have mq : ∀ i, q i ∈ Finset.univ.image q := fun i => Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hk : ∀ i, ∃ (k : ℤ) (d : ℝ), η (q i) = θ (c i) + d + 2 * Real.pi * k ∧ |d| ≤ Real.pi := by
    intro i
    refine ⟨round ((η (q i) - θ (c i)) / (2 * Real.pi)), η (q i) - θ (c i) -
      2 * Real.pi * round ((η (q i) - θ (c i)) / (2 * Real.pi)), by ring, ?_⟩
    have h5 := abs_sub_round ((η (q i) - θ (c i)) / (2 * Real.pi))
    have h6 : η (q i) - θ (c i) - 2 * Real.pi * round ((η (q i) - θ (c i)) / (2 * Real.pi)) =
        2 * Real.pi * ((η (q i) - θ (c i)) / (2 * Real.pi) -
          round ((η (q i) - θ (c i)) / (2 * Real.pi))) := by
      field_simp
    rw [h6, abs_mul, abs_of_pos hp]
    nlinarith
  choose k d hkd hd using hk
  have hqd : ∀ i, dist (q i) (c i) = 2 * r * |Real.sin (d i / 2)| := by
    intro i
    have a1 := e2 _ (mq i)
    rw [hkd i, plan_dir_add] at a1
    have a2 := plan_chord o hr (θ (c i) + d i) (θ (c i))
    rw [← a1, ← e1 _ (mc i), add_sub_cancel_left] at a2
    exact a2
  have hcc : ∀ i j, dist (c i) (c j) = 2 * r * |Real.sin ((θ (c i) - θ (c j)) / 2)| := by
    intro i j
    have a2 := plan_chord o hr (θ (c i)) (θ (c j))
    rwa [← e1 _ (mc i), ← e1 _ (mc j)] at a2
  have hA : ∀ i ∈ A, d i = 0 := by
    intro i hi
    have a1 := hqd i
    rw [h3 i hi, dist_self] at a1
    have a2 : Real.sin (d i / 2) = 0 := by
      rcases mul_eq_zero.1 a1.symm with h | h
      · linarith
      · exact abs_eq_zero.1 h
    have a3 := abs_le.1 (hd i)
    have a4 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 a2
    linarith
  have hfl : ∀ i j, ⌊(η (q i) - η (q j)) / (2 * Real.pi)⌋ =
      ⌊(θ (c i) - θ (c j)) / (2 * Real.pi)⌋ + (k i - k j) := by
    intro i j
    have a1 : (η (q i) - η (q j)) / (2 * Real.pi) =
        (θ (c i) - θ (c j) + (d i - d j)) / (2 * Real.pi) + ((k i - k j : ℤ) : ℝ) := by
      rw [hkd i, hkd j]
      push_cast
      field_simp
      ring
    rw [a1, Int.floor_add_intCast]
    congr 1
    by_cases hij : i = j
    · subst hij; simp
    refine plan_floor ?_ (s1 _ (mc i) _ (mc j)) (hd i) (hd j) ?_ ?_
    · intro he
      apply hij
      apply hc
      rw [e1 _ (mc i), e1 _ (mc j), he]
    · have a2 := h4 i j hij
      rw [hqd, dist_comm, hcc] at a2
      refine le_of_mul_le_mul_left ?_ (show 0 < 2 * r by linarith)
      linarith
    · have a2 := h4 j i (Ne.symm hij)
      rw [hqd, hcc] at a2
      refine le_of_mul_le_mul_left ?_ (show 0 < 2 * r by linarith)
      linarith
  have hrk : ∀ i, (rk η (Finset.univ.image q) (q i) : ℤ) =
      rk θ (Finset.univ.image c) (c i) + n * k i - ∑ j, k j := by
    intro i
    rw [plan_rk s1 (mc i), plan_rk s2 (mq i), Finset.sum_image fun x _ y _ e => hq e,
      Finset.sum_image fun x _ y _ e => hc e]
    simp only [hfl, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hrk' : ∀ i, (rk η (Finset.univ.image q) (q i) : ℝ) =
      rk θ (Finset.univ.image c) (c i) + n * k i - ((∑ j, k j : ℤ) : ℝ) := by
    intro i
    exact_mod_cast hrk i
  generalize ((∑ j, k j : ℤ) : ℝ) = K at hrk'
  intro i
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 i.pos.ne'
  have hAc : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hne.card_pos.ne'
  rw [t1 _ (mc i), t2 _ (mq i), Finset.sum_image fun x _ y _ e => hq e,
    Finset.sum_image fun x _ y _ e => hc e, Finset.card_image_of_injective _ hc,
    Finset.card_image_of_injective _ hq, Finset.card_image_of_injective _ hc,
    Finset.card_image_of_injective _ hq, Finset.card_univ, Fintype.card_fin]
  have hs : ∑ a ∈ A, (η (q a) - 2 * Real.pi * rk η (Finset.univ.image q) (q a) / n) =
      ∑ a ∈ A, (θ (c a) - 2 * Real.pi * rk θ (Finset.univ.image c) (c a) / n) +
        A.card * (2 * Real.pi * K / n) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hkd a, hA a ha, hrk' a]
    field_simp
    ring
  rw [hs, hrk' i, add_div, mul_div_cancel_left₀ _ hAc]
  generalize (∑ a ∈ A, (θ (c a) - 2 * Real.pi * rk θ (Finset.univ.image c) (c a) / n)) /
    (A.card : ℝ) = M
  rw [← plan_dir_add (_ + M) (k i)]
  congr 3
  field_simp
  ring

/-- **Uniqueness**: the plan does not depend on the choice of the angles. -/
theorem Plan.unique {o : P} {r : ℝ} {A S : Finset P} {T T' : P → P} (hr : 0 < r) (hA : A ⊆ S)
    (hne : A.Nonempty) (h : Plan o r A S T) (h' : Plan o r A S T') : ∀ x ∈ S, T x = T' x := by
  classical
  obtain ⟨n, c, hc, hS⟩ : ∃ (n : ℕ) (c : Fin n → P), Function.Injective c ∧
      Finset.univ.image c = S := by
    refine ⟨S.card, fun i => (S.equivFin.symm i : P),
      Subtype.val_injective.comp S.equivFin.symm.injective, ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (S.equivFin.symm i).2
    · intro hx
      exact ⟨S.equivFin ⟨x, hx⟩, by simp⟩
  subst hS
  obtain ⟨B, rfl⟩ : ∃ B : Finset (Fin n), B.image c = A := by
    obtain ⟨B, -, hB⟩ := Finset.subset_image_iff.1 hA
    exact ⟨B, hB⟩
  have hd : ∀ i, dist (c i) o = r := by
    intro i
    obtain ⟨θ, e, -⟩ := h
    rw [e (c i) (Finset.mem_image_of_mem c (Finset.mem_univ i))]
    exact dist_dir o hr _
  intro x hx
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  refine Plan.stable hc hr B (Finset.image_nonempty.1 hne) hd hd (fun _ _ => rfl) ?_ h' h i
  intro i j _
  rw [dist_self, mul_zero]
  exact dist_nonneg

/-- The rank of a point of `S` is positive. -/
theorem plan_rk_pos (θ : P → ℝ) {S : Finset P} {x : P} (hx : x ∈ S) : 0 < rk θ S x :=
  Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hx, le_rfl⟩⟩

/-- The rank is at most the number of points. -/
theorem plan_rk_le (θ : P → ℝ) (S : Finset P) (x : P) : rk θ S x ≤ S.card :=
  Finset.card_filter_le _ _

/-- Points with equal ranks have equal angles. -/
theorem plan_rk_inj {θ : P → ℝ} {S : Finset P} {x y : P} (hx : x ∈ S) (hy : y ∈ S)
    (h : rk θ S x = rk θ S y) : θ x = θ y := by
  have key : ∀ {u v : P}, v ∈ S → rk θ S u = rk θ S v → θ v ≤ θ u := by
    intro u v hv huv
    by_contra hlt
    have hlt := not_le.1 hlt
    refine (Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨v, ?_, ?_⟩)).ne huv
    · intro z hz
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans hlt.le⟩
    · exact Finset.mem_filter.2 ⟨hv, le_rfl⟩
    · intro hz
      exact absurd (Finset.mem_filter.1 hz).2 (not_le.2 hlt)
  exact le_antisymm (key hx h.symm) (key hy h)

/-- Different points of `S` have different slots. -/
theorem Plan.injOn {o : P} {r : ℝ} {A S : Finset P} {T : P → P} (hr : 0 < r)
    (h : Plan o r A S T) : Set.InjOn T S := by
  obtain ⟨θ, e, -, t⟩ := h
  intro x hx y hy hxy
  have hx : x ∈ S := hx
  have hy : y ∈ S := hy
  rw [t x hx, t y hy] at hxy
  obtain ⟨m, hm⟩ := plan_dir_eq (smul_right_injective P (show (27 * r) ≠ 0 by positivity)
    (add_left_cancel hxy))
  have hS : 0 < S.card := Finset.card_pos.2 ⟨x, hx⟩
  have hSR : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hS.ne'
  have hpi := Real.pi_ne_zero
  have h1 : (rk θ S x : ℝ) - rk θ S y = S.card * m := by
    rw [add_sub_add_right_eq_sub] at hm
    field_simp at hm
    linarith
  have h2 : (rk θ S x : ℤ) - rk θ S y = S.card * m := by exact_mod_cast h1
  have a1 := plan_rk_pos θ hx
  have a2 := plan_rk_pos θ hy
  have a3 := plan_rk_le θ S x
  have a4 := plan_rk_le θ S y
  have hm0 : m = 0 := by
    have b1 : m < 1 := by
      by_contra hcon
      have : (S.card : ℤ) * 1 ≤ S.card * m :=
        mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
      omega
    have b2 : -1 < m := by
      by_contra hcon
      have : (S.card : ℤ) * m ≤ S.card * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
      omega
    omega
  rw [hm0, mul_zero] at h2
  rw [e x hx, e y hy, plan_rk_inj (θ := θ) hx hy (by omega)]

open Classical in
/-- The slots of all the points are a regular polygon. -/
theorem Plan.regular {n : ℕ} {c : Fin n → P} (hn : 0 < n) (hc : Function.Injective c) {o : P}
    {r : ℝ} {A : Finset P} {T : P → P} (hr : 0 < r) (h : Plan o r A (Finset.univ.image c) T) :
    IsRegularPolygon (fun i => T (c i)) := by
  obtain ⟨θ, e, -, t⟩ := h
  have mc : ∀ i, c i ∈ Finset.univ.image c := fun i => Finset.mem_image_of_mem c (Finset.mem_univ i)
  have hcard : (Finset.univ.image c).card = n := by
    rw [Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin]
  have hpos := fun i => plan_rk_pos θ (mc i)
  have hle := fun i => (plan_rk_le θ (Finset.univ.image c) (c i)).trans_eq hcard
  let g : Fin n → Fin n := fun i => ⟨rk θ (Finset.univ.image c) (c i) - 1, by
    have := hpos i; have := hle i; omega⟩
  have hg : Function.Injective g := by
    intro i j hij
    have h1 : rk θ (Finset.univ.image c) (c i) - 1 = rk θ (Finset.univ.image c) (c j) - 1 :=
      congrArg Fin.val hij
    have h2 := hpos i
    have h3 := hpos j
    apply hc
    rw [e _ (mc i), e _ (mc j), plan_rk_inj (θ := θ) (mc i) (mc j) (by omega)]
  let σ := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg)
  refine ⟨o, 27 * r, (∑ a ∈ A, (θ a - 2 * Real.pi * rk θ (Finset.univ.image c) a /
    (Finset.univ.image c).card)) / A.card + 2 * Real.pi / n, σ.symm, by positivity, fun i => ?_⟩
  obtain ⟨j, rfl⟩ := σ.surjective i
  have hj : ((σ j : Fin n) : ℝ) = rk θ (Finset.univ.image c) (c j) - 1 := by
    have : ((σ j : Fin n) : ℕ) + 1 = rk θ (Finset.univ.image c) (c j) :=
      Nat.sub_add_cancel (hpos j)
    rw [← this]
    push_cast
    ring
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp only [Equiv.symm_apply_apply]
  rw [t _ (mc j), Specs.ngonVertex, hj, hcard]
  generalize (∑ a ∈ A, (θ a - 2 * Real.pi * rk θ (Finset.univ.image c) a / n)) / A.card = M
  have ha : M + 2 * Real.pi / n + 2 * Real.pi * (rk θ (Finset.univ.image c) (c j) - 1) / n =
      2 * Real.pi * rk θ (Finset.univ.image c) (c j) / n + M := by
    field_simp
    ring
  rw [ha]
  congr 1
  ext i
  fin_cases i <;> simp [dir]

/-- A frame sends directions to directions: it adds `φ`, or it reflects and adds `φ`. -/
theorem plan_loc_dir (f : Frame) : ∃ φ : ℝ, (∀ t, loc f (dir t) = f.scale • dir (t + φ)) ∨
    ∀ t, loc f (dir t) = f.scale • dir (φ - t) := by
  have h := f.orthogonal
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h11 := congrFun (congrFun h 1) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply_eq]
    at h00 h01 h11
  rw [Matrix.one_apply_ne (by decide)] at h01
  obtain ⟨φ, ha, hb⟩ := plan_cos_sin (a := f.R 0 0) (b := f.R 1 0) (by linarith)
  have hdet : (f.R 0 0 * f.R 1 1 - f.R 1 0 * f.R 0 1 - 1) *
      (f.R 0 0 * f.R 1 1 - f.R 1 0 * f.R 0 1 + 1) = 0 := by
    linear_combination (f.R 0 1 * f.R 0 1 + f.R 1 1 * f.R 1 1) * h00 + h11 -
      (f.R 0 0 * f.R 0 1 + f.R 1 0 * f.R 1 1) * h01
  refine ⟨φ, ?_⟩
  rcases mul_eq_zero.1 hdet with hD | hD
  · left
    have c0 : f.R 0 1 = -Real.sin φ := by
      rw [← hb]; linear_combination (-f.R 0 1) * h00 + f.R 0 0 * h01 - f.R 1 0 * hD
    have c1 : f.R 1 1 = Real.cos φ := by
      rw [← ha]; linear_combination (-f.R 1 1) * h00 + f.R 1 0 * h01 + f.R 0 0 * hD
    intro t
    ext i
    fin_cases i
    · simp [loc, dir, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ha, c0, Real.cos_add]
      left; ring
    · simp [loc, dir, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hb, c1, Real.sin_add]
      left; ring
  · right
    have c0 : f.R 0 1 = Real.sin φ := by
      rw [← hb]; linear_combination (-f.R 0 1) * h00 + f.R 0 0 * h01 - f.R 1 0 * hD
    have c1 : f.R 1 1 = -Real.cos φ := by
      rw [← ha]; linear_combination (-f.R 1 1) * h00 + f.R 1 0 * h01 + f.R 0 0 * hD
    intro t
    ext i
    fin_cases i
    · simp [loc, dir, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ha, c0, Real.cos_sub]
    · simp [loc, dir, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hb, c1, Real.sin_sub]
      left; ring

/-- `loc` of a point of a circle, relative to `p`. -/
theorem plan_loc_add (f : Frame) (o p v : P) (s : ℝ) :
    loc f (o + s • v - p) = loc f (o - p) + s • loc f v := by
  have h : o + s • v - p = (o - p) + s • v := by abel
  have h1 := (locL f).map_add (o - p) (s • v)
  rw [(locL f).map_smul] at h1
  rw [h]
  exact h1

open Classical in
/-- The rank in an image, by the angles of the image. -/
theorem plan_rk_image {g : P → P} (hg : Function.Injective g) (η : P → ℝ) (S : Finset P) (x : P) :
    rk η (S.image g) (g x) = rk (fun y => η (g y)) S x := by
  rw [rk, Finset.filter_image, Finset.card_image_of_injective _ hg]
  rfl

/-- The rank for the opposite angles. -/
theorem plan_rk_neg {θ : P → ℝ} {S : Finset P} (hθ : ∀ x ∈ S, ∀ y ∈ S, θ x = θ y → x = y) (φ : ℝ)
    {x : P} (hx : x ∈ S) : rk (fun y => φ - θ y) S x + rk θ S x = S.card + 1 := by
  classical
  have h1 : (S.filter fun y => φ - θ y ≤ φ - θ x) ∪ (S.filter fun y => θ y ≤ θ x) = S := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hy
      rcases le_total (θ y) (θ x) with h | h
      · exact Or.inr ⟨hy, h⟩
      · exact Or.inl ⟨hy, by linarith⟩
  have h2 : (S.filter fun y => φ - θ y ≤ φ - θ x) ∩ (S.filter fun y => θ y ≤ θ x) = {x} := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hy, h3⟩, -, h4⟩
      exact hθ y hy x hx (by linarith)
    · rintro rfl
      exact ⟨⟨hx, le_rfl⟩, hx, le_rfl⟩
  have h3 := Finset.card_union_add_card_inter (S.filter fun y => φ - θ y ≤ φ - θ x)
    (S.filter fun y => θ y ≤ θ x)
  rw [h1, h2, Finset.card_singleton] at h3
  exact h3.symm

open Classical in
/-- **Equivariance**: the plan in the coordinates of a frame. -/
theorem Plan.map {o : P} {r : ℝ} {A S : Finset P} {T : P → P} (hr : 0 < r) (hA : A ⊆ S)
    (hne : A.Nonempty) (h : Plan o r A S T) (f : Frame) (p : P) :
    Plan (loc f (o - p)) (f.scale * r) (A.image fun x => loc f (x - p))
      (S.image fun x => loc f (x - p)) (fun y => loc f (T (p + glo f y) - p)) := by
  have _ := hr
  obtain ⟨θ, e, s, t⟩ := h
  have hb : ∀ x, p + glo f (loc f (x - p)) = x := fun x => by rw [glo_loc, add_sub_cancel]
  have hg : Function.Injective fun x => loc f (x - p) := fun x y hxy => by
    rw [← hb x, ← hb y]; exact congrArg (fun z => p + glo f z) hxy
  have hθ : ∀ x ∈ S, ∀ y ∈ S, θ x = θ y → x = y := fun x hx y hy hxy => by
    rw [e x hx, e y hy, hxy]
  have hAc : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hne.card_pos.ne'
  have hSc : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hne.mono hA).card_pos.ne'
  obtain ⟨φ, hφ | hφ⟩ := plan_loc_dir f
  · refine ⟨fun y => θ (p + glo f y) + φ, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      simp only [hb]
      conv_lhs => rw [e x hx]
      rw [plan_loc_add, hφ, smul_smul, mul_comm r]
    · intro y hy z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
      simp only [hb, add_sub_add_right_eq_sub]
      exact s x hx w hw
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      have hr1 : ∀ z, rk (fun y => θ (p + glo f y) + φ) (S.image fun x => loc f (x - p))
          (loc f (z - p)) = rk θ S z := fun z => by
        rw [plan_rk_image hg (fun y => θ (p + glo f y) + φ) S z]
        simp only [hb, rk, add_le_add_iff_right]
      rw [Finset.sum_image fun x _ y _ e => hg e, Finset.card_image_of_injective _ hg,
        Finset.card_image_of_injective _ hg]
      simp only [hb, hr1]
      rw [t x hx, plan_loc_add, hφ, smul_smul]
      have hs : ∑ a ∈ A, (θ a + φ - 2 * Real.pi * rk θ S a / S.card) =
          ∑ a ∈ A, (θ a - 2 * Real.pi * rk θ S a / S.card) + A.card * φ := by
        rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [hs, add_div, mul_div_cancel_left₀ _ hAc, ← add_assoc,
        show 27 * r * f.scale = 27 * (f.scale * r) by ring]
  · refine ⟨fun y => φ - θ (p + glo f y), ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      simp only [hb]
      conv_lhs => rw [e x hx]
      rw [plan_loc_add, hφ, smul_smul, mul_comm r]
    · intro y hy z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
      simp only [hb, sub_sub_sub_cancel_left]
      exact s w hw x hx
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      have hr1 : ∀ z ∈ S, (rk (fun y => φ - θ (p + glo f y)) (S.image fun x => loc f (x - p))
          (loc f (z - p)) : ℝ) = S.card + 1 - rk θ S z := fun z hz => by
        rw [plan_rk_image hg (fun y => φ - θ (p + glo f y)) S z]
        simp only [hb]
        rw [eq_sub_iff_add_eq]
        exact_mod_cast plan_rk_neg hθ φ hz
      rw [Finset.sum_image fun x _ y _ e => hg e, Finset.card_image_of_injective _ hg,
        Finset.card_image_of_injective _ hg]
      have hs : ∑ a ∈ A, (φ - θ a - 2 * Real.pi *
          rk (fun y => φ - θ (p + glo f y)) (S.image fun x => loc f (x - p)) (loc f (a - p)) /
            S.card) =
          A.card * (φ - 2 * Real.pi * (S.card + 1) / S.card) -
            ∑ a ∈ A, (θ a - 2 * Real.pi * rk θ S a / S.card) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [hr1 a (hA ha)]
        ring
      simp only [hb]
      rw [hs, hr1 x hx, t x hx, plan_loc_add, hφ, smul_smul, sub_div, mul_div_cancel_left₀ _ hAc,
        show 27 * r * f.scale = 27 * (f.scale * r) by ring]
      congr 3
      ring

/-- The slots are on the circle of radius `27 r`. -/
protected theorem Plan.dist {o : P} {r : ℝ} {A S : Finset P} {T : P → P} (hr : 0 < r)
    (h : Plan o r A S T) {x : P} (hx : x ∈ S) : dist (T x) o = 27 * r := by
  obtain ⟨θ, -, -, t⟩ := h
  rw [t x hx]
  exact dist_dir o (by positivity) _

/-! ## Segments, half-planes and discs -/

/-- An inner product with a point of a segment. -/
theorem gp_ip_seg {a b x : P} (h : x ∈ segment ℝ a b) (o v : P) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β = 1 ∧
      inner ℝ (x - o) v = α * inner ℝ (a - o) v + β * inner ℝ (b - o) v := by
  obtain ⟨α, β, h1, h2, h3, rfl⟩ := h
  refine ⟨α, β, h1, h2, h3, ?_⟩
  have : α • a + β • b - o = α • (a - o) + β • (b - o) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, h3, one_smul]
  rw [this, inner_add_left, inner_smul_left, inner_smul_left]
  simp

/-- A closed half-plane holds the segments of its points. -/
theorem gp_seg_ge {a b x o v : P} {s : ℝ} (h : x ∈ segment ℝ a b) (ha : s ≤ inner ℝ (a - o) v)
    (hb : s ≤ inner ℝ (b - o) v) : s ≤ inner ℝ (x - o) v := by
  obtain ⟨α, β, h1, h2, h3, h4⟩ := gp_ip_seg h o v
  have h5 := mul_le_mul_of_nonneg_left ha h1
  have h6 := mul_le_mul_of_nonneg_left hb h2
  have h7 : s = α * s + β * s := by rw [← add_mul, h3, one_mul]
  rw [h4]; linarith

/-- An open half-plane holds the segments of its points. -/
theorem gp_seg_lt {a b x o v : P} {s : ℝ} (h : x ∈ segment ℝ a b) (ha : inner ℝ (a - o) v < s)
    (hb : inner ℝ (b - o) v < s) : inner ℝ (x - o) v < s := by
  obtain ⟨α, β, h1, h2, h3, h4⟩ := gp_ip_seg h o v
  have h5 := mul_le_mul_of_nonneg_left ha.le h1
  have h6 := mul_le_mul_of_nonneg_left hb.le h2
  have h7 : s = α * s + β * s := by rw [← add_mul, h3, one_mul]
  rw [h4]
  rcases h1.eq_or_lt with h8 | h8
  · have h9 : β = 1 := by linarith
    rw [← h8, h9]; linarith
  · have := mul_lt_mul_of_pos_left ha h8
    linarith

/-- A disc holds the segments of its points. -/
theorem gp_seg_dist {a b x o : P} {s : ℝ} (h : x ∈ segment ℝ a b) (ha : dist a o ≤ s)
    (hb : dist b o ≤ s) : dist x o ≤ s :=
  (convex_closedBall o s).segment_subset (Metric.mem_closedBall.2 ha) (Metric.mem_closedBall.2 hb) h

/-- The inside of a segment of a disc is in the open disc. -/
theorem gp_open_dist {a b x o : P} {s : ℝ} (h : x ∈ openSegment ℝ a b) (hab : a ≠ b)
    (ha : dist a o ≤ s) (hb : dist b o ≤ s) : dist x o < s := by
  rcases eq_or_ne s 0 with rfl | hs
  · exact absurd ((dist_le_zero.1 ha).trans (dist_le_zero.1 hb).symm) hab
  · have h3 := (strictConvex_closedBall ℝ o s).openSegment_subset (Metric.mem_closedBall.2 ha)
      (Metric.mem_closedBall.2 hb) hab h
    rwa [interior_closedBall _ hs, Metric.mem_ball] at h3

/-- The inner product of two points of a circle. -/
theorem gp_ip_dist {o a b : P} {r : ℝ} (ha : dist a o = r) (hb : dist b o = r) :
    inner ℝ (a - o) (b - o) = r ^ 2 - dist a b ^ 2 / 2 := by
  have h := norm_sub_sq_real (a - o) (b - o)
  rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ha, hb] at h
  linarith

/-- The Cauchy inequality from a centre. -/
theorem gp_ip_le (o a b : P) : inner ℝ (a - o) (b - o) ≤ dist a o * dist b o := by
  rw [dist_eq_norm, dist_eq_norm]; exact real_inner_le_norm _ _

/-- A point whose product with a point of the circle `s` is at least `s ^ 2` is not inside it. -/
theorem gp_out {o a b : P} {s : ℝ} (hs : 0 < s) (hb : dist b o = s)
    (h : s ^ 2 ≤ inner ℝ (a - o) (b - o)) : s ≤ dist a o := by
  have := h.trans (gp_ip_le o a b)
  rw [hb] at this
  nlinarith

/-- Two circles with three common points have the same centre. -/
theorem gp_centre {X : Finset P} {o o' : P} {r r' : ℝ} (hX : 3 ≤ X.card)
    (h : ∀ x ∈ X, dist x o = r) (h' : ∀ x ∈ X, dist x o' = r') : o = o' ∧ r = r' := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 (by omega : 2 < X.card)
  have hd : Module.finrank ℝ P = 2 := by simp [P]
  have : Fact (Module.finrank ℝ P = 2) := ⟨hd⟩
  have ho : o = o' := by
    by_contra hne
    rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hd hne hab
      (h a ha) (h b hb) (h c hc) (h' a ha) (h' b hb) (h' c hc) with h1 | h1
    · exact hac h1.symm
    · exact hbc h1.symm
  subst ho
  exact ⟨rfl, (h a ha).symm.trans (h' a ha)⟩

/-! ## Sight -/

/-- A robot is hidden only by a robot between: a line with the robot on one side and the two others
strictly on the other side shows that it does not hide them. -/
theorem gp_not_between {x y z o v : P} {s : ℝ} (hz : s ≤ inner ℝ (z - o) v)
    (hx : inner ℝ (x - o) v < s) (hy : inner ℝ (y - o) v < s) : z ∉ openSegment ℝ x y := fun h =>
  absurd (gp_seg_lt (openSegment_subset_segment ℝ _ _ h) hx hy) (not_lt.2 hz)

/-- A point between `x` and a point between `x` and `y` is between `x` and `y`. -/
theorem gp_between_trans {x y z w : P} (h : z ∈ openSegment ℝ x y) (h' : w ∈ openSegment ℝ x z) :
    w ∈ openSegment ℝ x y := by
  obtain ⟨a, b, ha, hb, hab, h1⟩ := h'
  obtain ⟨a', b', ha', hb', hab', h2⟩ := h
  refine ⟨a + b * a', b * b', by positivity, by positivity, ?_, ?_⟩
  · linear_combination hab + b * hab'
  · rw [← h1, ← h2]; module

/-- A point strictly between two different points is neither of them. -/
theorem gp_between_ne {x y z : P} (hxy : x ≠ y) (h : z ∈ openSegment ℝ x y) : z ≠ x ∧ z ≠ y := by
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · subst h1
    exact hxy (left_mem_openSegment_iff.1 h)
  · subst h1
    exact hxy (right_mem_openSegment_iff.1 h)

/-- Towards any robot `j` at another point, robot `i` sees `j` or a robot between. -/
theorem gp_nearest {n : ℕ} (p : Config n) {i j : Fin n} (hij : p i ≠ p j) :
    ∃ l, l ≠ i ∧ SeesOpaque p i l ∧ (l = j ∨ p l ∈ openSegment ℝ (p i) (p j)) := by
  classical
  by_cases hs : SeesOpaque p i j
  · exact ⟨j, fun h => hij (by rw [h]), hs, Or.inl rfl⟩
  let B := Finset.univ.filter fun l => l ≠ i ∧ l ≠ j ∧ p l ∈ openSegment ℝ (p i) (p j)
  have hB : B.Nonempty := by
    unfold SeesOpaque at hs
    push Not at hs
    obtain ⟨l, h1, h2, h3⟩ := hs
    exact ⟨l, by simp [B, h1, h2, h3]⟩
  obtain ⟨l, hl, hmin⟩ := B.exists_min_image (fun l => dist (p i) (p l)) hB
  simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hl hmin
  refine ⟨l, hl.1, fun k hk1 hk2 hk3 => ?_, Or.inr hl.2.2⟩
  have h1 := gp_between_trans hl.2.2 hk3
  have h2 := dist_lt_of_mem_openSegment (gp_between_ne hij hl.2.2).1.symm hk3
  by_cases hkj : k = j
  · subst hkj
    exact absurd (dist_lt_of_mem_openSegment hij hl.2.2) (by linarith)
  · exact absurd (hmin k ⟨hk1, hkj, h1⟩) (not_le.2 h2)

/-! ## Displacements on the circle -/

/-- The point `y` of the circle is much nearer to `c i` than any other robot of the start. -/
def Cap {n : ℕ} (c : Config n) (o : P) (r : ℝ) (i : Fin n) (y : P) : Prop :=
  dist y o = r ∧ ∀ j, j ≠ i → 3 * dist y (c i) ≤ dist (c j) (c i)

/-- The start is in its cap. -/
theorem Cap.self {n : ℕ} {c : Config n} {o : P} {r : ℝ} (h : ∀ i, dist (c i) o = r) (i : Fin n) :
    Cap c o r i (c i) := ⟨h i, fun j _ => by rw [dist_self, mul_zero]; exact dist_nonneg⟩

/-- A cap point stays in the half-plane of its displacement and off the ones of the others. -/
theorem Cap.sep {n : ℕ} {c : Config n} {o : P} {r : ℝ} (hc : Function.Injective c)
    (h : ∀ i, dist (c i) o = r) {i j : Fin n} (hij : i ≠ j) {y z : P} (hy : Cap c o r i y)
    (hz : Cap c o r j z) : inner ℝ (y - o) (c j - o) < inner ℝ (z - o) (c j - o) := by
  rw [gp_ip_dist hy.1 (h j), gp_ip_dist hz.1 (h j)]
  have h1 := hy.2 j hij.symm
  have h2 := hz.2 i hij
  have h3 := dist_triangle_left (c i) (c j) y
  have h4 : 0 < dist (c i) (c j) := dist_pos.2 (hc.ne hij)
  have h5 := dist_nonneg (x := z) (y := c j)
  rw [dist_comm (c j) (c i)] at h1
  have h6 : dist z (c j) < dist y (c j) := by linarith
  nlinarith

/-- Cap points of different robots are different. -/
theorem Cap.ne {n : ℕ} {c : Config n} {o : P} {r : ℝ} (hc : Function.Injective c)
    (h : ∀ i, dist (c i) o = r) {i j : Fin n} (hij : i ≠ j) {y z : P} (hy : Cap c o r i y)
    (hz : Cap c o r j z) : y ≠ z := by
  rintro rfl
  exact lt_irrefl _ (hy.sep hc h hij hz)

/-- **While robots move inside their caps, every robot sees every robot.** -/
theorem gp_caps_see {n : ℕ} {c : Config n} {o : P} {r : ℝ} (hc : Function.Injective c)
    (h : ∀ i, dist (c i) o = r) {q x : Config n} (hq : ∀ i, Cap c o r i (q i))
    (hx : ∀ i, x i ∈ segment ℝ (c i) (q i)) (i j : Fin n) : SeesOpaque x i j := by
  intro l hli hlj
  have key : ∀ k, k ≠ l → inner ℝ (x k - o) (c l - o) < inner ℝ (q l - o) (c l - o) := fun k hk =>
    gp_seg_lt (hx k) ((Cap.self h k).sep hc h hk (hq l)) ((hq k).sep hc h hk (hq l))
  refine gp_not_between (o := o) (v := c l - o) (gp_seg_ge (hx l) ?_ le_rfl) (key i hli.symm)
    (key j hlj.symm)
  rw [gp_ip_dist (h l) (h l), gp_ip_dist (hq l).1 (h l), dist_self]
  nlinarith [sq_nonneg (dist (q l) (c l))]

/-- While robots move inside their caps, they are on different points. -/
theorem gp_caps_ne {n : ℕ} {c : Config n} {o : P} {r : ℝ} (hc : Function.Injective c)
    (h : ∀ i, dist (c i) o = r) {q x : Config n} (hq : ∀ i, Cap c o r i (q i))
    (hx : ∀ i, x i ∈ segment ℝ (c i) (q i)) {i j : Fin n} (hij : i ≠ j) : x i ≠ x j := by
  intro h1
  have h2 := gp_seg_lt (hx i) ((Cap.self h i).sep hc h hij (hq j)) ((hq i).sep hc h hij (hq j))
  have h3 : inner ℝ (q j - o) (c j - o) ≤ inner ℝ (x j - o) (c j - o) := by
    refine gp_seg_ge (hx j) ?_ le_rfl
    rw [gp_ip_dist (h j) (h j), gp_ip_dist (hq j).1 (h j), dist_self]
    nlinarith [sq_nonneg (dist (q j) (c j))]
  rw [h1] at h2
  exact absurd h2 (not_lt.2 h3)

/-! ## The radial projection -/

/-- The projection is on the circle. -/
theorem gp_radial_dist {o x : P} {r : ℝ} (hr : 0 < r) (hx : x ≠ o) : dist (radial o r x) o = r := by
  have h : 0 < ‖x - o‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  rw [radial, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div, abs_norm,
    div_mul_cancel₀ _ h.ne', abs_of_pos hr]

/-- The projection of a point of the ray of `y` on the circle is `y`. -/
theorem gp_radial_ray {o y x : P} {r μ : ℝ} (hr : 0 < r) (hy : dist y o = r) (hμ : 0 < μ)
    (hx : x - o = μ • (y - o)) : radial o r x = y := by
  rw [dist_eq_norm] at hy
  rw [radial, hx, norm_smul, hy, Real.norm_eq_abs, abs_of_pos hμ, smul_smul,
    div_mul_eq_mul_div, div_eq_one_iff_eq (by positivity) |>.2 (mul_comm r μ), one_smul,
    add_sub_cancel]

/-- The projection of a point of the circle is the point. -/
theorem gp_radial_self {o y : P} {r : ℝ} (hr : 0 < r) (hy : dist y o = r) : radial o r y = y :=
  gp_radial_ray hr hy one_pos (one_smul ℝ _).symm

/-- The projection of a robot that moves inside its cap is in its cap. -/
theorem gp_radial_cap {n : ℕ} (hn : 2 ≤ n) {c : Config n} {o : P} {r : ℝ} (hr : 0 < r)
    (h : ∀ i, dist (c i) o = r) {i : Fin n} {y x : P} (hy : Cap c o r i y)
    (hx : x ∈ segment ℝ (c i) y) : Cap c o r i (radial o r x) := by
  have h0 := gp_ip_dist hy.1 (h i)
  have hd := dist_nonneg (x := y) (y := c i)
  obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    exact exists_ne i
  have h1 : dist (c j) (c i) ≤ 2 * r := by
    have := dist_triangle_right (c j) (c i) o
    rw [h, h] at this; linarith
  have h2 := hy.2 j hj
  have h3 : 0 < inner ℝ (y - o) (c i - o) := by rw [h0]; nlinarith
  have h4 : inner ℝ (y - o) (c i - o) ≤ inner ℝ (x - o) (c i - o) := by
    refine gp_seg_ge hx ?_ le_rfl
    rw [gp_ip_dist (h i) (h i), h0, dist_self]; nlinarith
  have hxo : x ≠ o := by
    rintro rfl
    rw [sub_self, inner_zero_left] at h4; linarith
  have h5 : 0 < ‖x - o‖ := norm_pos_iff.2 (sub_ne_zero.2 hxo)
  have h6 : ‖x - o‖ ≤ r := by
    rw [← dist_eq_norm]; exact gp_seg_dist hx (h i).le hy.1.le
  have h7 := gp_radial_dist hr hxo
  refine ⟨h7, fun j hj => le_trans ?_ (hy.2 j hj)⟩
  have h8 : inner ℝ (radial o r x - o) (c i - o) = r / ‖x - o‖ * inner ℝ (x - o) (c i - o) := by
    rw [radial, add_sub_cancel_left, inner_smul_left]; simp
  have h9 : 1 ≤ r / ‖x - o‖ := (one_le_div h5).2 h6
  have h10 : inner ℝ (y - o) (c i - o) ≤ inner ℝ (radial o r x - o) (c i - o) := by
    rw [h8]; nlinarith
  rw [h0, gp_ip_dist h7 (h i)] at h10
  have : dist (radial o r x) (c i) ≤ dist y (c i) := by
    refine (pow_le_pow_iff_left₀ dist_nonneg hd two_ne_zero).1 (by linarith)
  linarith

/-! ## The local map of a frame -/

/-- `glo` is additive. -/
theorem gp_loc_glo (f : Frame) (v : P) : loc f (glo f v) = v := by
  have h := f.scale_pos.ne'
  simp only [glo, loc]
  rw [Matrix.mulVec_smul, Frame.rot_transpose_rot, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- `loc` keeps differences. -/
theorem gp_loc_sub (f : Frame) (u v : P) : loc f (u - v) = loc f u - loc f v :=
  (locL f).map_sub u v

/-- `loc` keeps multiples. -/
theorem gp_loc_smul (f : Frame) (a : ℝ) (v : P) : loc f (a • v) = a • loc f v :=
  (locL f).map_smul a v

/-- `loc` is injective. -/
theorem gp_loc_inj (f : Frame) {u v : P} (h : loc f u = loc f v) : u = v := by
  rw [← glo_loc f u, h, glo_loc]

/-- `loc` of the zero vector. -/
theorem gp_loc_zero (f : Frame) : loc f 0 = 0 := (locL f).map_zero

/-- Two local points of the same robot differ by the local vector of the difference. -/
theorem gp_loc_diff (f : Frame) (p u v : P) : loc f (u - p) - loc f (v - p) = loc f (u - v) := by
  rw [← gp_loc_sub, sub_sub_sub_cancel_right]

/-- Local distances. -/
theorem gp_loc_dist (f : Frame) (p u v : P) :
    dist (loc f (u - p)) (loc f (v - p)) = f.scale * dist u v := by
  rw [dist_eq_norm, gp_loc_diff, dist_eq_norm]; exact norm_loc f _

/-- Local inner products. -/
theorem gp_loc_inner (f : Frame) (u v : P) :
    inner ℝ (loc f u) (loc f v) = f.scale ^ 2 * inner ℝ u v := by
  have h1 := norm_sub_sq_real (loc f u) (loc f v)
  have h2 := norm_sub_sq_real u v
  have e : ∀ w, ‖loc f w‖ = f.scale * ‖w‖ := norm_loc f
  rw [← gp_loc_sub, e, e, e] at h1
  linear_combination (1 / 2) * h1 - f.scale ^ 2 / 2 * h2

/-- The local map takes projections to projections. -/
theorem gp_loc_radial (f : Frame) (p o x : P) (r : ℝ) :
    radial (loc f (o - p)) (f.scale * r) (loc f (x - p)) = loc f (radial o r x - p) := by
  have e : ∀ w, ‖loc f w‖ = f.scale * ‖w‖ := norm_loc f
  rw [radial, gp_loc_diff, e, mul_div_mul_left _ _ f.scale_pos.ne', radial, plan_loc_add]

/-- The local map keeps "between". -/
theorem gp_loc_between (f : Frame) (p x y z : P) :
    loc f (z - p) ∈ openSegment ℝ (loc f (x - p)) (loc f (y - p)) ↔ z ∈ openSegment ℝ x y := by
  have key : ∀ a b : ℝ, a + b = 1 →
      a • loc f (x - p) + b • loc f (y - p) = loc f (a • x + b • y - p) := by
    intro a b hab
    have h1 := (locL f).map_add (a • (x - p)) (b • (y - p))
    rw [(locL f).map_smul, (locL f).map_smul] at h1
    have h2 : a • (x - p) + b • (y - p) = a • x + b • y - p := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    rw [h2] at h1
    exact h1.symm
  constructor
  · rintro ⟨a, b, ha, hb, hab, h⟩
    rw [key a b hab] at h
    exact ⟨a, b, ha, hb, hab, sub_left_injective (gp_loc_inj f h)⟩
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨a, b, ha, hb, hab, key a b hab⟩

/-- The local map is a similarity of the plane. -/
theorem gp_loc_sim (f : Frame) (p : P) : ∃ g : P ≃ P, IsSim g ∧ ∀ x, g x = loc f (x - p) :=
  ⟨⟨fun x => loc f (x - p), fun y => p + glo f y, fun x => by simp [glo_loc],
    fun y => by simp [gp_loc_glo]⟩, ⟨f.scale, f.scale_pos, fun x y => gp_loc_dist f p x y⟩,
    fun _ => rfl⟩

/-! ## The rule -/

/-- The **private memory**: a robot at `p` that sees a landmark at `q` reads `memF (q - p)`. -/
noncomputable def memF : P → P × Finset P := Classical.choose exists_memory

/-- The frame-free choice of the group `U`. -/
noncomputable def sel : Finset P → Finset P := Classical.choose exists_roles

/-- The colours: the group (`true` for `A`) and the level. -/
abbrev GCol := Bool × Fin 10

/-- The level of a colour. -/
def lv (x : GCol) : ℕ := x.2

open Classical in
/-- All robots of a view, on the circle. -/
noncomputable def vS (o : P) (r : ℝ) (V : Finset (P × GCol)) : Finset P :=
  V.image fun x => radial o r x.1

open Classical in
/-- The robots of `A` of a view, on the circle. -/
noncomputable def vA (o : P) (r : ℝ) (V : Finset (P × GCol)) : Finset P :=
  (V.filter fun x => x.2.1 = true).image fun x => radial o r x.1

open Classical in
/-- `y` is a place where a robot of `U` remembers its slot and the slots of `A`, relative to every
slot. -/
def GoodU (V : Finset (P × GCol)) (y : P) : Prop :=
  ∃ (o : P) (r : ℝ) (T : P → P), 0 < r ∧ (∀ x ∈ V, x.2.1 = true → dist x.1 o = r) ∧
    dist y o = r ∧ Plan o r (vA o r V) (vS o r V) T ∧
    (∀ x ∈ V, x.1 ≠ 0 → 4 * dist y 0 ≤ dist x.1 0) ∧
    ∀ x ∈ V, x.1 ≠ 0 → memF (T (radial o r x.1) - y) =
      (T 0 - y, (vA o r V).image fun z => T z - y)

/-- `y` is a place on the ray where a robot of `A` remembers its way to its slot (two stops `w₁`,
`w₂`), relative to every robot of `U`. -/
def GoodA (V : Finset (P × GCol)) (y : P) : Prop :=
  ∃ (o : P) (r : ℝ) (T : P → P) (l : ℝ) (w₁ w₂ : P), 0 < r ∧
    (∀ x ∈ V, x.2.1 = false → dist x.1 o = r) ∧ dist 0 o = r ∧
    Plan o r (vA o r V) (vS o r V) T ∧ 1 < l ∧ l < 3 / 2 ∧ y = o + l • (0 - o) ∧
    (∀ x ∈ V, x.1 ≠ 0 → l * inner ℝ (radial o r x.1 - o) (0 - o) < r ^ 2) ∧
    dist w₁ o = 3 * r ∧ dist w₂ o = 9 * r ∧ l * r ^ 2 ≤ inner ℝ (w₁ - o) (0 - o) ∧
    9 * r ^ 2 ≤ inner ℝ (w₂ - o) (w₁ - o) ∧ 81 * r ^ 2 ≤ inner ℝ (T 0 - o) (w₂ - o) ∧
    ∀ x ∈ V, x.2.1 = false → (memF (x.1 - y)).1 = w₁ - y ∧ (memF (x.1 - w₁)).1 = w₂ - w₁ ∧
      (memF (x.1 - w₂)).1 = T 0 - w₂

/-- A robot of `U` in the view. -/
noncomputable def lmU (V : Finset (P × GCol)) : P :=
  (Classical.epsilon fun v : P × GCol => v ∈ V ∧ v.2.1 = false).1

/-- A landed robot in the view. -/
noncomputable def lmL (V : Finset (P × GCol)) : P :=
  (Classical.epsilon fun v : P × GCol => v ∈ V ∧ 8 ≤ lv v.2).1

/-- Every slot of `A` is seen landed or is behind a still robot of `U`. -/
def Ack (V : Finset (P × GCol)) : Prop :=
  ∀ t ∈ (memF (lmL V)).2, (∃ x ∈ V, x.1 = t ∧ 8 ≤ lv x.2) ∨
    ∃ x ∈ V, x.2.1 = false ∧ (lv x.2 = 3 ∨ lv x.2 = 4) ∧ x.1 ∈ openSegment ℝ 0 t

open Classical in
/-- A landed robot shows the last colour when it sees landed robots only. -/
noncomputable def ruleL (b : Bool) (V : Finset (P × GCol)) : GCol × P :=
  if ∀ x ∈ V, 8 ≤ lv x.2 then ((true, 9), 0) else ((b, 8), 0)

open Classical in
/-- The rule of `A`: load, two stops, slot. -/
noncomputable def ruleA (k : ℕ) (V : Finset (P × GCol)) : GCol × P :=
  if k = 1 then
    if (∀ x ∈ V, 1 ≤ lv x.2 ∧ (x.2.1 = false → 3 ≤ lv x.2)) ∧ ∃ y, GoodA V y then
      ((true, 2), Classical.epsilon (GoodA V)) else ((true, 1), 0)
  else if k = 2 then
    if (∀ x ∈ V, x.2.1 = true → 2 ≤ lv x.2) ∧ ∃ v ∈ V, v.2.1 = false then
      ((true, 3), (memF (lmU V)).1) else ((true, 2), 0)
  else if k = 3 then ((true, 4), 0)
  else if k = 4 then
    if ∃ v ∈ V, v.2.1 = false then ((true, 5), (memF (lmU V)).1) else ((true, 4), 0)
  else if k = 5 then ((true, 6), 0)
  else if k = 6 then
    if ∃ v ∈ V, v.2.1 = false then ((true, 7), (memF (lmU V)).1) else ((true, 6), 0)
  else if k = 7 then ((true, 8), 0)
  else ruleL true V

open Classical in
/-- The rule of `U`: load, wait for `A`, slot. -/
noncomputable def ruleU (k : ℕ) (V : Finset (P × GCol)) : GCol × P :=
  if k = 1 then
    if (∀ x ∈ V, 1 ≤ lv x.2) ∧ ∃ y, GoodU V y then
      ((false, 2), Classical.epsilon (GoodU V)) else ((false, 1), 0)
  else if k = 2 then ((false, 3), 0)
  else if k = 3 then
    if (∃ v ∈ V, 8 ≤ lv v.2) ∧ Ack V then ((false, 4), 0) else ((false, 3), 0)
  else if k = 4 then
    if (∀ x ∈ V, x.2.1 = false → 4 ≤ lv x.2) ∧ ∃ v ∈ V, 8 ≤ lv v.2 then
      ((false, 5), (memF (lmL V)).1) else ((false, 4), 0)
  else if k = 5 then ((false, 8), 0)
  else ruleL false V

open Classical in
/-- **The rule of the phase.** -/
noncomputable def gRule : Rule GCol := fun x V =>
  if lv x = 0 then ((decide (0 ∉ sel (V.image Prod.fst)), 1), 0)
  else if lv x = 9 then (x, 0)
  else if x.1 = true then ruleA (lv x) V else ruleU (lv x) V

/-! ## The fixed data of a run -/

/-- The data of a run: the start `c` on the circle `(o, r)`, the group `A`, the slots, the frames. -/
structure GW (n : ℕ) where
  c : Config n
  o : P
  r : ℝ
  A : Finset (Fin n)
  T : P → P
  f : Fin n → Frame

/-- The slot of robot `i`. -/
def GW.t {n : ℕ} (w : GW n) (i : Fin n) : P := w.T (w.c i)

open Classical in
/-- The facts on the data of a run. -/
structure GW.Ok {n : ℕ} (w : GW n) : Prop where
  hr : 0 < w.r
  inj : Function.Injective w.c
  circ : ∀ i, dist (w.c i) w.o = w.r
  n7 : 7 ≤ n
  cU : 3 ≤ (Finset.univ.filter fun i => i ∉ w.A).card
  cA : (Finset.univ.filter fun i => i ∉ w.A).card ≤ w.A.card
  plan : Plan w.o w.r (w.A.image w.c) (Finset.univ.image w.c) w.T
  role : ∀ i (f : Frame) (p : P),
    (i ∈ w.A ↔ loc f (w.c i - p) ∉ sel (Finset.univ.image fun j => loc f (w.c j - p)))

open Classical in
/-- Every start of the phase has such data. -/
theorem GW.exists {n : ℕ} {c : Config n} (f : Fin n → Frame) (h : OnCircle n c) (hn : 7 ≤ n)
    (hne : ¬ AllEquivalent (pts c)) : ∃ w : GW n, w.c = c ∧ w.f = f ∧ w.Ok := by
  obtain ⟨hc, o, r, hr, ho⟩ := h
  have hp : pts c = Finset.univ.image c := rfl
  rw [hp] at hne
  have hcard : (Finset.univ.image c).card = n := by
    rw [Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin]
  have hS : ∀ x ∈ Finset.univ.image c, dist x o = r := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    exact ho i
  obtain ⟨h1, h2, h3, h4⟩ := Classical.choose_spec exists_roles _ o r hr hS (by rw [hcard]; exact hn)
    hne
  change sel _ ⊆ _ at h1
  change 3 ≤ (sel _).card at h2
  change 2 * (sel _).card ≤ _ at h3
  change ∀ g : P ≃ P, IsSim g → sel _ = (sel _).image g at h4
  let A : Finset (Fin n) := Finset.univ.filter fun i => c i ∉ sel (Finset.univ.image c)
  have hU : (Finset.univ.filter fun i => i ∉ A).card = (sel (Finset.univ.image c)).card := by
    rw [← Finset.card_image_of_injective _ hc]
    congr 1
    ext x
    simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (h1 hx)
      exact ⟨i, hx, rfl⟩
  have hsum : A.card + (Finset.univ.filter fun i => i ∉ A).card = n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i => i ∈ A)
    rw [Finset.card_univ, Fintype.card_fin] at this
    simpa using this
  obtain ⟨T, hT⟩ := Plan.exists hr (A.image c) (Finset.univ.image c) hS
  refine ⟨⟨c, o, r, A, T, f⟩, rfl, rfl, hr, hc, ho, hn, by simpa only [hU] using h2,
    by change _ ≤ A.card; rw [hcard] at h3; simp only [hU] at hsum ⊢; omega, hT, fun i f p => ?_⟩
  obtain ⟨g, hg, hgx⟩ := gp_loc_sim f p
  have h5 := h4 g hg
  rw [Finset.image_image] at h5
  have h6 : (⇑g ∘ c) = fun j => loc f (c j - p) := by funext j; exact hgx _
  rw [h6] at h5
  rw [h5, ← hgx, Finset.mem_image]
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_iff_not]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨x, h, h'⟩ => g.injective h' ▸ h⟩

/-- The slots are on the big circle. -/
theorem GW.Ok.dist_t {n : ℕ} {w : GW n} (h : w.Ok) (i : Fin n) : dist (w.t i) w.o = 27 * w.r := by
  classical
  exact Plan.dist h.hr h.plan (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- The slots are different. -/
theorem GW.Ok.t_inj {n : ℕ} {w : GW n} (h : w.Ok) : Function.Injective w.t := by
  classical
  intro i j hij
  exact h.inj (Plan.injOn h.hr h.plan (by simp) (by simp) hij)

/-! ## Views -/

/-- The members of a view. -/
theorem mem_lview {n : ℕ} {f : Frame} {pos : Config n} {col : Fin n → GCol} {i : Fin n}
    {x : P × GCol} : x ∈ lview f pos col i ↔
      ∃ j, (j = i ∨ SeesOpaque pos i j) ∧ (loc f (pos j - pos i), col j) = x := by
  classical
  simp [lview]

/-- The projected views when every robot is seen. -/
theorem vS_eq {n : ℕ} {f : Frame} {pos : Config n} {col : Fin n → GCol} {i : Fin n}
    (hsee : ∀ j, j = i ∨ SeesOpaque pos i j) {o : P} {r : ℝ} {q : Config n}
    (hq : ∀ j, radial o r (pos j) = q j) :
    vS (loc f (o - pos i)) (f.scale * r) (lview f pos col i) = by
      classical exact Finset.univ.image fun j => loc f (q j - pos i) := by
  classical
  ext x
  simp only [vS, Finset.mem_image, mem_lview, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨j, _, rfl⟩, rfl⟩
    exact ⟨j, by rw [gp_loc_radial, hq]⟩
  · rintro ⟨j, rfl⟩
    exact ⟨_, ⟨j, hsee j, rfl⟩, by rw [gp_loc_radial, hq]⟩

/-- The projected views of `A` when every robot is seen. -/
theorem vA_eq {n : ℕ} {f : Frame} {pos : Config n} {col : Fin n → GCol} {i : Fin n}
    (hsee : ∀ j, j = i ∨ SeesOpaque pos i j) {o : P} {r : ℝ} {q : Config n}
    (hq : ∀ j, radial o r (pos j) = q j) {A : Finset (Fin n)}
    (hA : ∀ j, (col j).1 = true ↔ j ∈ A) :
    vA (loc f (o - pos i)) (f.scale * r) (lview f pos col i) = by
      classical exact A.image fun j => loc f (q j - pos i) := by
  classical
  ext x
  simp only [vA, Finset.mem_image, Finset.mem_filter, mem_lview]
  constructor
  · rintro ⟨_, ⟨⟨j, _, rfl⟩, h⟩, rfl⟩
    exact ⟨j, (hA j).1 h, by rw [gp_loc_radial, hq]⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, ⟨⟨j, hsee j, rfl⟩, (hA j).2 hj⟩, by rw [gp_loc_radial, hq]⟩

/-- **Decoding.** While `A` is on its rays and the robots of `U` are in their caps, a robot that sees
all robots computes the slots of the run. -/
theorem GW.Ok.decode {n : ℕ} {w : GW n} (h : w.Ok) (f : Frame) {pos : Config n}
    {col : Fin n → GCol} {i : Fin n} (hsee : ∀ j, j = i ∨ SeesOpaque pos i j) {q : Config n}
    (hq : ∀ j, radial w.o w.r (pos j) = q j) (hcap : ∀ j, Cap w.c w.o w.r j (q j))
    (hqA : ∀ j ∈ w.A, q j = w.c j) (hA : ∀ j, (col j).1 = true ↔ j ∈ w.A) :
    let V := lview f pos col i
    let o' := loc f (w.o - pos i)
    let r' := f.scale * w.r
    (∃ T', Plan o' r' (vA o' r' V) (vS o' r' V) T') ∧
    ∀ T', Plan o' r' (vA o' r' V) (vS o' r' V) T' →
      ∀ j, T' (loc f (q j - pos i)) = loc f (w.t j - pos i) := by
  classical
  intro V o' r'
  have hne : w.A.Nonempty := Finset.card_pos.1 (by have := h.cU; have := h.cA; omega)
  obtain ⟨Tq, hTq⟩ := Plan.exists h.hr (w.A.image q) (Finset.univ.image q) (by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
    exact (hcap j).1)
  have hst := Plan.stable h.inj h.hr w.A hne h.circ (fun j => (hcap j).1) hqA
    (fun a b hab => (hcap a).2 b hab.symm) h.plan hTq
  have hmap := Plan.map h.hr (Finset.image_subset_image (Finset.subset_univ _)) (hne.image q) hTq f
    (pos i)
  rw [Finset.image_image, Finset.image_image] at hmap
  have e1 : vS o' r' V = Finset.univ.image ((fun x => loc f (x - pos i)) ∘ q) := vS_eq hsee hq
  have e2 : vA o' r' V = w.A.image ((fun x => loc f (x - pos i)) ∘ q) := vA_eq hsee hq hA
  rw [e1, e2]
  refine ⟨⟨_, hmap⟩, fun T' hT' j => ?_⟩
  have h1 := Plan.unique (mul_pos f.scale_pos h.hr) (Finset.image_subset_image
    (Finset.subset_univ _)) (hne.image _) hT' hmap _
    (Finset.mem_image_of_mem ((fun x => loc f (x - pos i)) ∘ q) (Finset.mem_univ j))
  refine h1.trans ?_
  simp only [Function.comp_apply, glo_loc, add_sub_cancel]
  rw [hst j]; rfl

/-! ## What a loaded robot knows -/

open Classical in
/-- At `y`, robot `i` of `U` remembers its slot and the slots of `A`, relative to every other slot. -/
def GW.GU {n : ℕ} (w : GW n) (i : Fin n) (y : P) : Prop :=
  Cap w.c w.o w.r i y ∧ ∀ j, j ≠ i → memF (loc (w.f i) (w.t j - y)) =
    (loc (w.f i) (w.t i - y), w.A.image fun a => loc (w.f i) (w.t a - y))

/-- At `y`, robot `i` of `A` remembers the point `z`, relative to every robot of `U` (at `pu`). -/
def GW.MA {n : ℕ} (w : GW n) (pu : Config n) (i : Fin n) (y z : P) : Prop :=
  ∀ u, u ∉ w.A → (memF (loc (w.f i) (pu u - y))).1 = loc (w.f i) (z - y)

/-- A second stop of robot `i`. -/
def GW.G6 {n : ℕ} (w : GW n) (pu : Config n) (i : Fin n) (y : P) : Prop :=
  dist y w.o = 9 * w.r ∧ 81 * w.r ^ 2 ≤ inner ℝ (w.t i - w.o) (y - w.o) ∧ w.MA pu i y (w.t i)

/-- A first stop of robot `i`. -/
def GW.G4 {n : ℕ} (w : GW n) (pu : Config n) (i : Fin n) (y : P) : Prop :=
  dist y w.o = 3 * w.r ∧ ∃ z, w.G6 pu i z ∧ 9 * w.r ^ 2 ≤ inner ℝ (z - w.o) (y - w.o) ∧
    w.MA pu i y z

open Classical in
/-- The robots on the circle: `A` at the start, `U` at `pu`. -/
noncomputable def GW.q {n : ℕ} (w : GW n) (pu : Config n) (j : Fin n) : P :=
  if j ∈ w.A then w.c j else pu j

/-- A loading place of robot `i` of `A`. -/
def GW.G2 {n : ℕ} (w : GW n) (pu : Config n) (i : Fin n) (y : P) : Prop :=
  ∃ l : ℝ, 1 < l ∧ l < 3 / 2 ∧ y = w.o + l • (w.c i - w.o) ∧
    (∀ j, j ≠ i → l * inner ℝ (w.q pu j - w.o) (w.c i - w.o) < w.r ^ 2) ∧
    ∃ z, w.G4 pu i z ∧ l * w.r ^ 2 ≤ inner ℝ (z - w.o) (w.c i - w.o) ∧ w.MA pu i y z

/-- The local centre and radius are the true ones. -/
theorem gp_local_centre {n : ℕ} {w : GW n} (f : Frame) (p : P) {B : Finset (Fin n)}
    (hB : 3 ≤ B.card) {q : Config n} (hq : Function.Injective q) (hqo : ∀ j ∈ B, dist (q j) w.o = w.r)
    {o' : P} {r' : ℝ} (h' : ∀ j ∈ B, dist (loc f (q j - p)) o' = r') :
    o' = loc f (w.o - p) ∧ r' = f.scale * w.r := by
  classical
  have hi : Function.Injective fun j => loc f (q j - p) := fun a b hab =>
    hq (sub_left_injective (gp_loc_inj f hab))
  refine gp_centre (X := B.image fun j => loc f (q j - p)) ?_ ?_ ?_
  · rwa [Finset.card_image_of_injective _ hi]
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    exact h' j hj
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    rw [gp_loc_dist, hqo j hj]

/-- A local point is the image of its global point. -/
theorem gp_global (f : Frame) (p y : P) : loc f (p + glo f y - p) = y := by
  rw [add_sub_cancel_left, gp_loc_glo]

/-- The points of a finite set other than `0` are not near `0`. -/
theorem gp_gap (V : Finset (P × GCol)) : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ V, x.1 ≠ 0 → m ≤ dist x.1 0 := by
  classical
  rcases (V.filter fun x => x.1 ≠ 0).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun x hx h0 => ?_⟩
    have : x ∈ V.filter fun x => x.1 ≠ 0 := Finset.mem_filter.2 ⟨hx, h0⟩
    rw [h] at this; exact absurd this (Finset.notMem_empty _)
  · obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image _ (fun x : P × GCol => dist x.1 0) h
    exact ⟨_, dist_pos.2 (Finset.mem_filter.1 hx).2, fun z hz h0 =>
      hmin z (Finset.mem_filter.2 ⟨hz, h0⟩)⟩

/-- The two parts of the private memory. -/
theorem memF_seg (o v : P) (a b : ℝ) (hv : v ≠ 0) (hab : a < b) (Q : Finset P) (t : P) :
    ∃ l, a < l ∧ l < b ∧ ∀ q ∈ Q, (memF (q - (o + l • v))).1 = t - (o + l • v) := by
  obtain ⟨l, h1, h2, h3⟩ := (Classical.choose_spec exists_memory).1 o v a b hv hab Q t ∅
  exact ⟨l, h1, h2, fun q hq => congrArg Prod.fst (h3 q hq)⟩

open Classical in
/-- The private memory on an arc. -/
theorem memF_arc (o : P) (r a b : ℝ) (hr : 0 < r) (hab : a < b) (Q : Finset P) (t : P)
    (W : Finset P) : ∃ l, a < l ∧ l < b ∧ ∀ q ∈ Q, memF (q - (o + r • dir l)) =
      (t - (o + r • dir l), W.image fun x => x - (o + r • dir l)) := by
  obtain ⟨l, h1, h2, h3⟩ := (Classical.choose_spec exists_memory).2 o r a b hr hab Q t W
  refine ⟨l, h1, h2, fun q hq => (h3 q hq).trans ?_⟩
  congr!

/-- The situation of a loading robot of `U`: `A` is at the start, `U` in its caps. -/
structure SitU {n : ℕ} (w : GW n) (i : Fin n) (pos : Config n) (col : Fin n → GCol)
    (p : Config n) : Prop where
  me : pos i = w.c i
  cap : ∀ j, Cap w.c w.o w.r j (p j)
  seg : ∀ j, pos j ∈ segment ℝ (w.c j) (p j)
  still : ∀ j ∈ w.A, pos j = w.c j
  role : ∀ j, (col j).1 = true ↔ j ∈ w.A

/-- Every robot is seen. -/
theorem SitU.see {n : ℕ} {w : GW n} (h : w.Ok) {i : Fin n} {pos : Config n} {col : Fin n → GCol}
    {p : Config n} (S : SitU w i pos col p) (a b : Fin n) : SeesOpaque pos a b :=
  gp_caps_see h.inj h.circ S.cap S.seg a b

/-- The decoding facts of the situation. -/
theorem SitU.decode {n : ℕ} {w : GW n} (h : w.Ok) {i : Fin n} {pos : Config n}
    {col : Fin n → GCol} {p : Config n} (S : SitU w i pos col p) :
    let V := lview (w.f i) pos col i
    let o' := loc (w.f i) (w.o - pos i)
    let r' := (w.f i).scale * w.r
    (∃ T', Plan o' r' (vA o' r' V) (vS o' r' V) T') ∧
    ∀ T', Plan o' r' (vA o' r' V) (vS o' r' V) T' →
      ∀ j, T' (loc (w.f i) (radial w.o w.r (pos j) - pos i)) = loc (w.f i) (w.t j - pos i) :=
  by
  obtain ⟨q, hq⟩ : ∃ q : Config n, ∀ j, radial w.o w.r (pos j) = q j := ⟨_, fun _ => rfl⟩
  have h1 := h.decode (w.f i) (pos := pos) (col := col) (i := i) (fun j => Or.inr (S.see h i j)) hq
    (fun j => by
      rw [← hq]
      exact gp_radial_cap (by have := h.n7; omega) h.hr h.circ (S.cap j) (S.seg j))
    (fun j hj => by rw [← hq, S.still j hj]; exact gp_radial_self h.hr (h.circ j)) S.role
  simp only [hq]
  exact h1

/-- The robots are on different points. -/
theorem SitU.inj {n : ℕ} {w : GW n} (h : w.Ok) {i : Fin n} {pos : Config n} {col : Fin n → GCol}
    {p : Config n} (S : SitU w i pos col p) : Function.Injective pos := by
  intro a b hab
  by_contra hne
  exact gp_caps_ne h.inj h.circ S.cap S.seg hne hab

/-- **What a loading robot of `U` computes is a loading place.** -/
theorem SitU.sound {n : ℕ} {w : GW n} (h : w.Ok) {i : Fin n} {pos : Config n}
    {col : Fin n → GCol} {p : Config n} (S : SitU w i pos col p) {y : P}
    (hy : GoodU (lview (w.f i) pos col i) y) : w.GU i (pos i + glo (w.f i) y) := by
  classical
  obtain ⟨o', r', T', hr', h1, h2, h3, h4, h5⟩ := hy
  have hsee : ∀ j, j = i ∨ SeesOpaque pos i j := fun j => Or.inr (S.see h i j)
  have hmem : ∀ j, (loc (w.f i) (pos j - pos i), col j) ∈ lview (w.f i) pos col i :=
    fun j => mem_lview.2 ⟨j, hsee j, rfl⟩
  have hs := (w.f i).scale_pos
  obtain ⟨rfl, rfl⟩ := gp_local_centre (w := w) (w.f i) (pos i) (B := w.A)
    (by have := h.cU; have := h.cA; omega) h.inj (fun j _ => h.circ j) (o' := o') (r' := r')
    (fun j hj => by
      have h6 := h1 _ (hmem j) ((S.role j).2 hj)
      rw [← S.still j hj]; exact h6)
  have hD := (S.decode h).2 T' h3
  have hne : ∀ j, j ≠ i → loc (w.f i) (pos j - pos i) ≠ 0 := fun j hj h0 => by
    rw [← gp_loc_zero (w.f i)] at h0
    exact hj (S.inj h (sub_eq_zero.1 (gp_loc_inj _ h0)))
  have h0 : (0 : P) = loc (w.f i) (pos i - pos i) := by rw [sub_self, gp_loc_zero]
  have hqi : radial w.o w.r (pos i) = pos i := by
    rw [S.me]; exact gp_radial_self h.hr (h.circ i)
  have hT0 : T' 0 = loc (w.f i) (w.t i - pos i) := by
    have := hD i
    rw [hqi, ← h0] at this; exact this
  have hyy := gp_global (w.f i) (pos i) y
  set y' := pos i + glo (w.f i) y with hy'
  refine ⟨⟨?_, fun j hj => ?_⟩, fun j hj => ?_⟩
  · rw [← hyy, gp_loc_dist] at h2
    exact mul_left_cancel₀ hs.ne' h2
  · have h6 := h4 _ (hmem j) (hne j hj)
    dsimp only at h6
    rw [← hyy, h0, gp_loc_dist, gp_loc_dist, S.me] at h6
    have h7 : 4 * dist y' (w.c i) ≤ dist (pos j) (w.c i) :=
      le_of_mul_le_mul_left (by linarith) hs
    have h8 := (S.cap j).2 i hj.symm
    have h9 : dist (pos j) (w.c j) ≤ dist (p j) (w.c j) :=
      gp_seg_dist (S.seg j) (by rw [dist_self]; exact dist_nonneg) le_rfl
    have h10 := dist_triangle (pos j) (w.c j) (w.c i)
    rw [dist_comm (w.c i) (w.c j)] at h8
    linarith
  · have h6 := h5 _ (hmem j) (hne j hj)
    dsimp only at h6
    rw [gp_loc_radial, hD j, hT0, ← hyy, gp_loc_diff, gp_loc_diff,
      vA_eq hsee (fun _ => rfl) S.role, Finset.image_image] at h6
    rw [h6]
    congr 1
    refine Finset.image_congr fun a _ => ?_
    simp only [Function.comp_apply]
    rw [hD a, gp_loc_diff]

/-- **A loading robot of `U` finds a loading place.** -/
theorem SitU.complete {n : ℕ} {w : GW n} (h : w.Ok) {i : Fin n} {pos : Config n}
    {col : Fin n → GCol} {p : Config n} (S : SitU w i pos col p) :
    ∃ y, GoodU (lview (w.f i) pos col i) y := by
  classical
  obtain ⟨T', hT'⟩ := (S.decode h).1
  have hs := (w.f i).scale_pos
  have hr' := mul_pos hs h.hr
  set o' := loc (w.f i) (w.o - pos i)
  set r' := (w.f i).scale * w.r
  set V := lview (w.f i) pos col i
  have h0 : (0 : P) = loc (w.f i) (pos i - pos i) := by rw [sub_self, gp_loc_zero]
  have h0o : dist 0 o' = r' := by rw [h0, gp_loc_dist, S.me, h.circ]
  obtain ⟨θ, hθ⟩ := exists_dir h0o
  obtain ⟨m, hm, hmV⟩ := gp_gap V
  obtain ⟨l, h1, h2, h3⟩ := memF_arc o' r' θ (θ + m / (4 * r')) hr'
    (by have : 0 < m / (4 * r') := by positivity
        linarith) (V.image fun x => T' (radial o' r' x.1)) (T' 0) ((vA o' r' V).image T')
  refine ⟨o' + r' • dir l, o', r', T', hr', ?_, dist_dir o' hr' l, hT', fun x hx hx0 => ?_,
    fun x hx _ => ?_⟩
  · intro x hx hx1
    obtain ⟨j, _, rfl⟩ := mem_lview.1 hx
    rw [gp_loc_dist, S.still j ((S.role j).1 hx1), h.circ]
  · refine le_trans ?_ (hmV x hx hx0)
    have h4 : dist (o' + r' • dir l) 0 ≤ r' * (l - θ) := by
      have h7 : dist (o' + r' • dir l) 0 = dist (o' + r' • dir l) (o' + r' • dir θ) := by rw [← hθ]
      rw [h7, plan_chord o' hr']
      have h5 : |Real.sin ((l - θ) / 2)| ≤ (l - θ) / 2 := by
        have h6 : 0 ≤ (l - θ) / 2 := by linarith
        exact abs_le.2 ⟨by linarith [neg_le_of_abs_le (Real.abs_sin_le_one ((l - θ) / 2)), neg_abs_le (Real.sin ((l - θ) / 2)), Real.abs_sin_le_abs (x := (l - θ) / 2), abs_of_nonneg h6], Real.sin_le h6⟩
      nlinarith
    have h5 : l - θ < m / (4 * r') := by linarith
    rw [lt_div_iff₀ (by positivity)] at h5
    nlinarith
  · rw [h3 _ (Finset.mem_image_of_mem _ hx), Finset.image_image]
    rfl

/-! ## Loading of `A` -/

/-- The situation of a loading robot of `A`: `U` is loaded and still, `A` is on its rays. -/
structure SitA {n : ℕ} (w : GW n) (i : Fin n) (pos : Config n) (col : Fin n → GCol)
    (pu : Config n) : Prop where
  me : pos i = w.c i
  mem : i ∈ w.A
  still : ∀ j, j ∉ w.A → pos j = pu j ∧ Cap w.c w.o w.r j (pu j)
  ray : ∀ j ∈ w.A, ∃ μ : ℝ, 0 < μ ∧ pos j - w.o = μ • (w.c j - w.o)
  see : ∀ j, j = i ∨ SeesOpaque pos i j
  ne : ∀ j, j ≠ i → pos j ≠ pos i
  role : ∀ j, (col j).1 = true ↔ j ∈ w.A

/-- The robots on the circle are in their caps. -/
theorem SitA.cap {n : ℕ} {w : GW n} (h : w.Ok) {i : Fin n} {pos : Config n} {col : Fin n → GCol}
    {pu : Config n} (S : SitA w i pos col pu) (j : Fin n) : Cap w.c w.o w.r j (w.q pu j) := by
  unfold GW.q
  split_ifs with hj
  · exact Cap.self h.circ j
  · exact (S.still j hj).2

/-- The projections. -/
theorem SitA.proj {n : ℕ} {w : GW n} (h : w.Ok) {i : Fin n} {pos : Config n} {col : Fin n → GCol}
    {pu : Config n} (S : SitA w i pos col pu) (j : Fin n) :
    radial w.o w.r (pos j) = w.q pu j := by
  unfold GW.q
  split_ifs with hj
  · obtain ⟨μ, h1, h2⟩ := S.ray j hj
    exact gp_radial_ray h.hr (h.circ j) h1 h2
  · rw [(S.still j hj).1]; exact gp_radial_self h.hr (S.still j hj).2.1

/-- The decoding facts of the situation. -/
theorem SitA.decode {n : ℕ} {w : GW n} (h : w.Ok) {i : Fin n} {pos : Config n}
    {col : Fin n → GCol} {pu : Config n} (S : SitA w i pos col pu) :
    let V := lview (w.f i) pos col i
    let o' := loc (w.f i) (w.o - pos i)
    let r' := (w.f i).scale * w.r
    (∃ T', Plan o' r' (vA o' r' V) (vS o' r' V) T') ∧
    ∀ T', Plan o' r' (vA o' r' V) (vS o' r' V) T' →
      ∀ j, T' (loc (w.f i) (w.q pu j - pos i)) = loc (w.f i) (w.t j - pos i) :=
  by
  have h1 := h.decode (w.f i) (pos := pos) (col := col) (i := i) S.see (S.proj h) (S.cap h)
    (fun j hj => by simp [GW.q, hj]) S.role
  exact h1

/-- **What a loading robot of `A` computes is a loading place.** -/
theorem SitA.sound {n : ℕ} {w : GW n} (h : w.Ok) {i : Fin n} {pos : Config n}
    {col : Fin n → GCol} {pu : Config n} (S : SitA w i pos col pu) {y : P}
    (hy : GoodA (lview (w.f i) pos col i) y) : w.G2 pu i (pos i + glo (w.f i) y) := by
  classical
  obtain ⟨o', r', T', l, w₁, w₂, hr', h1, h2, h3, hl1, hl2, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hy
  have hmem : ∀ j, (loc (w.f i) (pos j - pos i), col j) ∈ lview (w.f i) pos col i :=
    fun j => mem_lview.2 ⟨j, S.see j, rfl⟩
  have hs := (w.f i).scale_pos
  have hs2 : 0 < (w.f i).scale ^ 2 := by positivity
  have hq : Function.Injective (w.q pu) := fun a b hab => by
    by_contra hne
    exact (S.cap h a).ne h.inj h.circ hne (S.cap h b) hab
  have hrole : ∀ j, j ∉ w.A → (col j).1 = false := fun j hj =>
    Bool.eq_false_iff.2 fun h => hj ((S.role j).1 h)
  have hqU : ∀ j, j ∉ w.A → w.q pu j = pos j := fun j hj => by
    simp [GW.q, hj, (S.still j hj).1]
  obtain ⟨rfl, rfl⟩ := gp_local_centre (w := w) (w.f i) (pos i)
    (B := Finset.univ.filter fun i => i ∉ w.A) (by convert h.cU) hq (fun j _ => (S.cap h j).1)
    (o' := o') (r' := r') (fun j hj => by
      have hj := (Finset.mem_filter.1 hj).2
      have h12 := h1 _ (hmem j) (hrole j hj)
      rw [hqU j hj]; exact h12)
  have hD := (S.decode h).2 T' h3
  have h0 : (0 : P) = loc (w.f i) (pos i - pos i) := by rw [sub_self, gp_loc_zero]
  have hqi : w.q pu i = pos i := by simp [GW.q, S.mem, S.me]
  have hT0 : T' 0 = loc (w.f i) (w.t i - pos i) := by
    have := hD i
    rw [hqi, ← h0] at this; exact this
  rw [hT0] at h10 h11
  have e1 := gp_global (w.f i) (pos i) w₁
  have e2 := gp_global (w.f i) (pos i) w₂
  have ey : pos i + glo (w.f i) y = w.o + l • (w.c i - w.o) := by
    rw [h4, h0, gp_loc_diff, ← plan_loc_add, glo_loc, S.me, add_sub_cancel]
  have eyy := gp_global (w.f i) (pos i) y
  set y' := pos i + glo (w.f i) y
  set z₁ := pos i + glo (w.f i) w₁
  set z₂ := pos i + glo (w.f i) w₂
  rw [← e1] at h6 h8 h9
  rw [← e2] at h7 h9 h10
  rw [← e1, ← e2, ← eyy] at h11
  rw [h0] at h8 h5
  simp only [gp_loc_dist, gp_loc_diff, gp_loc_inner] at h5 h6 h7 h8 h9 h10 h11
  rw [S.me] at h8
  have c1 : dist z₁ w.o = 3 * w.r := mul_left_cancel₀ hs.ne' (by linarith)
  have c2 : dist z₂ w.o = 9 * w.r := mul_left_cancel₀ hs.ne' (by linarith)
  have hmA : ∀ u, u ∉ w.A → pos u = pu u := fun u hu => (S.still u hu).1
  refine ⟨l, hl1, hl2, ey, fun j hj => ?_, z₁, ⟨c1, z₂, ⟨c2, ?_, fun u hu => ?_⟩, ?_, fun u hu => ?_⟩, ?_,
    fun u hu => ?_⟩
  · have h12 := h5 _ (hmem j) (fun h' => by
      dsimp only at h'
      exact S.ne j hj (sub_left_injective (gp_loc_inj _ h')))
    simp only [gp_loc_diff, gp_loc_inner, gp_loc_radial, S.proj h] at h12
    rw [S.me] at h12
    exact lt_of_mul_lt_mul_left (by linarith) hs2.le
  · exact le_of_mul_le_mul_left (by linarith) hs2
  · have := (h11 _ (hmem u) (hrole u hu)).2.2
    simp only [gp_loc_diff] at this
    rwa [hmA u hu] at this
  · exact le_of_mul_le_mul_left (by linarith) hs2
  · have := (h11 _ (hmem u) (hrole u hu)).2.1
    simp only [gp_loc_diff] at this
    rwa [hmA u hu] at this
  · exact le_of_mul_le_mul_left (by linarith) hs2
  · have := (h11 _ (hmem u) (hrole u hu)).1
    simp only [gp_loc_diff] at this
    rwa [hmA u hu] at this

/-- The inner product of two vectors given by their angles. -/
theorem gp_ip_dir (o : P) (a b s t : ℝ) :
    inner ℝ (o + a • dir s - o) (o + b • dir t - o) = a * b * Real.cos (s - t) := by
  rw [add_sub_cancel_left, add_sub_cancel_left, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dir, Real.cos_sub, dotProduct, Fin.sum_univ_two]
  simp
  ring

/-- Finitely many strict bounds leave room above `1`. -/
theorem gp_room (V : Finset (P × GCol)) (g : P × GCol → ℝ) (s : ℝ)
    (h : ∀ x ∈ V, x.1 ≠ 0 → g x < s) :
    ∃ L : ℝ, 1 < L ∧ L ≤ 3 / 2 ∧ ∀ l, 1 < l → l < L → ∀ x ∈ V, x.1 ≠ 0 → l * g x < s := by
  have h1 : ∀ᶠ l : ℝ in nhds 1, ∀ x ∈ V, x.1 ≠ 0 → l * g x < s := by
    refine (Finset.eventually_all V).2 fun x hx => ?_
    by_cases h0 : x.1 ≠ 0
    · have h2 : Filter.Tendsto (fun l : ℝ => l * g x) (nhds 1) (nhds (1 * g x)) :=
        (continuous_id.mul continuous_const).tendsto 1
      rw [one_mul] at h2
      filter_upwards [h2.eventually_lt_const (h x hx h0)] with l hl _ using hl
    · exact Filter.Eventually.of_forall fun l h2 => absurd h2 h0
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨min (1 + ε) (3 / 2), lt_min (by linarith) (by norm_num), min_le_right _ _,
    fun l hl hl2 => h2 ?_⟩
  rw [Real.dist_eq, abs_of_pos (by linarith)]
  linarith [min_le_left (1 + ε) (3 / 2)]

/-- **A loading robot of `A` finds a loading place.** -/
theorem SitA.complete {n : ℕ} {w : GW n} (h : w.Ok) {i : Fin n} {pos : Config n}
    {col : Fin n → GCol} {pu : Config n} (S : SitA w i pos col pu) :
    ∃ y, GoodA (lview (w.f i) pos col i) y := by
  classical
  obtain ⟨T', hT'⟩ := (S.decode h).1
  have hD := (S.decode h).2 T' hT'
  have hs := (w.f i).scale_pos
  have hr' := mul_pos hs h.hr
  have h0 : (0 : P) = loc (w.f i) (pos i - pos i) := by rw [sub_self, gp_loc_zero]
  have hqi : w.q pu i = pos i := by simp [GW.q, S.mem, S.me]
  have hT0 : dist (T' 0) (loc (w.f i) (w.o - pos i)) = 27 * ((w.f i).scale * w.r) := by
    have := hD i
    rw [hqi, ← h0] at this
    rw [this, gp_loc_dist, h.dist_t]; ring
  have hroom : ∀ x ∈ lview (w.f i) pos col i, x.1 ≠ 0 →
      inner ℝ (radial (loc (w.f i) (w.o - pos i)) ((w.f i).scale * w.r) x.1 -
        loc (w.f i) (w.o - pos i)) (0 - loc (w.f i) (w.o - pos i)) < ((w.f i).scale * w.r) ^ 2 := by
    intro x hx hx0
    obtain ⟨j, _, rfl⟩ := mem_lview.1 hx
    have hji : j ≠ i := fun hji => hx0 (by rw [hji, ← h0])
    dsimp only
    rw [gp_loc_radial, S.proj h, h0, gp_loc_diff, gp_loc_diff, gp_loc_inner, S.me, mul_pow]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    have := (S.cap h j).sep h.inj h.circ hji (Cap.self h.circ i)
    rwa [gp_ip_dist (h.circ i) (h.circ i), dist_self, zero_pow two_ne_zero, zero_div, sub_zero]
      at this
  have h0o : dist 0 (loc (w.f i) (w.o - pos i)) = (w.f i).scale * w.r := by
    rw [h0, gp_loc_dist, S.me, h.circ]
  have hUo : ∀ x ∈ lview (w.f i) pos col i, x.2.1 = false →
      dist x.1 (loc (w.f i) (w.o - pos i)) = (w.f i).scale * w.r := by
    intro x hx hx1
    obtain ⟨j, _, rfl⟩ := mem_lview.1 hx
    have hj : j ∉ w.A := fun hj => by rw [(S.role j).2 hj] at hx1; cases hx1
    rw [gp_loc_dist, (S.still j hj).1, (S.still j hj).2.1]
  set o' := loc (w.f i) (w.o - pos i)
  set r' := (w.f i).scale * w.r
  set V := lview (w.f i) pos col i
  obtain ⟨L, hL1, hL2, hL⟩ := gp_room V _ _ hroom
  obtain ⟨θ, hθ⟩ := exists_dir h0o
  obtain ⟨φ₀, hφ₀⟩ := exists_dir hT0
  obtain ⟨φ, hφ, hφ1, hφ2⟩ : ∃ φ, T' 0 = o' + (27 * r') • dir φ ∧ θ - Real.pi < φ ∧
      φ ≤ θ + Real.pi := by
    have h1 := toIocMod_mem_Ioc Real.two_pi_pos (θ - Real.pi) φ₀
    have h2 := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (θ - Real.pi) φ₀
    refine ⟨toIocMod Real.two_pi_pos (θ - Real.pi) φ₀, ?_, h1.1, by linarith [h1.2]⟩
    rw [hφ₀, ← plan_dir_add (toIocMod Real.two_pi_pos (θ - Real.pi) φ₀)
      (toIocDiv Real.two_pi_pos (θ - Real.pi) φ₀)]
    congr 3
    rw [zsmul_eq_mul] at h2
    linarith
  have hpi := Real.pi_lt_d2
  set d := φ - θ
  have hd1 : -3.15 < d := by change _ < φ - θ; linarith
  have hd2 : d < 3.15 := by change φ - θ < _; linarith
  let Q := (V.filter fun x => x.2.1 = false).image Prod.fst
  have hQ : ∀ x ∈ V, x.2.1 = false → x.1 ∈ Q := fun x hx hx1 =>
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hx, hx1⟩)
  obtain ⟨b, hb1, hb2, hb⟩ := memF_arc o' (9 * r') (θ + 0.65 * d) (θ + 0.65 * d + 0.04)
    (by positivity) (by linarith) Q (T' 0) ∅
  obtain ⟨a, ha1, ha2, ha⟩ := memF_arc o' (3 * r') (θ + 0.3 * d) (θ + 0.3 * d + 0.04)
    (by positivity) (by linarith) Q (o' + (9 * r') • dir b) ∅
  have hne : (0 : P) - o' ≠ 0 := by
    intro h'
    rw [dist_eq_norm, h', norm_zero] at h0o
    exact hr'.ne h0o
  obtain ⟨l, hl1, hl2, hl⟩ := memF_seg o' (0 - o') 1 L hne hL1 Q (o' + (3 * r') • dir a)
  have cosb : ∀ x : ℝ, -1.15 ≤ x → x ≤ 1.15 → 1 / 3 ≤ Real.cos x := fun x h1 h2 => by
    have := Real.one_sub_sq_div_two_le_cos (x := x)
    nlinarith
  have cosa : ∀ x : ℝ, -1 ≤ x → x ≤ 1 → 1 / 2 ≤ Real.cos x := fun x h1 h2 => by
    have := Real.one_sub_sq_div_two_le_cos (x := x)
    nlinarith
  have hr2 : 0 < r' ^ 2 := by positivity
  have i1 : inner ℝ (o' + (3 * r') • dir a - o') (0 - o') = 3 * r' * r' * Real.cos (a - θ) := by
    rw [← gp_ip_dir o' (3 * r') r' a θ, ← hθ]
  have i3 : inner ℝ (T' 0 - o') (o' + (9 * r') • dir b - o') =
      27 * r' * (9 * r') * Real.cos (φ - b) := by
    rw [← gp_ip_dir o' (27 * r') (9 * r') φ b, ← hφ]
  have j1 := cosa (a - θ) (by linarith) (by linarith)
  have j2 := cosb (b - a) (by linarith) (by linarith)
  have hφd : φ = θ + d := by change φ = θ + (φ - θ); ring
  have j3 := cosb (φ - b) (by rw [hφd]; linarith) (by rw [hφd]; linarith)
  have hl32 : l < 3 / 2 := lt_of_lt_of_le hl2 hL2
  refine ⟨o' + l • (0 - o'), o', r', T', l, o' + (3 * r') • dir a, o' + (9 * r') • dir b, hr', hUo,
    h0o, hT', hl1, hl32, rfl, hL l hl1 hl2, dist_dir _ (by positivity) _,
    dist_dir _ (by positivity) _, ?_, ?_, ?_, fun x hx hx1 => ⟨hl _ (hQ x hx hx1), ?_, ?_⟩⟩
  · rw [i1]; nlinarith
  · rw [gp_ip_dir]; nlinarith
  · rw [i3]; nlinarith
  · rw [ha _ (hQ x hx hx1)]
  · rw [hb _ (hQ x hx hx1)]

/-! ## The way of a robot -/

/-- Robot `i` at the level `k` is at `x` on its way to `y`. The robots of `U` are loaded at `pu`. -/
inductive GW.Way {n : ℕ} (w : GW n) (pu : Config n) (i : Fin n) : ℕ → P → P → Prop where
  | s0 {k : ℕ} (hk : k ≤ 1) : w.Way pu i k (w.c i) (w.c i)
  | a2 {x y : P} (hi : i ∈ w.A) (h : w.G2 pu i y) (hx : x ∈ segment ℝ (w.c i) y) : w.Way pu i 2 x y
  | a3 {x y : P} {l : ℝ} (hi : i ∈ w.A) (h : w.G4 pu i y) (l1 : 1 < l) (l2 : l < 3 / 2)
      (hl : l * w.r ^ 2 ≤ inner ℝ (y - w.o) (w.c i - w.o))
      (hx : x ∈ segment ℝ (w.o + l • (w.c i - w.o)) y) : w.Way pu i 3 x y
  | a4 {y : P} (hi : i ∈ w.A) (h : w.G4 pu i y) : w.Way pu i 4 y y
  | a5 {x y v : P} (hi : i ∈ w.A) (h : w.G6 pu i y) (hv : dist v w.o = 3 * w.r)
      (hvy : 9 * w.r ^ 2 ≤ inner ℝ (y - w.o) (v - w.o)) (hx : x ∈ segment ℝ v y) : w.Way pu i 5 x y
  | a6 {y : P} (hi : i ∈ w.A) (h : w.G6 pu i y) : w.Way pu i 6 y y
  | a7 {x v : P} (hi : i ∈ w.A) (hv : dist v w.o = 9 * w.r)
      (hvy : 81 * w.r ^ 2 ≤ inner ℝ (w.t i - w.o) (v - w.o)) (hx : x ∈ segment ℝ v (w.t i)) :
      w.Way pu i 7 x (w.t i)
  | u2 {x : P} (hi : i ∉ w.A) (h : w.GU i (pu i)) (hx : x ∈ segment ℝ (w.c i) (pu i)) :
      w.Way pu i 2 x (pu i)
  | u34 {k : ℕ} (hi : i ∉ w.A) (h : w.GU i (pu i)) (hk : k = 3 ∨ k = 4) : w.Way pu i k (pu i) (pu i)
  | u5 {x v : P} (hi : i ∉ w.A) (hv : dist v w.o = w.r) (hx : x ∈ segment ℝ v (w.t i)) :
      w.Way pu i 5 x (w.t i)
  | s8 {k : ℕ} (hk : 8 ≤ k) : w.Way pu i k (w.t i) (w.t i)

/-- A robot that advances stays on its way. -/
theorem GW.Way.seg {n : ℕ} {w : GW n} {pu : Config n} {i : Fin n} {k : ℕ} {x y q : P}
    (h : w.Way pu i k x y) (hq : q ∈ segment ℝ x y) : w.Way pu i k q y := by
  have key : ∀ v, x ∈ segment ℝ v y → q ∈ segment ℝ v y := fun v hv =>
    (convex_segment v y).segment_subset hv (right_mem_segment ℝ _ _) hq
  cases h with
  | s0 hk => rw [mem_segment_self_iff.1 hq]; exact .s0 hk
  | a2 hi h hx => exact .a2 hi h (key _ hx)
  | a3 hi h l1 l2 hl hx => exact .a3 hi h l1 l2 hl (key _ hx)
  | a4 hi h => rw [mem_segment_self_iff.1 hq]; exact .a4 hi h
  | a5 hi h hv hvy hx => exact .a5 hi h hv hvy (key _ hx)
  | a6 hi h => rw [mem_segment_self_iff.1 hq]; exact .a6 hi h
  | a7 hi hv hvy hx => exact .a7 hi hv hvy (key _ hx)
  | u2 hi h hx => exact .u2 hi h (key _ hx)
  | u34 hi h hk => rw [mem_segment_self_iff.1 hq]; exact .u34 hi h hk
  | u5 hi hv hx => exact .u5 hi hv (key _ hx)
  | s8 hk => rw [mem_segment_self_iff.1 hq]; exact .s8 hk

/-- A robot that arrives is on its way. -/
theorem GW.Way.done {n : ℕ} {w : GW n} {pu : Config n} {i : Fin n} {k : ℕ} {x y : P}
    (h : w.Way pu i k x y) : w.Way pu i k y y := h.seg (right_mem_segment ℝ _ _)

/-- The way depends on the loading place of the robot itself, or on all of them for `A`. -/
theorem GW.Way.change {n : ℕ} {w : GW n} {pu pu' : Config n} {i : Fin n} {k : ℕ} {x y : P}
    (h : w.Way pu i k x y) (hA : i ∈ w.A → k ≤ 1) (hU : pu' i = pu i) : w.Way pu' i k x y := by
  cases h with
  | s0 hk => exact .s0 hk
  | a2 hi | a3 hi | a4 hi | a5 hi | a6 hi | a7 hi => exact absurd (hA hi) (by omega)
  | u2 hi h hx => rw [← hU] at h hx ⊢; exact .u2 hi h hx
  | u34 hi h hk => rw [← hU] at h ⊢; exact .u34 hi h hk
  | u5 hi hv hx => exact .u5 hi hv hx
  | s8 hk => exact .s8 hk

/-- At the levels `0` and `1` a robot is at its start. -/
theorem GW.Way.low {n : ℕ} {w : GW n} {pu : Config n} {i : Fin n} {k : ℕ} {x y : P}
    (h : w.Way pu i k x y) (hk : k ≤ 1) : x = w.c i := by
  cases h <;> first | rfl | omega

/-- From the level `8` on a robot is at its slot. -/
theorem GW.Way.high {n : ℕ} {w : GW n} {pu : Config n} {i : Fin n} {k : ℕ} {x y : P}
    (h : w.Way pu i k x y) (hk : 8 ≤ k) : x = w.t i := by
  cases h <;> first | rfl | omega

/-- A robot of `U` at the level `3` or `4` is at its loading place. -/
theorem GW.Way.still {n : ℕ} {w : GW n} {pu : Config n} {i : Fin n} {k : ℕ} {x y : P}
    (h : w.Way pu i k x y) (hi : i ∉ w.A) (hk : 3 ≤ k) (hk' : k ≤ 4) :
    x = pu i ∧ w.GU i (pu i) := by
  cases h with
  | u34 _ h _ => exact ⟨rfl, h⟩
  | a3 h | a4 h => exact absurd h hi
  | _ => omega

/-- A robot of `U` up to the level `4` is in its cap. -/
theorem GW.Way.inCap {n : ℕ} {w : GW n} (hw : w.Ok) {pu : Config n} {i : Fin n} {k : ℕ} {x y : P}
    (h : w.Way pu i k x y) (hi : i ∉ w.A) (hk : k ≤ 4) :
    ∃ p, Cap w.c w.o w.r i p ∧ x ∈ segment ℝ (w.c i) p := by
  cases h with
  | s0 => exact ⟨_, Cap.self hw.circ i, left_mem_segment ℝ _ _⟩
  | u2 _ h hx => exact ⟨_, h.1, hx⟩
  | u34 _ h => exact ⟨_, h.1, right_mem_segment ℝ _ _⟩
  | a2 h | a3 h | a4 h => exact absurd h hi
  | _ => omega

/-- The product of a radial point. -/
theorem gp_ray_ip (o c v : P) (l : ℝ) :
    inner ℝ (o + l • (c - o) - o) v = l * inner ℝ (c - o) v := by
  rw [add_sub_cancel_left, inner_smul_left]; simp

/-- The square of the radius. -/
theorem GW.Ok.sq {n : ℕ} {w : GW n} (hw : w.Ok) (i : Fin n) :
    inner ℝ (w.c i - w.o) (w.c i - w.o) = w.r ^ 2 := by
  rw [gp_ip_dist (hw.circ i) (hw.circ i), dist_self]; ring

/-- A robot of `A` up to the level `2` is on its ray, off the half-planes of the others. -/
theorem GW.Way.ray {n : ℕ} {w : GW n} (hw : w.Ok) {pu : Config n} {i : Fin n} {k : ℕ} {x y : P}
    (h : w.Way pu i k x y) (hi : i ∈ w.A) (hk : k ≤ 2) (hcap : ∀ j, Cap w.c w.o w.r j (w.q pu j)) :
    ∃ μ : ℝ, 1 ≤ μ ∧ μ < 3 / 2 ∧ x - w.o = μ • (w.c i - w.o) ∧
      ∀ j, j ≠ i → μ * inner ℝ (w.q pu j - w.o) (w.c i - w.o) < w.r ^ 2 := by
  have h1 : ∀ j, j ≠ i → inner ℝ (w.q pu j - w.o) (w.c i - w.o) < w.r ^ 2 := fun j hj => by
    rw [← hw.sq i]; exact (hcap j).sep hw.inj hw.circ hj (Cap.self hw.circ i)
  cases h with
  | s0 => exact ⟨1, le_rfl, by norm_num, (one_smul _ _).symm, fun j hj => by
      rw [one_mul]; exact h1 j hj⟩
  | a2 _ h hx =>
    obtain ⟨l, l1, l2, rfl, h3, _⟩ := h
    obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hx
    refine ⟨α + β * l, by nlinarith, by nlinarith, ?_, fun j hj => ?_⟩
    · have : α = 1 - β := by linarith
      subst this; module
    · have e1 := h1 j hj
      have e2 := h3 j hj
      have : (α + β * l) * inner ℝ (w.q pu j - w.o) (w.c i - w.o) =
        α * inner ℝ (w.q pu j - w.o) (w.c i - w.o) +
          β * (l * inner ℝ (w.q pu j - w.o) (w.c i - w.o)) := by ring
      rw [this]
      rcases hα.eq_or_lt with h0 | h0
      · have : β = 1 := by linarith
        rw [← h0, this]; linarith
      · have h4 := mul_lt_mul_of_pos_left e1 h0
        have h5 := mul_le_mul_of_nonneg_left e2.le hβ
        have h6 : w.r ^ 2 = α * w.r ^ 2 + β * w.r ^ 2 := by rw [← add_mul, hαβ, one_mul]
        linarith
  | u2 h | u34 h => exact absurd hi h
  | _ => omega

/-- A robot of `A` up to the level `3` is in the half-plane outside its tangent. -/
theorem GW.Way.tan {n : ℕ} {w : GW n} (hw : w.Ok) {pu : Config n} {i : Fin n} {k : ℕ} {x y : P}
    (h : w.Way pu i k x y) (hi : i ∈ w.A) (hk : k ≤ 3) :
    w.r ^ 2 ≤ inner ℝ (x - w.o) (w.c i - w.o) := by
  have hr := hw.hr
  have hr2 : 0 < w.r ^ 2 := by positivity
  cases h with
  | s0 => exact (hw.sq i).ge
  | a2 _ h hx =>
    obtain ⟨l, l1, l2, rfl, _⟩ := h
    refine gp_seg_ge hx (hw.sq i).ge ?_
    rw [gp_ray_ip, hw.sq]; nlinarith
  | a3 _ h l1 l2 hl hx =>
    refine gp_seg_ge hx ?_ (by nlinarith)
    rw [gp_ray_ip, hw.sq]; nlinarith
  | u2 h | u34 h => exact absurd hi h
  | _ => omega

/-- From the level `4` on a robot of `A` is outside the circle of its first stop. -/
theorem GW.Way.out4 {n : ℕ} {w : GW n} (hw : w.Ok) {pu : Config n} {i : Fin n} {k : ℕ} {x y : P}
    (h : w.Way pu i k x y) (hi : i ∈ w.A) (hk : 4 ≤ k) :
    3 * w.r ≤ dist x w.o ∧ (6 ≤ k → 9 * w.r ≤ dist x w.o) := by
  have hr := hw.hr
  cases h with
  | a4 _ h => exact ⟨h.1.ge, fun h => by omega⟩
  | a5 _ h hv hvy hx =>
    refine ⟨gp_out (by positivity) hv ?_, fun h => by omega⟩
    refine gp_seg_ge hx ?_ (by linarith)
    rw [gp_ip_dist hv hv, dist_self]; linarith
  | a6 _ h => rw [h.1]; exact ⟨by linarith, fun _ => le_rfl⟩
  | a7 _ hv hvy hx =>
    have : 9 * w.r ≤ dist x w.o := by
      refine gp_out (by positivity) hv ?_
      refine gp_seg_ge hx ?_ (by linarith)
      rw [gp_ip_dist hv hv, dist_self]; linarith
    exact ⟨by linarith, fun _ => this⟩
  | s8 => rw [hw.dist_t]; exact ⟨by linarith, fun _ => by linarith⟩
  | u34 h | u5 h => exact absurd hi h
  | _ => omega

/-- A robot of `A` is not inside the circle. -/
theorem GW.Way.outA {n : ℕ} {w : GW n} (hw : w.Ok) {pu : Config n} {i : Fin n} {k : ℕ} {x y : P}
    (h : w.Way pu i k x y) (hi : i ∈ w.A) : w.r ≤ dist x w.o := by
  have hr := hw.hr
  rcases Nat.lt_or_ge k 4 with hk | hk
  · exact gp_out hr (hw.circ i) (h.tan hw hi (by omega))
  · have := (h.out4 hw hi hk).1; linarith

/-- A robot is inside the circle of the slots or at its slot. -/
theorem GW.Way.inside {n : ℕ} {w : GW n} (hw : w.Ok) {pu : Config n} {i : Fin n} {k : ℕ} {x y : P}
    (h : w.Way pu i k x y) : dist x w.o < 27 * w.r ∨ x = w.t i := by
  have hr := hw.hr
  have key : ∀ v, dist v w.o < 27 * w.r → x ∈ segment ℝ v (w.t i) →
      dist x w.o < 27 * w.r ∨ x = w.t i := by
    intro v hv hx
    rw [← insert_endpoints_openSegment] at hx
    rcases hx with rfl | rfl | hx
    · exact Or.inl hv
    · exact Or.inr rfl
    · refine Or.inl (gp_open_dist hx ?_ hv.le (hw.dist_t i).le)
      rintro rfl
      rw [hw.dist_t] at hv; exact lt_irrefl _ hv
  have hray : ∀ l : ℝ, 1 < l → l < 3 / 2 → dist (w.o + l • (w.c i - w.o)) w.o ≤ 3 / 2 * w.r := by
    intro l l1 l2
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm, hw.circ, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    nlinarith
  cases h with
  | s0 => exact Or.inl (by rw [hw.circ]; linarith)
  | a2 _ h hx =>
    obtain ⟨l, l1, l2, rfl, _⟩ := h
    refine Or.inl (lt_of_le_of_lt (gp_seg_dist (s := 3 / 2 * w.r) hx ?_ (hray l l1 l2)) (by linarith))
    rw [hw.circ]; linarith
  | a3 _ h l1 l2 _ hx =>
    refine Or.inl (lt_of_le_of_lt (gp_seg_dist (s := 3 * w.r) hx ?_ h.1.le) (by linarith))
    have := hray _ l1 l2
    linarith
  | a4 _ h => exact Or.inl (by rw [h.1]; linarith)
  | a5 _ h hv _ hx =>
    exact Or.inl (lt_of_le_of_lt (gp_seg_dist (s := 9 * w.r) hx (by rw [hv]; linarith) h.1.le)
      (by linarith))
  | a6 _ h => exact Or.inl (by rw [h.1]; linarith)
  | a7 _ hv _ hx => exact key _ (by rw [hv]; linarith) hx
  | u2 _ h hx =>
    exact Or.inl (lt_of_le_of_lt (gp_seg_dist (s := w.r) hx (hw.circ i).le h.1.1.le) (by linarith))
  | u34 _ h => exact Or.inl (by rw [h.1.1]; linarith)
  | u5 _ hv hx => exact key _ (by rw [hv]; linarith) hx
  | s8 => exact Or.inr rfl

/-! ## What has happened before a level -/

/-- The levels the other robots have reached when robot `i` goes to the level `k`. -/
structure GW.Req {n : ℕ} (w : GW n) (pu : Config n) (L : Fin n → ℕ) (i : Fin n) (k : ℕ) : Prop where
  r2 : 2 ≤ k → ∀ j, 1 ≤ L j
  a2 : i ∈ w.A → 2 ≤ k → ∀ u, u ∉ w.A → 3 ≤ L u
  a3 : i ∈ w.A → 3 ≤ k → ∀ a ∈ w.A, 2 ≤ L a
  u4 : i ∉ w.A → 4 ≤ k → (∀ u, u ∉ w.A → 3 ≤ L u) ∧ (∀ a ∈ w.A, 2 ≤ L a) ∧
    ∀ a ∈ w.A, 8 ≤ L a ∨ ∃ u, u ∉ w.A ∧ u ≠ i ∧ pu u ∈ openSegment ℝ (pu i) (w.t a)
  u5 : i ∉ w.A → 5 ≤ k → (∀ a ∈ w.A, 8 ≤ L a) ∧ ∀ u, u ∉ w.A → 4 ≤ L u
  r9 : 9 ≤ k → ∀ j, 8 ≤ L j

/-- Later levels of the others are enough, and earlier levels of the robot need less. -/
theorem GW.Req.mono {n : ℕ} {w : GW n} {pu : Config n} {L L' : Fin n → ℕ} {i : Fin n} {k k' : ℕ}
    (h : w.Req pu L i k) (hL : ∀ j, L j ≤ L' j) (hk : k' ≤ k) : w.Req pu L' i k' where
  r2 h1 j := (h.r2 (h1.trans hk) j).trans (hL j)
  a2 h0 h1 u hu := (h.a2 h0 (h1.trans hk) u hu).trans (hL u)
  a3 h0 h1 u hu := (h.a3 h0 (h1.trans hk) u hu).trans (hL u)
  u4 h0 h1 := by
    obtain ⟨h2, h3, h4⟩ := h.u4 h0 (h1.trans hk)
    exact ⟨fun u hu => (h2 u hu).trans (hL u), fun u hu => (h3 u hu).trans (hL u), fun a ha =>
      (h4 a ha).imp_left fun h => h.trans (hL a)⟩
  u5 h0 h1 := by
    obtain ⟨h2, h3⟩ := h.u5 h0 (h1.trans hk)
    exact ⟨fun u hu => (h2 u hu).trans (hL u), fun u hu => (h3 u hu).trans (hL u)⟩
  r9 h1 j := (h.r9 (h1.trans hk) j).trans (hL j)

/-- Between the hops nothing new is asked. -/
theorem GW.Req.next {n : ℕ} {w : GW n} {pu : Config n} {L : Fin n → ℕ} {i : Fin n} {k k' : ℕ}
    (h : w.Req pu L i k) (hA : i ∈ w.A → 3 ≤ k) (hU : i ∉ w.A → 5 ≤ k) (hk' : k' < 9) :
    w.Req pu L i k' where
  r2 _ := h.r2 (by by_cases hi : i ∈ w.A <;> [have := hA hi; have := hU hi] <;> omega)
  a2 h0 _ := h.a2 h0 (by have := hA h0; omega)
  a3 h0 _ := h.a3 h0 (hA h0)
  u4 h0 _ := h.u4 h0 (by have := hU h0; omega)
  u5 h0 _ := h.u5 h0 (hU h0)
  r9 h1 := by omega

/-- The group shown by a colour. -/
def GW.Role {n : ℕ} (w : GW n) (i : Fin n) (x : GCol) : Prop :=
  (1 ≤ lv x → lv x ≤ 8 → (x.1 = true ↔ i ∈ w.A)) ∧ (lv x = 0 ∨ lv x = 9 → x.1 = true)

/-- The facts on the robots that a view can use. -/
structure GW.Snap {n : ℕ} (w : GW n) (pu : Config n) (pos : Config n) (col : Fin n → GCol) :
    Prop where
  role : ∀ j, w.Role j (col j)
  way : ∀ j, ∃ y, w.Way pu j (lv (col j)) (pos j) y
  req : ∀ j, w.Req pu (fun j => lv (col j)) j (lv (col j))

/-- What a *Look* of robot `i` gives: the new level is allowed, and it is at least `nx` if `cond`. -/
def GW.LR {n : ℕ} (w : GW n) (pu : Config n) (pos : Config n) (col : Fin n → GCol) (i : Fin n)
    (nx : ℕ) (cond : Prop) : Prop :=
  ∃ (x : GCol) (v : P) (pu' : Config n), gRule (col i) (lview (w.f i) pos col i) = (x, v) ∧
    (pu' = pu ∨ lv (col i) = 1 ∧ i ∉ w.A ∧ ∀ j, j ≠ i → pu' j = pu j) ∧ w.Role i x ∧
    lv (col i) ≤ lv x ∧ w.Way pu' i (lv x) (pos i) (pos i + glo (w.f i) v) ∧
    w.Req pu' (fun j => lv (col j)) i (lv x) ∧ (cond → nx ≤ lv x)

/-! ## Reading the facts of a snapshot -/

/-- A colour is its group and its level. -/
theorem col_eq {x : GCol} {b : Bool} {k : Fin 10} (h : x.1 = b) (h' : lv x = k) : x = (b, k) :=
  Prod.ext h (Fin.ext h')

/-- The levels end at `9`. -/
theorem lv_le (x : GCol) : lv x ≤ 9 := by unfold lv; omega

/-- A robot that shows the group `U` is in `U`. -/
theorem GW.Role.ofFalse {n : ℕ} {w : GW n} {j : Fin n} {x : GCol} (h : w.Role j x)
    (hx : x.1 = false) : j ∉ w.A ∧ 1 ≤ lv x ∧ lv x ≤ 8 := by
  have h1 : ¬ (lv x = 0 ∨ lv x = 9) := fun h0 => by rw [h.2 h0] at hx; cases hx
  have h2 := lv_le x
  have h3 : 1 ≤ lv x := by omega
  have h4 : lv x ≤ 8 := by omega
  exact ⟨fun hj => absurd ((h.1 h3 h4).2 hj) (by simp [hx]), h3, h4⟩

/-- A robot of `U` shows it between the levels `1` and `8`. -/
theorem GW.Role.isFalse {n : ℕ} {w : GW n} {j : Fin n} {x : GCol} (h : w.Role j x)
    (hj : j ∉ w.A) (h1 : 1 ≤ lv x) (h2 : lv x ≤ 8) : x.1 = false :=
  Bool.eq_false_iff.2 fun h0 => hj ((h.1 h1 h2).1 h0)

/-- The rule of a robot of `A`. -/
theorem gRule_A {n : ℕ} {w : GW n} {i : Fin n} {x : GCol} (h : w.Role i x) (hi : i ∈ w.A)
    (h1 : 1 ≤ lv x) (h2 : lv x ≤ 8) (V : Finset (P × GCol)) : gRule x V = ruleA (lv x) V := by
  rw [gRule, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ((h.1 h1 h2).2 hi)]

/-- The rule of a robot of `U`. -/
theorem gRule_U {n : ℕ} {w : GW n} {i : Fin n} {x : GCol} (h : w.Role i x) (hi : i ∉ w.A)
    (h1 : 1 ≤ lv x) (h2 : lv x ≤ 8) (V : Finset (P × GCol)) : gRule x V = ruleU (lv x) V := by
  rw [gRule, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by rw [h.isFalse hi h1 h2]; decide)]

/-- The robot stays. -/
theorem GW.LR.stay {n : ℕ} {w : GW n} {pu pos : Config n} {col : Fin n → GCol} {i : Fin n}
    (S : w.Snap pu pos col) (hw : w.Way pu i (lv (col i)) (pos i) (pos i)) {nx : ℕ} {cond : Prop}
    (h : gRule (col i) (lview (w.f i) pos col i) = (col i, 0)) (hc : ¬ cond) :
    w.LR pu pos col i nx cond :=
  ⟨col i, 0, pu, h, Or.inl rfl, S.role i, le_rfl, by rwa [glo_zero, add_zero], S.req i,
    fun h => absurd h hc⟩

/-- The robot goes on. -/
theorem GW.LR.go {n : ℕ} {w : GW n} {pu pos : Config n} {col : Fin n → GCol} {i : Fin n}
    {nx : ℕ} {cond : Prop} {x : GCol} {v z : P}
    (h : gRule (col i) (lview (w.f i) pos col i) = (x, v)) (hr : w.Role i x)
    (hl : lv (col i) ≤ lv x) (hz : pos i + glo (w.f i) v = z) (hy : w.Way pu i (lv x) (pos i) z)
    (hq : w.Req pu (fun j => lv (col j)) i (lv x)) (hn : nx ≤ lv x) : w.LR pu pos col i nx cond :=
  ⟨x, v, pu, h, Or.inl rfl, hr, hl, by rwa [hz], hq, fun _ => hn⟩

/-- The local vector to a point leads to the point. -/
theorem gp_reach (f : Frame) (p z : P) : p + glo f (loc f (z - p)) = z := by
  rw [glo_loc, add_sub_cancel]

/-- The group of a new colour. -/
theorem role_mk {n : ℕ} {w : GW n} {i : Fin n} {b : Bool} {k : Fin 10} (h1 : 1 ≤ (k : ℕ))
    (h2 : (k : ℕ) ≤ 8) (h : b = true ↔ i ∈ w.A) : w.Role i (b, k) :=
  ⟨fun _ _ => h, fun h3 => by change (k : ℕ) = 0 ∨ (k : ℕ) = 9 at h3; omega⟩

/-! ## Level 0 -/

/-- A robot at the level `0` sees the start and shows its group. -/
theorem look0 {n : ℕ} {w : GW n} (hw : w.Ok) {pu pos : Config n} {col : Fin n → GCol} {i : Fin n}
    (S : w.Snap pu pos col) (hi : lv (col i) = 0) : w.LR pu pos col i 1 True := by
  classical
  have hL : ∀ j, lv (col j) ≤ 1 := fun j => by
    by_contra h
    have := (S.req j).r2 (by omega) i
    omega
  have hpos : pos = w.c := funext fun j => by
    obtain ⟨y, hy⟩ := S.way j
    exact hy.low (hL j)
  have hsee : ∀ j, SeesOpaque pos i j := fun j => by
    rw [hpos]
    exact gp_caps_see hw.inj hw.circ (Cap.self hw.circ) (fun j => left_mem_segment ℝ _ _) i j
  have hV : (lview (w.f i) pos col i).image Prod.fst =
      Finset.univ.image fun j => loc (w.f i) (w.c j - w.c i) := by
    ext x
    simp only [Finset.mem_image, mem_lview, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨j, _, rfl⟩, rfl⟩
      exact ⟨j, by rw [hpos]⟩
    · rintro ⟨j, rfl⟩
      exact ⟨_, ⟨j, Or.inr (hsee j), rfl⟩, by rw [hpos]⟩
  have hrole := hw.role i (w.f i) (w.c i)
  rw [sub_self, gp_loc_zero] at hrole
  refine GW.LR.go (x := (decide (0 ∉ sel ((lview (w.f i) pos col i).image Prod.fst)), 1)) (v := 0)
    (z := pos i) ?_ (role_mk (by decide) (by decide) ?_) (by rw [hi]; exact Nat.zero_le _)
    (by rw [glo_zero, add_zero]) ?_ ?_ le_rfl
  · rw [gRule, ite_eq_left hi]
  · rw [decide_eq_true_iff, hV]; exact hrole.symm
  · rw [hpos]; exact .s0 le_rfl
  · change w.Req pu _ i 1
    exact ⟨fun h => absurd h (by decide), fun _ h => absurd h (by decide),
      fun _ h => absurd h (by decide), fun _ h => absurd h (by decide),
      fun _ h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-! ## Loading -/

/-- The levels while a robot of `U` is at the level `1`, and the caps. -/
theorem sitU_caps {n : ℕ} {w : GW n} (hw : w.Ok) {pu pos : Config n} {col : Fin n → GCol}
    (S : w.Snap pu pos col) (hA : ∀ a ∈ w.A, lv (col a) ≤ 1)
    (hU : ∀ u, u ∉ w.A → lv (col u) ≤ 4) :
    ∃ p : Config n, (∀ j, Cap w.c w.o w.r j (p j)) ∧ (∀ j, pos j ∈ segment ℝ (w.c j) (p j)) ∧
      ∀ j ∈ w.A, pos j = w.c j := by
  have h : ∀ j, ∃ p, Cap w.c w.o w.r j p ∧ pos j ∈ segment ℝ (w.c j) p := fun j => by
    obtain ⟨y, hy⟩ := S.way j
    by_cases hj : j ∈ w.A
    · exact ⟨_, Cap.self hw.circ j, by rw [hy.low (hA j hj)]; exact left_mem_segment ℝ _ _⟩
    · exact hy.inCap hw hj (hU j hj)
  choose p h1 h2 using h
  exact ⟨p, h1, h2, fun j hj => (S.way j).choose_spec.low (hA j hj)⟩

/-- When every robot shows its group, the colours tell the group. -/
theorem role_all {n : ℕ} {w : GW n} {pu pos : Config n} {col : Fin n → GCol}
    (S : w.Snap pu pos col) (h : ∀ j, 1 ≤ lv (col j)) (h' : ∀ j, lv (col j) ≤ 8) (j : Fin n) :
    (col j).1 = true ↔ j ∈ w.A := (S.role j).1 (h j) (h' j)

/-- A robot of `U` at the level `1` loads when every robot shows its group. -/
theorem lookU1 {n : ℕ} {w : GW n} (hw : w.Ok) {pu pos : Config n} {col : Fin n → GCol} {i : Fin n}
    (S : w.Snap pu pos col) (hA : i ∉ w.A) (hi : lv (col i) = 1) :
    w.LR pu pos col i 2 (∀ j, 1 ≤ lv (col j)) := by
  classical
  have hr := S.role i
  have hLA : ∀ a ∈ w.A, lv (col a) ≤ 1 := fun a ha => by
    by_contra h
    have := (S.req a).a2 ha (by omega) i hA
    omega
  have hLU : ∀ u, u ∉ w.A → lv (col u) ≤ 3 := fun u hu => by
    by_contra h
    have := ((S.req u).u4 hu (by omega)).1 i hA
    omega
  obtain ⟨p, h1, h2, h3⟩ := sitU_caps hw S hLA (fun u hu => (hLU u hu).trans (by norm_num))
  have hme : pos i = w.c i := (S.way i).choose_spec.low hi.le
  have hR := gRule_U hr hA hi.ge (by omega) (lview (w.f i) pos col i)
  rw [hi, ruleU, ite_eq_left rfl] at hR
  by_cases hall : ∀ j, 1 ≤ lv (col j)
  · have T : SitU w i pos col p := ⟨hme, h1, h2, h3, role_all S hall fun j => by
      by_cases hj : j ∈ w.A
      · have := hLA j hj; omega
      · have := hLU j hj; omega⟩
    have hex := T.complete hw
    rw [ite_eq_left ⟨fun x hx => by obtain ⟨j, _, rfl⟩ := mem_lview.1 hx; exact hall j, hex⟩] at hR
    have hG := T.sound hw (Classical.epsilon_spec hex)
    refine ⟨_, _, Function.update pu i (pos i + glo (w.f i)
        (Classical.epsilon (GoodU (lview (w.f i) pos col i)))), hR, Or.inr ⟨hi, hA, fun j hj =>
      Function.update_of_ne hj _ _⟩, role_mk (by decide) (by decide) (by simp [hA]),
      by rw [hi]; decide, ?_, ?_, fun _ => le_rfl⟩
    · have h4 := GW.Way.u2 (w := w) (pu := Function.update pu i (pos i + glo (w.f i)
        (Classical.epsilon (GoodU (lview (w.f i) pos col i))))) (x := pos i) hA
        (by rw [Function.update_self]; exact hG) (by rw [hme]; exact left_mem_segment ℝ _ _)
      rw [Function.update_self] at h4
      exact h4
    · exact ⟨fun _ => hall, fun h => absurd h hA, fun h => absurd h hA,
        fun _ h => absurd h (by decide), fun _ h => absurd h (by decide),
        fun h => absurd h (by decide)⟩
  · refine GW.LR.stay S (hme ▸ .s0 hi.le) ?_ hall
    rw [hR, ite_eq_right, col_eq (hr.isFalse hA hi.ge (by omega)) (k := 1) hi]
    rintro ⟨h4, _⟩
    exact hall fun j => h4 _ (mem_lview.2
      ⟨j, Or.inr (gp_caps_see hw.inj hw.circ h1 h2 i j), rfl⟩)

/-- The facts while `U` is loaded and still. -/
structure Still {n : ℕ} (w : GW n) (pu pos : Config n) (col : Fin n → GCol) : Prop where
  lev : ∀ u, u ∉ w.A → 3 ≤ lv (col u) ∧ lv (col u) ≤ 4
  at' : ∀ u, u ∉ w.A → pos u = pu u ∧ w.GU u (pu u)

/-- From the levels to the facts. -/
theorem GW.Snap.stillOf {n : ℕ} {w : GW n} {pu pos : Config n} {col : Fin n → GCol}
    (S : w.Snap pu pos col) (h : ∀ u, u ∉ w.A → 3 ≤ lv (col u) ∧ lv (col u) ≤ 4) :
    Still w pu pos col := ⟨h, fun u hu => by
  obtain ⟨y, hy⟩ := S.way u
  exact hy.still hu (h u hu).1 (h u hu).2⟩

/-- `U` is still while a robot of `A` is between the levels `2` and `7`. -/
theorem GW.Snap.stillA {n : ℕ} {w : GW n} {pu pos : Config n} {col : Fin n → GCol}
    (S : w.Snap pu pos col) {i : Fin n} (hi : i ∈ w.A) (h2 : 2 ≤ lv (col i))
    (h7 : lv (col i) ≤ 7) : Still w pu pos col := S.stillOf fun u hu => by
  refine ⟨(S.req i).a2 hi h2 u hu, ?_⟩
  by_contra h
  have := ((S.req u).u5 hu (by omega)).1 i hi
  omega

/-- The points on the circle are in their caps. -/
theorem Still.cap {n : ℕ} {w : GW n} (hw : w.Ok) {pu pos : Config n} {col : Fin n → GCol}
    (T : Still w pu pos col) (j : Fin n) : Cap w.c w.o w.r j (w.q pu j) := by
  unfold GW.q
  split_ifs with hj
  · exact Cap.self hw.circ j
  · exact (T.at' j hj).2.1

/-- A near robot (of `U`, or of `A` up to the level `2`) is off the half-planes of the others. -/
theorem Still.near {n : ℕ} {w : GW n} (hw : w.Ok) {pu pos : Config n} {col : Fin n → GCol}
    (S : w.Snap pu pos col) (T : Still w pu pos col) {m l : Fin n} (hm : m ∈ w.A → lv (col m) ≤ 2)
    (hml : m ≠ l) : inner ℝ (pos m - w.o) (w.q pu l - w.o) < w.r ^ 2 ∧
      dist (pos m) w.o ≤ 3 / 2 * w.r := by
  have hr := hw.hr
  by_cases h : m ∈ w.A
  · obtain ⟨y, hy⟩ := S.way m
    obtain ⟨μ, h1, h2, h3, h4⟩ := hy.ray hw h (hm h) (T.cap hw)
    refine ⟨?_, ?_⟩
    · rw [h3, inner_smul_left, real_inner_comm]
      simpa using h4 l hml.symm
    · rw [dist_eq_norm, h3, norm_smul, ← dist_eq_norm, hw.circ, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      nlinarith
  · obtain ⟨h1, h2⟩ := T.at' m h
    rw [h1]
    have h3 := T.cap hw m
    have h4 := T.cap hw l
    have h5 : w.q pu m = pu m := by simp [GW.q, h]
    rw [h5] at h3
    refine ⟨?_, by rw [h3.1]; linarith⟩
    rw [gp_ip_dist h3.1 h4.1]
    have := dist_pos.2 (h3.ne hw.inj hw.circ hml h4)
    nlinarith

/-- A robot of `U`, or of `A` up to the level `3`, is in its half-plane. -/
theorem Still.own {n : ℕ} {w : GW n} (hw : w.Ok) {pu pos : Config n} {col : Fin n → GCol}
    (S : w.Snap pu pos col) (T : Still w pu pos col) {l : Fin n} (hl : l ∈ w.A → lv (col l) ≤ 3) :
    w.r ^ 2 ≤ inner ℝ (pos l - w.o) (w.q pu l - w.o) := by
  by_cases h : l ∈ w.A
  · obtain ⟨y, hy⟩ := S.way l
    have : w.q pu l = w.c l := by simp [GW.q, h]
    rw [this]; exact hy.tan hw h (hl h)
  · obtain ⟨h1, h2⟩ := T.at' l h
    have : w.q pu l = pu l := by simp [GW.q, h]
    rw [this, h1, gp_ip_dist h2.1.1 h2.1.1, dist_self]; linarith

/-- **Near robots see each other**, whatever the flying robots do. -/
theorem Still.see {n : ℕ} {w : GW n} (hw : w.Ok) {pu pos : Config n} {col : Fin n → GCol}
    (S : w.Snap pu pos col) (T : Still w pu pos col) {i j : Fin n}
    (hi : i ∈ w.A → lv (col i) ≤ 2) (hj : j ∈ w.A → lv (col j) ≤ 2) : SeesOpaque pos i j := by
  have hr := hw.hr
  intro l hli hlj
  by_cases hl : l ∈ w.A → lv (col l) ≤ 3
  · exact gp_not_between (T.own hw S hl) (T.near hw S hi hli.symm).1 (T.near hw S hj hlj.symm).1
  · push Not at hl
    intro h
    obtain ⟨y, hy⟩ := S.way l
    have h1 := (hy.out4 hw hl.1 (by omega)).1
    have h2 := gp_seg_dist (openSegment_subset_segment ℝ _ _ h) (T.near hw S hi hli.symm).2
      (T.near hw S hj hlj.symm).2
    linarith

/-- A robot of `A` at the level `1` loads when `U` is loaded and every robot shows its group. -/
theorem lookA1 {n : ℕ} {w : GW n} (hw : w.Ok) {pu pos : Config n} {col : Fin n → GCol} {i : Fin n}
    (S : w.Snap pu pos col) (hA : i ∈ w.A) (hi : lv (col i) = 1) :
    w.LR pu pos col i 2 ((∀ j, 1 ≤ lv (col j)) ∧ ∀ u, u ∉ w.A → 3 ≤ lv (col u)) := by
  classical
  have hr := S.role i
  have hLA : ∀ a ∈ w.A, lv (col a) ≤ 2 := fun a ha => by
    by_contra h
    have := (S.req a).a3 ha (by omega) i hA
    omega
  have hLU : ∀ u, u ∉ w.A → lv (col u) ≤ 3 := fun u hu => by
    by_contra h
    have := ((S.req u).u4 hu (by omega)).2.1 i hA
    omega
  have hme : pos i = w.c i := (S.way i).choose_spec.low hi.le
  have hR := gRule_A hr hA hi.ge (by omega) (lview (w.f i) pos col i)
  rw [hi, ruleA, ite_eq_left rfl] at hR
  have stay : (∃ j, SeesOpaque pos i j ∧ ¬ (1 ≤ lv (col j) ∧ ((col j).1 = false → 3 ≤ lv (col j)))) →
      w.LR pu pos col i 2 ((∀ j, 1 ≤ lv (col j)) ∧ ∀ u, u ∉ w.A → 3 ≤ lv (col u)) := by
    rintro ⟨j, h1, h2⟩
    refine GW.LR.stay S (hme ▸ .s0 hi.le) ?_ ?_
    · rw [hR, ite_eq_right, col_eq ((hr.1 hi.ge (by omega)).2 hA) (k := 1) hi]
      rintro ⟨h4, _⟩
      exact h2 (h4 _ (mem_lview.2 ⟨j, Or.inr h1, rfl⟩))
    · rintro ⟨h3, h4⟩
      exact h2 ⟨h3 j, fun h => h4 j ((S.role j).ofFalse h).1⟩
  by_cases hU : ∀ u, u ∉ w.A → 3 ≤ lv (col u)
  · have T := S.stillOf fun u hu => ⟨hU u hu, (hLU u hu).trans (by norm_num)⟩
    have hsee : ∀ j, SeesOpaque pos i j := fun j => T.see hw S (fun _ => by omega) (hLA j)
    by_cases hall : ∀ j, 1 ≤ lv (col j)
    · have hrole := role_all S hall fun j => by
        by_cases hj : j ∈ w.A
        · have := hLA j hj; omega
        · have := hLU j hj; omega
      have Z : SitA w i pos col pu := {
        me := hme
        mem := hA
        still := fun j hj => ⟨(T.at' j hj).1, (T.at' j hj).2.1⟩
        ray := fun j hj => by
          obtain ⟨y, hy⟩ := S.way j
          obtain ⟨μ, h1, _, h3, _⟩ := hy.ray hw hj (hLA j hj) (T.cap hw)
          exact ⟨μ, by linarith, h3⟩
        see := fun j => Or.inr (hsee j)
        ne := fun j hj h => by
          have h1 := (T.near hw S (m := i) (l := j) (fun _ => by omega) hj.symm).1
          have h2 := T.own hw S (l := j) (fun hj' => (hLA j hj').trans (by norm_num))
          rw [h] at h2; linarith
        role := hrole }
      have hex := Z.complete hw
      rw [ite_eq_left ⟨fun x hx => by
        obtain ⟨j, _, rfl⟩ := mem_lview.1 hx
        exact ⟨hall j, fun h => hU j ((S.role j).ofFalse h).1⟩, hex⟩] at hR
      have hG := Z.sound hw (Classical.epsilon_spec hex)
      refine GW.LR.go hR (role_mk (by decide) (by decide) (by simp [hA])) (by rw [hi]; decide) rfl
        (.a2 hA hG (by rw [hme]; exact left_mem_segment ℝ _ _)) ?_ le_rfl
      exact ⟨fun _ => hall, fun _ _ => hU, fun _ h => absurd h (by decide),
        fun h => absurd hA h, fun h => absurd hA h, fun h => absurd h (by decide)⟩
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      exact stay ⟨j, hsee j, fun h => by omega⟩
  · push Not at hU
    obtain ⟨u, hu, hu3⟩ := hU
    obtain ⟨p, h1, h2, _⟩ := sitU_caps hw S (fun a ha => by
      by_contra h
      have := (S.req a).a2 ha (by omega) u hu
      omega) (fun u hu => (hLU u hu).trans (by norm_num))
    refine stay ⟨u, gp_caps_see hw.inj hw.circ h1 h2 i u, fun h => ?_⟩
    have := h.2 ((S.role u).isFalse hu h.1 (by omega))
    omega

/-! ## The flights of `A` -/

/-- A visible robot of `U` in the view. -/
theorem lmU_spec {n : ℕ} {w : GW n} {pu pos : Config n} {col : Fin n → GCol} {i : Fin n}
    (S : w.Snap pu pos col) (T : Still w pu pos col)
    (h : ∃ v ∈ lview (w.f i) pos col i, v.2.1 = false) :
    ∃ u, u ∉ w.A ∧ lmU (lview (w.f i) pos col i) = loc (w.f i) (pu u - pos i) := by
  have h1 := Classical.epsilon_spec h
  obtain ⟨u, _, hu⟩ := mem_lview.1 h1.1
  have h2 : (col u).1 = false := by have := h1.2; rw [← hu] at this; exact this
  have hu' := ((S.role u).ofFalse h2).1
  exact ⟨u, hu', by rw [lmU, ← hu, (T.at' u hu').1]⟩

/-- A robot that remembers `z` goes to `z`. -/
theorem lmU_go {n : ℕ} {w : GW n} {pu pos : Config n} {col : Fin n → GCol} {i : Fin n}
    (S : w.Snap pu pos col) (T : Still w pu pos col)
    (h : ∃ v ∈ lview (w.f i) pos col i, v.2.1 = false) {z : P} (hz : w.MA pu i (pos i) z) :
    pos i + glo (w.f i) (memF (lmU (lview (w.f i) pos col i))).1 = z := by
  obtain ⟨u, hu, h1⟩ := lmU_spec S T h
  rw [h1, hz u hu, gp_reach]

/-- There is a robot of `U`. -/
theorem GW.Ok.exU {n : ℕ} {w : GW n} (hw : w.Ok) : ∃ u, u ∉ w.A := by
  classical
  have := hw.cU
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (by omega :
    0 < (Finset.univ.filter fun i => i ∉ w.A).card)
  exact ⟨u, (Finset.mem_filter.1 hu).2⟩

/-- A loaded robot of `A` takes off when all of `A` is loaded. -/
theorem lookA2 {n : ℕ} {w : GW n} (hw : w.Ok) {pu pos : Config n} {col : Fin n → GCol} {i : Fin n}
    (S : w.Snap pu pos col) (hA : i ∈ w.A) (hi : lv (col i) = 2)
    (hy : w.Way pu i (lv (col i)) (pos i) (pos i)) :
    w.LR pu pos col i 3 (∀ a ∈ w.A, 2 ≤ lv (col a)) := by
  classical
  have hr := S.role i
  have T := S.stillA hA hi.ge (by omega)
  have hR := gRule_A hr hA (by omega) (by omega) (lview (w.f i) pos col i)
  rw [hi, ruleA, ite_eq_right (by decide), ite_eq_left rfl] at hR
  have hsee : ∀ j, (j ∈ w.A → lv (col j) ≤ 2) → SeesOpaque pos i j := fun j hj =>
    T.see hw S (fun _ => by omega) hj
  have hcol := col_eq ((hr.1 (by omega) (by omega)).2 hA) (k := 2) hi
  by_cases hall : ∀ a ∈ w.A, 2 ≤ lv (col a)
  · obtain ⟨u, hu⟩ := hw.exU
    have hex : ∃ v ∈ lview (w.f i) pos col i, v.2.1 = false :=
      ⟨_, mem_lview.2 ⟨u, Or.inr (hsee u fun h => absurd h hu), rfl⟩,
        (S.role u).isFalse hu (by have := T.lev u hu; omega) (by have := T.lev u hu; omega)⟩
    rw [ite_eq_left ⟨fun x hx hx1 => by
      obtain ⟨j, _, rfl⟩ := mem_lview.1 hx
      by_cases hj : j ∈ w.A
      · exact hall j hj
      · have := T.lev j hj; dsimp only; omega, hex⟩] at hR
    have hy2 : w.G2 pu i (pos i) := by
      rw [hi] at hy
      generalize hx : pos i = x at hy
      cases hy with
      | s0 => omega
      | a2 _ h _ => exact h
      | u2 h => exact absurd hA h
      | u34 h => exact absurd hA h
      | s8 => omega
    obtain ⟨l, l1, l2, h1, _, z, h2, h3, h4⟩ := hy2
    refine GW.LR.go hR (role_mk (by decide) (by decide) (by simp [hA])) (by rw [hi]; decide)
      (lmU_go S T hex h4) (.a3 hA h2 l1 l2 h3 (by rw [← h1]; exact left_mem_segment ℝ _ _)) ?_ le_rfl
    exact ⟨fun _ => (S.req i).r2 hi.ge, fun _ _ => (S.req i).a2 hA hi.ge, fun _ _ => hall,
      fun h => absurd hA h, fun h => absurd hA h, fun h => absurd h (by decide)⟩
  · refine GW.LR.stay S hy ?_ hall
    rw [hR, ite_eq_right, hcol]
    rintro ⟨h4, _⟩
    refine hall fun a ha => ?_
    by_contra h
    have h1 := (S.req i).r2 hi.ge a
    exact h (h4 _ (mem_lview.2 ⟨a, Or.inr (hsee a fun _ => by omega), rfl⟩)
      (((S.role a).1 h1 (by omega)).2 ha))

/-- A robot at a stop sees a robot of `U` when all of `A` is outside its circle. -/
theorem seesU {n : ℕ} {w : GW n} (hw : w.Ok) {pu pos : Config n} {col : Fin n → GCol} {i : Fin n}
    (S : w.Snap pu pos col) (T : Still w pu pos col) {ρ : ℝ} (hρ : w.r < ρ)
    (hi : dist (pos i) w.o = ρ) (hA : ∀ a ∈ w.A, ρ ≤ dist (pos a) w.o) :
    ∃ v ∈ lview (w.f i) pos col i, v.2.1 = false := by
  obtain ⟨u, hu⟩ := hw.exU
  have hd : ∀ u, u ∉ w.A → dist (pos u) w.o = w.r := fun u hu => by
    rw [(T.at' u hu).1]; exact (T.at' u hu).2.1.1
  have hne : pos i ≠ pos u := fun h => by rw [h, hd u hu] at hi; exact hρ.ne hi
  obtain ⟨l, _, h1, h2⟩ := gp_nearest pos hne
  have hl : l ∉ w.A := by
    rcases h2 with rfl | h2
    · exact hu
    · intro hl
      have := gp_open_dist h2 hne hi.le (by rw [hd u hu]; exact hρ.le)
      linarith [hA l hl]
  exact ⟨_, mem_lview.2 ⟨l, Or.inr h1, rfl⟩,
    (S.role l).isFalse hl (by have := T.lev l hl; omega) (by have := T.lev l hl; omega)⟩

/-- The later hops of a robot of `A`. -/
theorem lookA3 {n : ℕ} {w : GW n} (hw : w.Ok) {pu pos : Config n} {col : Fin n → GCol} {i : Fin n}
    (S : w.Snap pu pos col) (hA : i ∈ w.A) (h3 : 3 ≤ lv (col i)) (h7 : lv (col i) ≤ 7)
    (hy : w.Way pu i (lv (col i)) (pos i) (pos i)) :
    w.LR pu pos col i (lv (col i) + 1) (∀ a ∈ w.A, lv (col i) ≤ lv (col a)) := by
  classical
  have hr := S.role i
  have T := S.stillA hA (by omega) h7
  have hR := gRule_A hr hA (by omega) (by omega) (lview (w.f i) pos col i)
  have hq : ∀ k' < 9, w.Req pu (fun j => lv (col j)) i k' := fun k' hk' =>
    (S.req i).next (fun _ => h3) (fun h => absurd hA h) hk'
  have hb : (col i).1 = true := (hr.1 (by omega) (by omega)).2 hA
  have hr0 := hw.hr
  obtain ⟨k, hk⟩ : ∃ k, lv (col i) = k := ⟨_, rfl⟩
  rw [hk] at hR h3 h7 ⊢
  have hy' := hy
  rw [hk] at hy'
  generalize hx : pos i = x at hy'
  have z0 : pos i + glo (w.f i) 0 = pos i := by rw [glo_zero, add_zero]
  cases hy' with
  | s0 h => omega
  | a2 => omega
  | a3 _ h =>
    exact GW.LR.go (x := (true, 4)) (by simpa [ruleA] using hR)
      (role_mk (by decide) (by decide) (by simp [hA])) (by rw [hk]; decide) z0
      (.a4 hA (hx ▸ h)) (hq _ (by decide)) le_rfl
  | a4 _ h =>
    obtain ⟨h1, z, h2, h4, h5⟩ := h
    simp only [ruleA] at hR
    norm_num at hR
    by_cases hex : ∃ v ∈ lview (w.f i) pos col i, v.2.1 = false
    · rw [ite_eq_left (by simpa using hex)] at hR
      subst hx
      exact GW.LR.go (x := (true, 5)) hR (role_mk (by decide) (by decide) (by simp [hA]))
        (by rw [hk]; decide) (lmU_go S T hex h5)
        (.a5 hA h2 h1 h4 (left_mem_segment ℝ _ _)) (hq _ (by decide)) le_rfl
    · rw [ite_eq_right (by simpa using hex)] at hR
      refine GW.LR.stay S hy (by rw [hR, col_eq hb (k := 4) hk]) fun hall => hex ?_
      refine seesU hw S T (ρ := 3 * w.r) (by linarith) (by rw [hx]; exact h1) fun a ha => ?_
      obtain ⟨y, hya⟩ := S.way a
      exact (hya.out4 hw ha (hall a ha)).1
  | a5 _ h =>
    exact GW.LR.go (x := (true, 6)) (by simpa [ruleA] using hR)
      (role_mk (by decide) (by decide) (by simp [hA])) (by rw [hk]; decide) z0
      (.a6 hA (hx ▸ h)) (hq _ (by decide)) le_rfl
  | a6 _ h =>
    obtain ⟨h1, h4, h5⟩ := h
    simp only [ruleA] at hR
    norm_num at hR
    by_cases hex : ∃ v ∈ lview (w.f i) pos col i, v.2.1 = false
    · rw [ite_eq_left (by simpa using hex)] at hR
      subst hx
      exact GW.LR.go (x := (true, 7)) hR (role_mk (by decide) (by decide) (by simp [hA]))
        (by rw [hk]; decide) (lmU_go S T hex h5)
        (.a7 hA h1 h4 (left_mem_segment ℝ _ _)) (hq _ (by decide)) le_rfl
    · rw [ite_eq_right (by simpa using hex)] at hR
      refine GW.LR.stay S hy (by rw [hR, col_eq hb (k := 6) hk]) fun hall => hex ?_
      refine seesU hw S T (ρ := 9 * w.r) (by linarith) (by rw [hx]; exact h1) fun a ha => ?_
      obtain ⟨y, hya⟩ := S.way a
      have h6 := hall a ha
      exact (hya.out4 hw ha (by omega)).2 h6
  | a7 =>
    refine GW.LR.go (x := (true, 8)) (z := w.t i) (by simpa [ruleA] using hR)
      (role_mk (by decide) (by decide) (by simp [hA])) (by rw [hk]; decide) (by rw [z0, hx])
      (by rw [hx]; exact .s8 le_rfl) (hq _ (by decide)) le_rfl
  | u2 h => omega
  | u34 h => exact absurd hA h
  | u5 h => exact absurd hA h
  | s8 => omega

/-! ## The landed robots as landmarks -/

/-- A ray from inside a circle meets the circle once. -/
theorem gp_one_hit {p t t' x o : P} {R : ℝ} (hp : dist p o < R) (ht : dist t o = R)
    (ht' : dist t' o = R) (h : x ∈ openSegment ℝ p t) (h' : x ∈ openSegment ℝ p t') : t = t' := by
  have key : ∀ {t t' : P} {a b a' b' : ℝ}, dist t o = R → dist t' o = R → 0 < b → 0 < b' →
      a + b = 1 → a' + b' = 1 → a • p + b • t = a' • p + b' • t' → ¬ b < b' := by
    intro t t' a b a' b' ht ht' hb hb' hab hab' h hlt
    obtain rfl : a = 1 - b := by linarith
    obtain rfl : a' = 1 - b' := by linarith
    have h1 : b' • (t' - p) = b • (t - p) := by
      have : b' • (t' - p) - b • (t - p) =
        ((1 - b') • p + b' • t') - ((1 - b) • p + b • t) := by module
      rw [← sub_eq_zero, this, h, sub_self]
    have h2 : t' - p = (b / b') • (t - p) := by
      rw [div_eq_inv_mul, mul_smul, ← h1, inv_smul_smul₀ hb'.ne']
    have h3 : t' ∈ openSegment ℝ p t :=
      ⟨1 - b / b', b / b', by rw [sub_pos, div_lt_one hb']; exact hlt, by positivity, by ring, by
        have : t' = p + (b / b') • (t - p) := by rw [← h2]; abel
        rw [this]; module⟩
    have := gp_open_dist h3 (fun h => by rw [h] at hp; linarith) hp.le ht.le
    linarith
  obtain ⟨a, b, ha, hb, hab, h1⟩ := h
  obtain ⟨a', b', ha', hb', hab', h2⟩ := h'
  have h3 := key ht ht' hb hb' hab hab' (h1.trans h2.symm)
  have h4 := key ht' ht hb' hb hab' hab (h2.trans h1.symm)
  obtain rfl : b = b' := le_antisymm (not_lt.1 h4) (not_lt.1 h3)
  obtain rfl : a = a' := by linarith
  rw [← h2] at h1
  exact smul_right_injective _ hb.ne' (add_left_cancel h1)

/-- Betweenness from the robot itself, in its view. -/
theorem gp_loc_from (f : Frame) (p y z : P) :
    loc f (z - p) ∈ openSegment ℝ 0 (loc f (y - p)) ↔ z ∈ openSegment ℝ p y := by
  rw [← gp_loc_between f p p y z, sub_self, gp_loc_zero]

/-- What a robot of `U` remembers from a landed robot. -/
theorem lmL_spec {n : ℕ} {w : GW n} {pu pos : Config n} {col : Fin n → GCol} {i : Fin n}
    (S : w.Snap pu pos col) (hi : lv (col i) < 8) (hg : w.GU i (pos i))
    (h : ∃ v ∈ lview (w.f i) pos col i, 8 ≤ lv v.2) :
    (∃ j, j ≠ i ∧ 8 ≤ lv (col j)) ∧ memF (lmL (lview (w.f i) pos col i)) =
      (loc (w.f i) (w.t i - pos i), w.A.image fun a => loc (w.f i) (w.t a - pos i)) := by
  have h1 := Classical.epsilon_spec h
  obtain ⟨j, _, hj⟩ := mem_lview.1 h1.1
  have h2 : 8 ≤ lv (col j) := by have := h1.2; rw [← hj] at this; exact this
  have h3 : j ≠ i := fun h => by rw [h] at h2; omega
  refine ⟨⟨j, h3, h2⟩, ?_⟩
  rw [lmL, ← hj, (S.way j).choose_spec.high h2]
  exact hg.2 j h3

/-- When `A` has landed, a robot of `U` sees each of them or a robot of `U` in front. -/
theorem nearL {n : ℕ} {w : GW n} (hw : w.Ok) {pu pos : Config n} {col : Fin n → GCol} {i : Fin n}
    (S : w.Snap pu pos col) (hd : dist (pos i) w.o < 27 * w.r)
    (hA : ∀ a ∈ w.A, 8 ≤ lv (col a)) {a : Fin n} (ha : a ∈ w.A) :
    ∃ l, l ≠ i ∧ SeesOpaque pos i l ∧
      (l = a ∨ l ∉ w.A ∧ pos l ∈ openSegment ℝ (pos i) (w.t a)) := by
  have ht : ∀ a ∈ w.A, pos a = w.t a := fun a ha => (S.way a).choose_spec.high (hA a ha)
  have hne : pos i ≠ pos a := fun h => by
    rw [h, ht a ha, hw.dist_t] at hd; exact lt_irrefl _ hd
  obtain ⟨l, h1, h2, h3⟩ := gp_nearest pos hne
  refine ⟨l, h1, h2, h3.imp_right fun h3 => ⟨fun hl => ?_, by rwa [ht a ha] at h3⟩⟩
  have := gp_open_dist h3 hne hd.le (by rw [ht a ha, hw.dist_t])
  rw [ht l hl, hw.dist_t] at this
  exact lt_irrefl _ this

/-- When `A` has landed, a robot of `U` sees one of them: `A` is larger than the rest of `U`. -/
theorem seesL {n : ℕ} {w : GW n} (hw : w.Ok) {pu pos : Config n} {col : Fin n → GCol} {i : Fin n}
    (S : w.Snap pu pos col) (hi : i ∉ w.A) (hd : dist (pos i) w.o < 27 * w.r)
    (hA : ∀ a ∈ w.A, 8 ≤ lv (col a)) : ∃ v ∈ lview (w.f i) pos col i, 8 ≤ lv v.2 := by
  classical
  by_contra hno
  have h : ∀ a, ∃ u, a ∈ w.A → u ≠ i ∧ u ∉ w.A ∧ pos u ∈ openSegment ℝ (pos i) (w.t a) := by
    intro a
    by_cases ha : a ∈ w.A
    · obtain ⟨l, h1, h2, h3⟩ := nearL hw S hd hA ha
      rcases h3 with rfl | h3
      · exact absurd ⟨_, mem_lview.2 ⟨l, Or.inr h2, rfl⟩, hA l ha⟩ hno
      · exact ⟨l, fun _ => ⟨h1, h3⟩⟩
    · exact ⟨i, fun h => absurd h ha⟩
  choose g hg using h
  have h1 : w.A.card ≤ ((Finset.univ.filter fun i => i ∉ w.A).erase i).card := by
    refine Finset.card_le_card_of_injOn g (fun a ha => ?_) fun a ha a' ha' h => ?_
    · have := hg a ha
      simp [this.1, this.2.1]
    · have h2 := (hg a ha).2.2
      have h3 := (hg a' ha').2.2
      rw [← h] at h3
      exact hw.t_inj (gp_one_hit hd (hw.dist_t a) (hw.dist_t a') h2 h3)
  rw [Finset.card_erase_of_mem (by simp [hi])] at h1
  have := hw.cA
  have := hw.cU
  omega

/-- A landed robot tells that `U` is loaded and `A` too. -/
theorem landed_req {n : ℕ} {w : GW n} {pu pos : Config n} {col : Fin n → GCol}
    (S : w.Snap pu pos col) {j : Fin n} (hj : 8 ≤ lv (col j)) :
    (∀ u, u ∉ w.A → 3 ≤ lv (col u)) ∧ ∀ a ∈ w.A, 2 ≤ lv (col a) := by
  by_cases h : j ∈ w.A
  · exact ⟨(S.req j).a2 h (by omega), (S.req j).a3 h (by omega)⟩
  · have := (S.req j).u4 h (by omega)
    exact ⟨this.1, this.2.1⟩

/-! ## The rows of `U` -/

/-- A loaded robot of `U` confirms. -/
theorem lookU2 {n : ℕ} {w : GW n} {pu pos : Config n} {col : Fin n → GCol} {i : Fin n}
    (S : w.Snap pu pos col) (hA : i ∉ w.A) (hi : lv (col i) = 2)
    (hy : w.Way pu i (lv (col i)) (pos i) (pos i)) : w.LR pu pos col i 3 True := by
  have hR := gRule_U (S.role i) hA (by omega) (by omega) (lview (w.f i) pos col i)
  rw [hi] at hR hy
  have h : pos i = pu i ∧ w.GU i (pu i) := by
    generalize hx : pos i = x at hy
    cases hy with
    | s0 => omega
    | a2 h => exact absurd h hA
    | u2 _ h _ => exact ⟨rfl, h⟩
    | u34 _ h _ => exact ⟨rfl, h⟩
    | s8 => omega
  refine GW.LR.go (x := (false, 3)) (z := pos i) (by simpa [ruleU] using hR)
    (role_mk (by decide) (by decide) (by simp [hA])) (by rw [hi]; decide)
    (by rw [glo_zero, add_zero]) (by rw [h.1]; exact .u34 hA h.2 (Or.inl rfl)) ?_ le_rfl
  exact ⟨fun _ => (S.req i).r2 hi.ge, fun h => absurd h hA, fun h => absurd h hA,
    fun _ h => absurd h (by decide), fun _ h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-- A confirmed robot of `U` acknowledges the landed robots of `A`. -/
theorem lookU3 {n : ℕ} {w : GW n} (hw : w.Ok) {pu pos : Config n} {col : Fin n → GCol} {i : Fin n}
    (S : w.Snap pu pos col) (hA : i ∉ w.A) (hi : lv (col i) = 3) :
    w.LR pu pos col i 4 ((∀ a ∈ w.A, 8 ≤ lv (col a)) ∧ ∀ u, u ∉ w.A → 3 ≤ lv (col u)) := by
  classical
  have hr := S.role i
  have hr0 := hw.hr
  obtain ⟨h1, h2⟩ := (S.way i).choose_spec.still hA hi.ge (by omega)
  have hg : w.GU i (pos i) := by rw [h1]; exact h2
  have hd : dist (pos i) w.o < 27 * w.r := by rw [hg.1.1]; linarith
  have h4 : ∀ u, u ∉ w.A → lv (col u) ≤ 4 := fun u hu => by
    by_contra h
    have := ((S.req u).u5 hu (by omega)).2 i hA
    omega
  have hR := gRule_U hr hA (by omega) (by omega) (lview (w.f i) pos col i)
  rw [hi, ruleU, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl] at hR
  by_cases hG : (∃ v ∈ lview (w.f i) pos col i, 8 ≤ lv v.2) ∧ Ack (lview (w.f i) pos col i)
  · rw [ite_eq_left hG] at hR
    obtain ⟨hex, hack⟩ := hG
    obtain ⟨⟨j, _, hj⟩, hm⟩ := lmL_spec S (by omega) hg hex
    obtain ⟨hU3, hA2⟩ := landed_req S hj
    refine GW.LR.go hR (role_mk (by decide) (by decide) (by simp [hA])) (by rw [hi]; decide)
      (by rw [glo_zero, add_zero]) (by rw [h1]; exact .u34 hA h2 (Or.inr rfl)) ?_ le_rfl
    refine ⟨fun _ => (S.req i).r2 (by omega), fun h => absurd h hA, fun h => absurd h hA,
      fun _ _ => ⟨hU3, hA2, fun a ha => ?_⟩, fun _ h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
    have h5 := hack (loc (w.f i) (w.t a - pos i)) (by
      rw [hm]; exact Finset.mem_image_of_mem _ ha)
    rcases h5 with ⟨x, hx, hx1, hx2⟩ | ⟨x, hx, hx1, hx2, hx3⟩
    · obtain ⟨l, _, rfl⟩ := mem_lview.1 hx
      have h6 := sub_left_injective (gp_loc_inj _ hx1)
      have h7 : pos l = w.t l := (S.way l).choose_spec.high hx2
      have h8 : l = a := hw.t_inj (h7.symm.trans h6)
      exact Or.inl (h8 ▸ hx2)
    · obtain ⟨u, _, rfl⟩ := mem_lview.1 hx
      have hu := ((S.role u).ofFalse hx1).1
      have h6 := (gp_loc_from _ _ _ _).1 hx3
      have h7 : pos u = pu u := ((S.way u).choose_spec.still hu (hU3 u hu) (h4 u hu)).1
      refine Or.inr ⟨u, hu, fun h => ?_, by rwa [h7, h1] at h6⟩
      rw [h] at h6
      have h8 := left_mem_openSegment_iff.1 h6
      rw [h8, hw.dist_t] at hd
      exact lt_irrefl _ hd
  · rw [ite_eq_right hG] at hR
    refine GW.LR.stay S (by rw [hi, h1]; exact .u34 hA h2 (Or.inl rfl))
      (by rw [hR, col_eq (hr.isFalse hA (by omega) (by omega)) (k := 3) hi]) ?_
    rintro ⟨h8, h3⟩
    have hex := seesL hw S hA hd h8
    refine hG ⟨hex, fun t ht => ?_⟩
    rw [(lmL_spec S (by omega) hg hex).2] at ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨l, _, h6, h7⟩ := nearL hw S hd h8 ha
    rcases h7 with rfl | ⟨h7, h9⟩
    · exact Or.inl ⟨_, mem_lview.2 ⟨l, Or.inr h6, rfl⟩,
        by rw [(S.way l).choose_spec.high (h8 l ha)], h8 l ha⟩
    · have h10 := h3 l h7
      have h11 := h4 l h7
      exact Or.inr ⟨_, mem_lview.2 ⟨l, Or.inr h6, rfl⟩,
        (S.role l).isFalse h7 (by omega) (by omega), by dsimp only; omega,
        (gp_loc_from _ _ _ _).2 h9⟩

/-- **All of `A` has landed** when every robot of `U` acknowledged: two robots of `U` cannot hide
the same slot from each other. -/
theorem acks_all {n : ℕ} {w : GW n} (hw : w.Ok) {pu pos : Config n} {col : Fin n → GCol}
    {i : Fin n} (S : w.Snap pu pos col) (hA : i ∉ w.A) (h4 : ∀ u, u ∉ w.A → 4 ≤ lv (col u))
    (hc : ∀ u, u ∉ w.A → Cap w.c w.o w.r u (pu u)) : ∀ a ∈ w.A, 8 ≤ lv (col a) := by
  intro a ha
  have hr := hw.hr
  rcases ((S.req i).u4 hA (h4 i hA)).2.2 a ha with h | ⟨u, hu, hui, h1⟩
  · exact h
  rcases ((S.req u).u4 hu (h4 u hu)).2.2 a ha with h | ⟨v, hv, hvu, h2⟩
  · exact h
  exfalso
  have hut : pu u ≠ w.t a := fun h => by
    have := (hc u hu).1; rw [h, hw.dist_t] at this; linarith
  -- `v` is outside the circle of `U` or `u` is inside
  have h3 : pu i ≠ pu u := (hc i hA).ne hw.inj hw.circ hui.symm (hc u hu)
  have h5 : pu u ∈ openSegment ℝ (pu i) (pu v) := by
    obtain ⟨a1, b1, ha1, hb1, hab1, e1⟩ := h1
    obtain ⟨a2, b2, ha2, hb2, hab2, e2⟩ := h2
    -- `pu v = a2 u + b2 t`, `u = a1 i + b1 t`
    have hd : 0 < b2 * a1 + b1 := by positivity
    refine ⟨b2 * a1 / (b2 * a1 + b1), b1 / (b2 * a1 + b1), by positivity, by positivity,
      by rw [← add_div, div_self hd.ne'], ?_⟩
    have h6 : (b2 * a1) • pu i + b1 • pu v = (b2 * a1 + b1) • pu u := by
      have e3 : a1 • pu i = pu u - b1 • w.t a := by rw [← e1]; abel
      rw [← e2, mul_smul, e3]
      obtain rfl : a2 = 1 - b2 := by linarith
      obtain rfl : a1 = 1 - b1 := by linarith
      have e4 : b2 * (1 - b1) + b1 = b2 + b1 * (1 - b2) := by ring
      rw [e4]; module
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul _ (b2 * a1), mul_smul _ b1, ← smul_add, h6,
      inv_smul_smul₀ hd.ne']
  have h6 : pu i ≠ pu v := fun h => by
    rw [← h, openSegment_same, Set.mem_singleton_iff] at h5
    exact h3 h5.symm
  have := gp_open_dist h5 h6 (hc i hA).1.le (hc v hv).1.le
  rw [(hc u hu).1] at this
  exact lt_irrefl _ this

/-- An acknowledged robot of `U` flies to its slot. -/
theorem lookU4 {n : ℕ} {w : GW n} (hw : w.Ok) {pu pos : Config n} {col : Fin n → GCol} {i : Fin n}
    (S : w.Snap pu pos col) (hA : i ∉ w.A) (hi : lv (col i) = 4) :
    w.LR pu pos col i 5 ((∀ a ∈ w.A, 8 ≤ lv (col a)) ∧ ∀ u, u ∉ w.A → 4 ≤ lv (col u)) := by
  classical
  have hr := S.role i
  have hr0 := hw.hr
  obtain ⟨h1, h2⟩ := (S.way i).choose_spec.still hA (by omega) hi.le
  have hg : w.GU i (pos i) := by rw [h1]; exact h2
  have hd : dist (pos i) w.o < 27 * w.r := by rw [hg.1.1]; linarith
  have hR := gRule_U hr hA (by omega) (by omega) (lview (w.f i) pos col i)
  rw [hi, ruleU, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_left rfl] at hR
  by_cases hG : (∀ x ∈ lview (w.f i) pos col i, x.2.1 = false → 4 ≤ lv x.2) ∧
      ∃ v ∈ lview (w.f i) pos col i, 8 ≤ lv v.2
  · rw [ite_eq_left hG] at hR
    obtain ⟨hall, hex⟩ := hG
    have hm := (lmL_spec S (by omega) hg hex).2
    have hq : (∀ a ∈ w.A, 8 ≤ lv (col a)) ∧ ∀ u, u ∉ w.A → 4 ≤ lv (col u) := by
      by_cases h5 : ∃ u, u ∉ w.A ∧ 5 ≤ lv (col u)
      · obtain ⟨u, hu, h5⟩ := h5
        exact (S.req u).u5 hu h5
      · push Not at h5
        have hu4 := (S.req i).u4 hA hi.ge
        have T := S.stillOf fun u hu => ⟨hu4.1 u hu, by have := h5 u hu; omega⟩
        have h6 : ∀ u, u ∉ w.A → 4 ≤ lv (col u) := fun u hu =>
          hall _ (mem_lview.2 ⟨u, Or.inr (T.see hw S (fun h => absurd h hA) fun h => absurd h hu),
            rfl⟩) ((S.role u).isFalse hu (by have := T.lev u hu; omega)
              (by have := T.lev u hu; omega))
        exact ⟨acks_all hw S hA h6 fun u hu => (T.at' u hu).2.1, h6⟩
    refine GW.LR.go hR (role_mk (by decide) (by decide) (by simp [hA])) (by rw [hi]; decide)
      (z := w.t i) (by rw [hm]; exact gp_reach _ _ _)
      (.u5 hA hg.1.1 (left_mem_segment ℝ _ _)) ?_ le_rfl
    exact ⟨fun _ => (S.req i).r2 (by omega), fun h => absurd h hA, fun h => absurd h hA,
      fun _ _ => (S.req i).u4 hA hi.ge, fun _ _ => hq, fun h => absurd h (by decide)⟩
  · rw [ite_eq_right hG] at hR
    refine GW.LR.stay S (by rw [hi, h1]; exact .u34 hA h2 (Or.inr rfl))
      (by rw [hR, col_eq (hr.isFalse hA (by omega) (by omega)) (k := 4) hi]) ?_
    rintro ⟨h8, h3⟩
    refine hG ⟨fun x hx hx1 => ?_, seesL hw S hA hd h8⟩
    obtain ⟨j, _, rfl⟩ := mem_lview.1 hx
    exact h3 j ((S.role j).ofFalse hx1).1

/-- A robot of `U` lands. -/
theorem lookU5 {n : ℕ} {w : GW n} {pu pos : Config n} {col : Fin n → GCol} {i : Fin n}
    (S : w.Snap pu pos col) (hA : i ∉ w.A) (h5 : 5 ≤ lv (col i)) (h7 : lv (col i) ≤ 7)
    (hy : w.Way pu i (lv (col i)) (pos i) (pos i)) : w.LR pu pos col i 8 True := by
  have hR := gRule_U (S.role i) hA (by omega) (by omega) (lview (w.f i) pos col i)
  have hq := (S.req i).next (k' := 8) (fun h => absurd h hA) (fun _ => h5) (by decide)
  have h : lv (col i) = 5 ∧ pos i = w.t i := by
    generalize lv (col i) = k at hy h5 h7
    generalize hx : pos i = x at hy
    cases hy with
    | s0 => omega
    | a2 h => exact absurd h hA
    | a3 h => exact absurd h hA
    | a4 h => exact absurd h hA
    | a5 h => exact absurd h hA
    | a6 h => exact absurd h hA
    | a7 h => exact absurd h hA
    | u2 => omega
    | u34 => omega
    | u5 => exact ⟨rfl, rfl⟩
    | s8 => omega
  rw [h.1] at hR
  exact GW.LR.go (x := (false, 8)) (z := pos i) (by simpa [ruleU] using hR)
    (role_mk (by decide) (by decide) (by simp [hA])) (by rw [h.1]; decide)
    (by rw [glo_zero, add_zero]) (by rw [h.2]; exact .s8 le_rfl) hq le_rfl

/-! ## The last rows -/

/-- A landed robot that sees only landed robots knows that all have landed. -/
theorem all_landed {n : ℕ} {w : GW n} (hw : w.Ok) {pu pos : Config n} {col : Fin n → GCol}
    {i : Fin n} (S : w.Snap pu pos col) (hi : 8 ≤ lv (col i))
    (h : ∀ j, SeesOpaque pos i j → 8 ≤ lv (col j)) (j : Fin n) : 8 ≤ lv (col j) := by
  by_contra hj
  have hti := (S.way i).choose_spec.high hi
  have hin : ∀ j, dist (pos j) w.o ≤ 27 * w.r := fun j => by
    rcases (S.way j).choose_spec.inside hw with h | h
    · exact h.le
    · rw [h, hw.dist_t]
  have hne : pos i ≠ pos j := fun he => by
    rcases (S.way j).choose_spec.inside hw with h | h
    · rw [← he, hti, hw.dist_t] at h; exact lt_irrefl _ h
    · rw [hti, h] at he
      exact hj (hw.t_inj he ▸ hi)
  obtain ⟨l, _, h1, h2⟩ := gp_nearest pos hne
  have h3 := h l h1
  rcases h2 with rfl | h2
  · exact hj h3
  · have := gp_open_dist h2 hne (hin i) (hin j)
    rw [(S.way l).choose_spec.high h3, hw.dist_t] at this
    exact lt_irrefl _ this

/-- A landed robot shows the last colour when all have landed. -/
theorem look8 {n : ℕ} {w : GW n} (hw : w.Ok) {pu pos : Config n} {col : Fin n → GCol} {i : Fin n}
    (S : w.Snap pu pos col) (hi : lv (col i) = 8) :
    w.LR pu pos col i 9 (∀ j, 8 ≤ lv (col j)) := by
  classical
  have hr := S.role i
  have hti := (S.way i).choose_spec.high hi.ge
  have hR : ∃ b, (col i).1 = b ∧ gRule (col i) (lview (w.f i) pos col i) =
      ruleL b (lview (w.f i) pos col i) := by
    by_cases hA : i ∈ w.A
    · refine ⟨true, (hr.1 (by omega) hi.le).2 hA, ?_⟩
      rw [gRule_A hr hA (by omega) hi.le, hi]; simp [ruleA]
    · refine ⟨false, hr.isFalse hA (by omega) hi.le, ?_⟩
      rw [gRule_U hr hA (by omega) hi.le, hi]; simp [ruleU]
  obtain ⟨b, hb, hR⟩ := hR
  rw [ruleL] at hR
  by_cases hG : ∀ x ∈ lview (w.f i) pos col i, 8 ≤ lv x.2
  · rw [ite_eq_left hG] at hR
    have h8 := all_landed hw S hi.ge fun j hj => hG _ (mem_lview.2 ⟨j, Or.inr hj, rfl⟩)
    refine GW.LR.go hR ⟨fun _ h => absurd h (by decide), fun _ => rfl⟩ (by rw [hi]; decide)
      (by rw [glo_zero, add_zero]) (by rw [hti]; exact .s8 (by decide)) ?_ le_rfl
    have hg : ∀ m ≤ 8, ∀ j, m ≤ lv (col j) := fun m hm j => hm.trans (h8 j)
    exact ⟨fun _ => hg 1 (by decide), fun _ _ u _ => hg 3 (by decide) u,
      fun _ _ u _ => hg 2 (by decide) u, fun _ _ => ⟨fun u _ => hg 3 (by decide) u,
        fun u _ => hg 2 (by decide) u, fun u _ => Or.inl (h8 u)⟩,
      fun _ _ => ⟨fun u _ => h8 u, fun u _ => hg 4 (by decide) u⟩, fun _ => h8⟩
  · rw [ite_eq_right hG] at hR
    refine GW.LR.stay S (by rw [hti]; exact .s8 hi.ge) (by rw [hR, col_eq hb (k := 8) hi])
      fun h => hG fun x hx => ?_
    obtain ⟨j, _, rfl⟩ := mem_lview.1 hx
    exact h j

/-- A robot with the last colour stays. -/
theorem look9 {n : ℕ} {w : GW n} {pu pos : Config n} {col : Fin n → GCol} {i : Fin n}
    (S : w.Snap pu pos col) (hi : lv (col i) = 9) : w.LR pu pos col i 9 True := by
  have hti := (S.way i).choose_spec.high (by omega)
  exact GW.LR.go (x := col i) (v := 0) (by rw [gRule, ite_eq_right (by omega), ite_eq_left hi])
    (S.role i) le_rfl (by rw [glo_zero, add_zero]) (by rw [hti]; exact .s8 (by omega)) (S.req i)
    hi.ge

/-! ## The stages -/

/-- The level that every robot of `A` has after `m` epochs. -/
def tA (m : ℕ) : ℕ := [0, 1, 1, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 9].getD m 9

/-- The level that every robot of `U` has after `m` epochs. -/
def tU (m : ℕ) : ℕ := [0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 5, 8, 9].getD m 9

/-- A row that reaches enough. -/
theorem GW.LR.weak {n : ℕ} {w : GW n} {pu pos : Config n} {col : Fin n → GCol} {i : Fin n}
    {nx nx' : ℕ} {cond : Prop} (h : w.LR pu pos col i nx cond)
    (h' : nx' ≤ lv (col i) ∨ cond ∧ nx' ≤ nx) : w.LR pu pos col i nx' True := by
  obtain ⟨x, v, pu', h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨x, v, pu', h1, h2, h3, h4, h5, h6, fun _ => h'.elim (·.trans h4)
    fun h => h.2.trans (h7 h.1)⟩

/-- **Progress**: at the stage `m`, a robot that looks reaches the level of the next stage. -/
theorem lookAll {n : ℕ} {w : GW n} (hw : w.Ok) {pu pos : Config n} {col : Fin n → GCol}
    {i : Fin n} (S : w.Snap pu pos col) (hy : w.Way pu i (lv (col i)) (pos i) (pos i)) {m : ℕ}
    (hm : m < 14) (hA : ∀ a ∈ w.A, tA m ≤ lv (col a)) (hU : ∀ u, u ∉ w.A → tU m ≤ lv (col u)) :
    (i ∈ w.A → w.LR pu pos col i (tA (m + 1)) True) ∧
      (i ∉ w.A → w.LR pu pos col i (tU (m + 1)) True) := by
  have h9 := lv_le (col i)
  obtain ⟨k, hk⟩ : ∃ k, lv (col i) = k := ⟨_, rfl⟩
  constructor
  · intro hi
    have h0 := hA i hi
    rw [hk] at h0 h9
    have h3 := fun h h' => lookA3 hw S hi h h' hy
    rw [hk] at h3
    interval_cases k
    · refine (look0 hw S hk).weak (Or.inr ⟨trivial, ?_⟩)
      interval_cases m <;> revert h0 <;> decide
    · refine (lookA1 hw S hi hk).weak ?_
      rw [hk]
      interval_cases m <;> first
        | exact absurd h0 (by decide)
        | exact Or.inl (by decide)
        | exact Or.inr ⟨⟨fun j => (em (j ∈ w.A)).elim (hA j) fun h =>
            le_trans (by decide) (hU j h), hU⟩, by decide⟩
    · refine (lookA2 hw S hi hk hy).weak ?_
      rw [hk]
      interval_cases m <;> first
        | exact absurd h0 (by decide)
        | exact Or.inl (by decide)
        | exact Or.inr ⟨hA, by decide⟩
    iterate 5
      refine (h3 (by decide) (by decide)).weak ?_
      rw [hk]
      interval_cases m <;> first
        | exact absurd h0 (by decide)
        | exact Or.inl (by decide)
        | exact Or.inr ⟨hA, by decide⟩
    · refine (look8 hw S hk).weak ?_
      rw [hk]
      interval_cases m <;> first
        | exact absurd h0 (by decide)
        | exact Or.inl (by decide)
        | exact Or.inr ⟨fun j => (em (j ∈ w.A)).elim (hA j) (hU j), by decide⟩
    · refine (look9 S hk).weak (Or.inl ?_)
      rw [hk]
      interval_cases m <;> decide
  · intro hi
    have h0 := hU i hi
    rw [hk] at h0 h9
    have h5 := fun h h' => lookU5 S hi h h' hy
    rw [hk] at h5
    interval_cases k
    · refine (look0 hw S hk).weak (Or.inr ⟨trivial, ?_⟩)
      interval_cases m <;> revert h0 <;> decide
    · refine (lookU1 hw S hi hk).weak ?_
      rw [hk]
      interval_cases m <;> first
        | exact absurd h0 (by decide)
        | exact Or.inl (by decide)
        | exact Or.inr ⟨fun j => (em (j ∈ w.A)).elim (hA j) (hU j), by decide⟩
    · refine (lookU2 S hi hk hy).weak (Or.inr ⟨trivial, ?_⟩)
      interval_cases m <;> revert h0 <;> decide
    · refine (lookU3 hw S hi hk).weak ?_
      rw [hk]
      interval_cases m <;> first
        | exact absurd h0 (by decide)
        | exact Or.inl (by decide)
        | exact Or.inr ⟨⟨hA, hU⟩, by decide⟩
    · refine (lookU4 hw S hi hk).weak ?_
      rw [hk]
      interval_cases m <;> first
        | exact absurd h0 (by decide)
        | exact Or.inl (by decide)
        | exact Or.inr ⟨⟨hA, hU⟩, by decide⟩
    iterate 3
      refine (h5 (by decide) (by decide)).weak (Or.inr ⟨trivial, ?_⟩)
      interval_cases m <;> revert h0 <;> decide
    · refine (look8 hw S hk).weak ?_
      rw [hk]
      interval_cases m <;> first
        | exact absurd h0 (by decide)
        | exact Or.inl (by decide)
        | exact Or.inr ⟨fun j => (em (j ∈ w.A)).elim (hA j) (hU j), by decide⟩
    · refine (look9 S hk).weak (Or.inl ?_)
      rw [hk]
      interval_cases m <;> decide

/-! ## The invariant -/

/-- **One robot**: its position, colour and phase, with the level `k` it is committed to. -/
inductive GW.RI {n : ℕ} (w : GW n) (pu : Config n) (i : Fin n) : P → GCol → APh GCol → ℕ → Prop
  | idle {x : P} {c : GCol} (hc : w.Role i c) (hx : w.Way pu i (lv c) x x) :
      w.RI pu i x c .idle (lv c)
  | pend {x y : P} {c c' : GCol} (hc : w.Role i c) (hc' : w.Role i c') (hl : lv c ≤ lv c')
      (hx : w.Way pu i (lv c) x x) (hy : w.Way pu i (lv c') x y) :
      w.RI pu i x c (.pend c' y) (lv c')
  | move {x y : P} {c : GCol} (hc : w.Role i c) (hx : w.Way pu i (lv c) x y) :
      w.RI pu i x c (.move y) (lv c)

/-- **The invariant** of the phase. -/
def GW.Inv {n : ℕ} (w : GW n) (pu : Config n) (s : ASt n GCol) : Prop :=
  ∀ i, ∃ k, w.RI pu i (s.pos i) (s.col i) (s.ph i) k ∧ w.Req pu (fun j => lv (s.col j)) i k

/-- The level `m` is shown or committed. -/
def Got (m : ℕ) (x : GCol) (ph : APh GCol) : Prop := m ≤ lv x ∨ ∃ z y, m ≤ lv z ∧ ph = .pend z y

/-- What the invariant says of a robot that is looked at. -/
theorem GW.RI.snap {n : ℕ} {w : GW n} {pu : Config n} {i : Fin n} {x : P} {c : GCol}
    {ph : APh GCol} {k : ℕ} (h : w.RI pu i x c ph k) :
    w.Role i c ∧ (∃ y, w.Way pu i (lv c) x y) ∧ lv c ≤ k := by
  cases h with
  | idle hc hx => exact ⟨hc, ⟨_, hx⟩, le_rfl⟩
  | pend hc _ hl hx _ => exact ⟨hc, ⟨_, hx⟩, hl⟩
  | move hc hx => exact ⟨hc, ⟨_, hx⟩, le_rfl⟩

/-- The invariant gives the facts that the views use. -/
theorem GW.Inv.snap {n : ℕ} {w : GW n} {pu : Config n} {s : ASt n GCol} (h : w.Inv pu s) :
    w.Snap pu s.pos s.col where
  role j := (h j).choose_spec.1.snap.1
  way j := (h j).choose_spec.1.snap.2.1
  req j := (h j).choose_spec.2.mono (fun _ => le_rfl) (h j).choose_spec.1.snap.2.2

/-- A robot that does not look keeps its commitment. -/
theorem GW.RI.step {n : ℕ} {w : GW n} {pu : Config n} {i : Fin n} {x x' : P} {c c' : GCol}
    {ph ph' : APh GCol} {k : ℕ} (h : w.RI pu i x c ph k)
    (h' : (c' = c ∧ ph' = ph ∧ (x' = x ∨ ∃ y, ph = .move y ∧ x' ∈ segment ℝ x y)) ∨
      (∃ d y, ph = .pend d y ∧ c' = d ∧ x' = x ∧ ph' = .move y) ∨
      (∃ y, ph = .move y ∧ c' = c ∧ x' = y ∧ ph' = .idle)) :
    w.RI pu i x' c' ph' k ∧ lv c ≤ lv c' ∧ ∀ m, Got m c ph → Got m c' ph' := by
  rcases h' with ⟨rfl, rfl, h1⟩ | ⟨d, y, rfl, rfl, rfl, rfl⟩ | ⟨y, rfl, rfl, rfl, rfl⟩
  · refine ⟨?_, le_rfl, fun _ h => h⟩
    rcases h1 with rfl | ⟨y, rfl, h1⟩
    · exact h
    · cases h with
      | move hc hx => exact .move hc (hx.seg h1)
  · cases h with
    | pend hc hc' hl hx hy =>
      refine ⟨.move hc' hy, hl, fun m hm => ?_⟩
      rcases hm with hm | ⟨z, y', hz, hm⟩
      · exact Or.inl (hm.trans hl)
      · cases hm; exact Or.inl hz
  · cases h with
    | move hc hx =>
      refine ⟨.idle hc hx.done, le_rfl, fun m hm => ?_⟩
      rcases hm with hm | ⟨z, y', _, hm⟩
      · exact Or.inl hm
      · cases hm

/-- A robot of `U` chooses its loading place: nobody else depends on it. -/
theorem GW.RI.change {n : ℕ} {w : GW n} {pu pu' : Config n} {j : Fin n} {x : P} {c : GCol}
    {ph : APh GCol} {k : ℕ} (h : w.RI pu j x c ph k) (hA : j ∈ w.A → k ≤ 1) (hU : pu' j = pu j) :
    w.RI pu' j x c ph k := by
  cases h with
  | idle hc hx => exact .idle hc (hx.change hA hU)
  | pend hc hc' hl hx hy =>
    exact .pend hc hc' hl (hx.change (fun h => hl.trans (hA h)) hU) (hy.change hA hU)
  | move hc hx => exact .move hc (hx.change hA hU)

/-- **One event** keeps the invariant and what is reached. -/
theorem GW.Inv.step {n : ℕ} {w : GW n} (hw : w.Ok) {pu : Config n} {s : ASt n GCol}
    (h : w.Inv pu s) (e : Ev n P) :
    (∃ pu', w.Inv pu' (s.next gRule w.f e)) ∧
    (∀ j, lv (s.col j) ≤ lv ((s.next gRule w.f e).col j)) ∧
    (∀ j m, Got m (s.col j) (s.ph j) →
      Got m ((s.next gRule w.f e).col j) ((s.next gRule w.f e).ph j)) := by
  classical
  by_cases H : ∃ i, e = .look i ∧ s.ph i = .idle
  · obtain ⟨i, rfl, hid⟩ := H
    have S := h.snap
    have hrest : w.Way pu i (lv (s.col i)) (s.pos i) (s.pos i) := by
      obtain ⟨k, h1, _⟩ := h i
      rw [hid] at h1
      cases h1 with
      | idle _ hx => exact hx
    have hL : ∃ nx, w.LR pu s.pos s.col i nx True := by
      have := lookAll hw S hrest (m := 0) (by decide) (fun _ _ => Nat.zero_le _)
        (fun _ _ => Nat.zero_le _)
      by_cases hi : i ∈ w.A
      · exact ⟨_, this.1 hi⟩
      · exact ⟨_, this.2 hi⟩
    obtain ⟨_, x, v, pu', h1, h2, h3, h4, h5, h6, _⟩ := hL
    have hstep : ∀ j, j ≠ i → ∀ k,
        w.RI pu j (s.pos j) (s.col j) (s.ph j) k →
        w.RI pu j ((s.next gRule w.f (.look i)).pos j) ((s.next gRule w.f (.look i)).col j)
          ((s.next gRule w.f (.look i)).ph j) k ∧
        lv (s.col j) ≤ lv ((s.next gRule w.f (.look i)).col j) ∧
        ∀ m, Got m (s.col j) (s.ph j) → Got m ((s.next gRule w.f (.look i)).col j)
          ((s.next gRule w.f (.look i)).ph j) := by
      intro j hj k hk
      refine hk.step ?_
      rcases next_robot gRule w.f s (.look i) j with h | ⟨h, _⟩ | h | h
      · exact Or.inl h
      · cases h; exact absurd rfl hj
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hme : (s.next gRule w.f (.look i)).col i = s.col i ∧
        (s.next gRule w.f (.look i)).pos i = s.pos i ∧
        (s.next gRule w.f (.look i)).ph i = .pend x (s.pos i + glo (w.f i) v) := by
      rcases next_robot gRule w.f s (.look i) i with ⟨_, h, _⟩ | ⟨_, _, h7, h8, h9⟩ |
        ⟨_, _, h, _⟩ | ⟨_, h, _⟩
      · exfalso
        have : (s.next gRule w.f (.look i)).ph i ≠ .idle := by simp [ASt.next, hid]
        exact this (h.trans hid)
      · refine ⟨h7, h8, ?_⟩
        have : out gRule (w.f i) s i = (x, v) := h1
        rw [h9, this]
      · rw [hid] at h; cases h
      · rw [hid] at h; cases h
    have hlev : ∀ j, lv (s.col j) ≤ lv ((s.next gRule w.f (.look i)).col j) := fun j => by
      by_cases hj : j = i
      · rw [hj, hme.1]
      · exact (hstep j hj _ (h j).choose_spec.1).2.1
    refine ⟨⟨pu', fun j => ?_⟩, hlev, fun j m hm => ?_⟩
    · by_cases hj : j = i
      · subst hj
        refine ⟨lv x, ?_, h6.mono hlev le_rfl⟩
        rw [hme.1, hme.2.1, hme.2.2]
        refine .pend (S.role j) h3 h4 ?_ h5
        rcases h2 with rfl | ⟨h2, _⟩
        · exact hrest
        · rw [h2, hrest.low h2.le]; exact .s0 le_rfl
      · obtain ⟨k, h7, h8⟩ := h j
        have h9 := (hstep j hj k h7).1
        rcases h2 with rfl | ⟨h2, h10, h11⟩
        · exact ⟨k, h9, h8.mono hlev le_rfl⟩
        · refine ⟨k, h9.change (fun hjA => ?_) (h11 j hj), GW.Req.mono ?_ hlev le_rfl⟩
          · by_contra hk
            have := h8.a2 hjA (by omega) i h10
            omega
          · refine ⟨h8.r2, h8.a2, h8.a3, fun hj1 hj2 => ?_, h8.u5, h8.r9⟩
            have := (h8.u4 hj1 hj2).1 i h10
            omega
    · by_cases hj : j = i
      · subst hj
        rcases hm with hm | ⟨z, y, _, hm⟩
        · exact Or.inl (hm.trans (hlev j))
        · rw [hid] at hm; cases hm
      · exact (hstep j hj _ (h j).choose_spec.1).2.2 m hm
  · have hstep : ∀ j k, w.RI pu j (s.pos j) (s.col j) (s.ph j) k → _ := fun j k hk =>
      hk.step (x' := (s.next gRule w.f e).pos j) (c' := (s.next gRule w.f e).col j)
        (ph' := (s.next gRule w.f e).ph j) (by
          rcases next_robot gRule w.f s e j with h | ⟨h, h', _⟩ | h | h
          · exact Or.inl h
          · exact absurd ⟨j, h, h'⟩ H
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h))
    have hlev := fun j => (hstep j _ (h j).choose_spec.1).2.1
    refine ⟨⟨pu, fun j => ?_⟩, hlev, fun j => (hstep j _ (h j).choose_spec.1).2.2⟩
    obtain ⟨k, h7, h8⟩ := h j
    exact ⟨k, (hstep j k h7).1, h8.mono hlev le_rfl⟩

/-- A robot that looks commits to what its row reaches. -/
theorem GW.LR.got {n : ℕ} {w : GW n} {pu : Config n} {s : ASt n GCol} {i : Fin n} {nx : ℕ}
    (h : w.LR pu s.pos s.col i nx True) (hid : s.ph i = .idle) :
    Got nx ((s.next gRule w.f (.look i)).col i) ((s.next gRule w.f (.look i)).ph i) := by
  obtain ⟨x, v, _, h1, _, _, _, _, _, h2⟩ := h
  rcases next_robot gRule w.f s (.look i) i with ⟨_, h, _⟩ | ⟨_, _, _, _, h9⟩ |
    ⟨_, _, h, _⟩ | ⟨_, h, _⟩
  · exfalso
    have : (s.next gRule w.f (.look i)).ph i ≠ .idle := by simp [ASt.next, hid]
    exact this (h.trans hid)
  · have : out gRule (w.f i) s i = (x, v) := h1
    rw [this] at h9
    exact Or.inr ⟨x, _, h2 trivial, h9⟩
  · rw [hid] at h; cases h
  · rw [hid] at h; cases h

/-- The invariant holds at the start. -/
theorem GW.inv_start {n : ℕ} {w : GW n} {s : ASt n GCol} (hc : w.c = s.pos)
    (hq : Quiet (true, 0) s) : w.Inv s.pos s := by
  intro i
  obtain ⟨h1, h2⟩ := hq i
  have hr : w.Role i (true, 0) := ⟨fun h => absurd h (by decide), fun _ => rfl⟩
  have hx : w.Way s.pos i (lv (true, 0)) (s.pos i) (s.pos i) := by
    rw [← hc]; exact .s0 (by decide)
  refine ⟨lv (true, 0), ?_, fun h => absurd h (by decide), fun _ h => absurd h (by decide),
    fun _ h => absurd h (by decide), fun _ h => absurd h (by decide),
    fun _ h => absurd h (by decide), fun h => absurd h (by decide)⟩
  rw [h1]
  rcases h2 with h2 | h2 | h2 <;> rw [h2]
  · exact .idle hr hx
  · exact .pend hr hr le_rfl hx hx
  · exact .move hr hx

/-- The invariant holds during the whole phase. -/
theorem GW.inv_run {n : ℕ} {w : GW n} (hw : w.Ok) (s₀ : ASt n GCol) (ev : ℕ → Ev n P)
    (hc : w.c = s₀.pos) (hq : Quiet (true, 0) s₀) (t : ℕ) :
    ∃ pu, w.Inv pu (arun gRule w.f s₀ ev t) := by
  induction t with
  | zero => exact ⟨_, GW.inv_start hc hq⟩
  | succ t ih =>
    obtain ⟨pu, h⟩ := ih
    exact (h.step hw (ev t)).1

/-- **The end**: a robot with the last colour that sees only the last colour. -/
theorem GW.Inv.exit {n : ℕ} {w : GW n} (hw : w.Ok) {pu : Config n} {s : ASt n GCol}
    (h : w.Inv pu s) {i : Fin n} (hi : s.col i = (true, 9))
    (hs : ∀ j, SeesOpaque s.pos i j → s.col j = (true, 9)) :
    Quiet (true, 9) s ∧ IsRegularPolygon s.pos := by
  classical
  have S := h.snap
  have h8 : ∀ j, 8 ≤ lv (s.col j) := (S.req i).r9 (by rw [hi]; decide)
  have ht : s.pos = w.t := funext fun j => (S.way j).choose_spec.high (h8 j)
  have hall : ∀ j, s.col j = (true, 9) := fun j => by
    by_cases hij : j = i
    · rw [hij, hi]
    refine hs j fun l hli hlj hl => ?_
    rw [ht] at hl
    have := gp_open_dist hl (fun h => hij (hw.t_inj h).symm) (hw.dist_t i).le (hw.dist_t j).le
    rw [hw.dist_t] at this
    exact lt_irrefl _ this
  refine ⟨fun j => ⟨hall j, ?_⟩, ?_⟩
  · obtain ⟨k, h1, _⟩ := h j
    have hc := hall j
    have hp : s.pos j = w.t j := congrFun ht j
    generalize s.pos j = x at h1 hp
    generalize s.col j = c at h1 hc
    generalize s.ph j = ph at h1
    subst hc
    cases h1 with
    | idle => exact Or.inl rfl
    | pend _ hc' hl _ hy =>
      have h9 : lv _ = 9 := le_antisymm (lv_le _) hl
      have h2 := hy.done.high (by omega)
      rw [col_eq (hc'.2 (Or.inr h9)) (k := 9) h9, h2, hp]
      exact Or.inr (Or.inl rfl)
    | move _ hx =>
      have h2 := hx.done.high (by decide)
      rw [h2, hp]
      exact Or.inr (Or.inr rfl)
  · rw [ht]
    exact Plan.regular (by have := hw.n7; omega) hw.inj hw.hr hw.plan

/-- **From a circle to the regular polygon**, at least seven robots, not all equivalent. -/
theorem general_phase :
    Solvable (fun n c => OnCircle n c ∧ 7 ≤ n ∧ ¬ AllEquivalent (pts c)) Regular := by
  refine ⟨GCol, inferInstance, gRule, (true, 0), (true, 9), 14, by decide, fun V => rfl, ?_, ?_⟩
  · rintro n _ f s₀ ev hq ⟨h1, h2, h3⟩ t i hi hsee
    obtain ⟨w, hc, rfl, hw⟩ := GW.exists f h1 h2 h3
    obtain ⟨pu, I⟩ := GW.inv_run hw s₀ ev hc hq t
    exact I.exit hw hi hsee
  · rintro n _ f s₀ ev hq ⟨h1, h2, h3⟩ s T hep
    obtain ⟨w, hc, rfl, hw⟩ := GW.exists f h1 h2 h3
    have I := GW.inv_run hw s₀ ev hc hq
    set σ := arun gRule w.f s₀ ev with hσ
    have next : ∀ t, σ (t + 1) = (σ t).next gRule w.f (ev t) := fun t => rfl
    have mono : ∀ i t t', t ≤ t' → lv ((σ t).col i) ≤ lv ((σ t').col i) := by
      intro i t t' htt
      induction t', htt using Nat.le_induction with
      | base => exact le_rfl
      | succ t' _ ih =>
        obtain ⟨pu, h⟩ := I t'
        exact ih.trans ((h.step hw (ev t')).2.1 i)
    have keep : ∀ m i t t', t ≤ t' → Got m ((σ t).col i) ((σ t).ph i) →
        Got m ((σ t').col i) ((σ t').ph i) := by
      intro m i t t' htt h
      induction t', htt using Nat.le_induction with
      | base => exact h
      | succ t' _ ih =>
        obtain ⟨pu, h⟩ := I t'
        exact (h.step hw (ev t')).2.2 i m ih
    have stage : ∀ m < 14, ∀ u v, AEpoch σ ev u v →
        ((∀ a ∈ w.A, tA m ≤ lv ((σ u).col a)) ∧ ∀ a, a ∉ w.A → tU m ≤ lv ((σ u).col a)) →
        (∀ a ∈ w.A, tA (m + 1) ≤ lv ((σ v).col a)) ∧
          ∀ a, a ∉ w.A → tU (m + 1) ≤ lv ((σ v).col a) := by
      rintro m hm u v ⟨_, h⟩ ⟨hA, hU⟩
      have key : ∀ i nx, (∀ a, u ≤ a → ev a = .look i → (σ a).ph i = .idle →
          Got nx ((σ (a + 1)).col i) ((σ (a + 1)).ph i)) → nx ≤ lv ((σ v).col i) := by
        intro i nx hlook
        obtain ⟨a, b, h1, h2, h3, ⟨h4, h5⟩, h6, y, h7⟩ := h i
        have hab : a + 1 ≤ b := by
          rcases Nat.lt_or_ge a b with h | h
          · exact h
          · rw [le_antisymm h2 h, h7] at h5; cases h5
        rcases keep nx i _ _ hab (hlook a h1 h4 h5) with h8 | ⟨z, _, _, h8⟩
        · exact h8.trans (mono i b v h3.le)
        · rw [h7] at h8; cases h8
      have row : ∀ i a, u ≤ a → (σ a).ph i = .idle → ∃ pu,
          (i ∈ w.A → w.LR pu (σ a).pos (σ a).col i (tA (m + 1)) True) ∧
          (i ∉ w.A → w.LR pu (σ a).pos (σ a).col i (tU (m + 1)) True) := by
        intro i a ha hid
        obtain ⟨pu, h⟩ := I a
        refine ⟨pu, lookAll hw h.snap ?_ hm (fun j hj => (hA j hj).trans (mono j u a ha))
          fun j hj => (hU j hj).trans (mono j u a ha)⟩
        obtain ⟨k, h1, _⟩ := h i
        rw [hid] at h1
        cases h1 with
        | idle _ hx => exact hx
      refine ⟨fun i hi => key i _ fun a ha h1 h2 => ?_, fun i hi => key i _ fun a ha h1 h2 => ?_⟩
      · obtain ⟨pu, h3, _⟩ := row i a ha h2
        rw [next, h1]
        exact (h3 hi).got h2
      · obtain ⟨pu, _, h3⟩ := row i a ha h2
        rw [next, h1]
        exact (h3 hi).got h2
    have run : ∀ k m s, m + k = 14 → AEpochs σ ev k s T →
        ((∀ a ∈ w.A, tA m ≤ lv ((σ s).col a)) ∧ ∀ a, a ∉ w.A → tU m ≤ lv ((σ s).col a)) →
        ∀ i, 9 ≤ lv ((σ T).col i) := by
      intro k
      induction k with
      | zero =>
        intro m s hm hs h i
        obtain rfl : m = 14 := hm
        refine le_trans ?_ (mono i s T hs)
        by_cases hi : i ∈ w.A
        · exact h.1 i hi
        · exact h.2 i hi
      | succ k ih =>
        rintro m s hm ⟨u, hu, hs⟩ h
        exact ih (m + 1) u (by omega) hs (stage m (by omega) s u hu h)
    intro i
    have h9 := run 14 0 s rfl hep ⟨fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩ i
    obtain ⟨pu, h⟩ := I T
    have h9' : lv ((σ T).col i) = 9 := le_antisymm (lv_le _) h9
    exact col_eq ((h.snap.role i).2 (Or.inr h9')) (k := 9) h9'

end MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant
