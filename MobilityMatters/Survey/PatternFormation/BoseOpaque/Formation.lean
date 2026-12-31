module

public import MobilityMatters.Survey.PatternFormation.BoseOpaque.Protocol

@[expose] public section

/-!
Phase 3: pattern formation from a leader configuration ([Bose2021Opaque] §5.2 Alg 4, Lemma 8 and Thm 6).

Subtask of hub task 932 ([Bose2021Opaque] Thm 7, sufficiency). Status: PROVED (`leader_forms`; axioms `propext`, `Classical.choice`, `Quot.sound`).

Design (scale-invariant half-plane parabola algorithm, avoiding Lemma 9's staging collisions and
occlusions):
- Uses only four colours `{off, terminal, leader, done}` (never `candidate` or `symmetry`), so
  `usePhaseTwo` is always false and any `off` robot hidden from the leader `a` stays via `phaseOne`.
- Stage 1 (anchor): the unique global lex-min `off` robot `r₁` (by agreed coordinate `1`, then
  `|· 0 - A 0|`) moves to `S₁ = (A 0 - σ u, A 1 + u)` with `u = (r₁ 1 - A 1) / 4` and light
  `terminal`. While `r₁` is in flight, `stageFunc > 0` prevents any other robot from waking.
- Stage 2 (parabola staging): remaining `off` robots move one by one (global lex-min) with light
  `terminal` onto the strictly convex parabola `S_k = (A 0 - σ u k, A 1 + u (1 + (k² - 1) / n²))`
  (`1 ≤ k < n`) in the `-σ` half-plane, strictly below all remaining `off` robots.
- Stage 3 (target placement): `F` is normalised into `[5/4, 7/4]²` and shifted vertically by a
  deterministic `H_F ≥ 5` so no two targets `T_i, T_j` are collinear with `A` or any `S_k`.
  Robots `S_{n-1}` down to `S₁` move strictly sequentially to `(done, T_k)`, each waiting until
  `M = {S₁, ..., S_k}` and `{T_{k+1}, ..., T_{n-1}} ⊆ D`.
- Stage 4 (leader placement): `a` waits until all `n - 1` `done` robots occupy `T₁..T_{n-1}`,
  recovers `(σ, u)` uniquely, and moves to `(done, T₀)`. All robots then have light `done` at a
  configuration similar to `F` and stop forever (`GoalTerminating`).
-/

namespace MobilityMatters.Survey.PatternFormation.BoseOpaque

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs


/-! ### 1. Frames that preserve the agreed axis -/

open Classical in
noncomputable def AxF (Fr : Frame) : Prop := Fr.R 0 1 = 0 ∧ Fr.R 1 1 = 1

open Classical in
private theorem axF_R10 {Fr : Frame} (h : AxF Fr) : Fr.R 1 0 = 0 := by
  have := congrFun (congrFun Fr.orthogonal 0) 1
  simpa [Matrix.mul_apply, Fin.sum_univ_two, h.1, h.2] using this

open Classical in
private theorem axF_sign {Fr : Frame} (h : AxF Fr) : Fr.R 0 0 = 1 ∨ Fr.R 0 0 = -1 := by
  have := congrFun (congrFun Fr.orthogonal 0) 0
  have h2 : Fr.R 0 0 * Fr.R 0 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, axF_R10 h] using this
  exact mul_self_eq_one_iff.1 h2

open Classical in
private theorem loc0 {Fr : Frame} (h : AxF Fr) (x : P) :
    (Fr.toLocal x) 0 = Fr.scale * (Fr.R 0 0 * (x 0 - Fr.origin 0)) := by
  simp [Frame.toLocal, h.1]

open Classical in
private theorem loc1 {Fr : Frame} (h : AxF Fr) (x : P) :
    (Fr.toLocal x) 1 = Fr.scale * (x 1 - Fr.origin 1) := by
  simp [Frame.toLocal, h.2, axF_R10 h]

open Classical in
private theorem glob0 {Fr : Frame} (h : AxF Fr) (u : P) :
    (Fr.toGlobal u) 0 = Fr.origin 0 + Fr.scale⁻¹ * (Fr.R 0 0 * u 0) := by
  simp [Frame.toGlobal, axF_R10 h]

open Classical in
private theorem glob1 {Fr : Frame} (h : AxF Fr) (u : P) :
    (Fr.toGlobal u) 1 = Fr.origin 1 + Fr.scale⁻¹ * u 1 := by
  simp [Frame.toGlobal, h.1, h.2]

open Classical in
private theorem pt2_zero (a b : ℝ) : (!₂[a, b] : P) 0 = a := by simp

private theorem pt2_one (a b : ℝ) : (!₂[a, b] : P) 1 = b := by simp

private theorem toLocal_inj (Fr : Frame) {x y : P} (h : Fr.toLocal x = Fr.toLocal y) : x = y := by
  rw [← Fr.toGlobal_toLocal x, h, Fr.toGlobal_toLocal]

/-! ### 2. Segments and opaque visibility -/

open Classical in
private theorem dist_lt_of_openSegment {x y z : P} (hxy : x ≠ y) (hz : z ∈ openSegment ℝ x y) :
    dist x z < dist x y := by
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hz
  have hα' : α = 1 - β := by linarith
  subst hα'
  have e : x - ((1 - β) • x + β • y) = β • (x - y) := by module
  rw [dist_eq_norm, dist_eq_norm, e, norm_smul, Real.norm_of_nonneg hβ.le]
  have : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  nlinarith

open Classical in
private theorem seg_coord {x y z : P} (hz : z ∈ segment ℝ x y) :
    ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ ∀ i : Fin 2, z i = (1 - β) * x i + β * y i := by
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hz
  have hα' : α = 1 - β := by linarith
  subst hα'
  refine ⟨β, hβ, by linarith, fun i => ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

open Classical in
private theorem openSeg_coord {x y z : P} (hz : z ∈ openSegment ℝ x y) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∀ i : Fin 2, z i = (1 - β) * x i + β * y i := by
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hz
  have hα' : α = 1 - β := by linarith
  subst hα'
  refine ⟨β, hβ, by linarith, fun i => ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

open Classical in
/-- Collinearity determinant of `(a, b, c)` vanishes when `c ∈ openSegment ℝ a b`. -/
private theorem det_eq_zero_of_openSegment {a b c : P} (hc : c ∈ openSegment ℝ a b) :
    (b 0 - a 0) * (c 1 - a 1) = (b 1 - a 1) * (c 0 - a 0) := by
  obtain ⟨β, -, -, h⟩ := openSeg_coord hc
  rw [h 0, h 1]
  ring

open Classical in
private theorem det_eq_zero_of_segment {a b c : P} (hc : c ∈ segment ℝ a b) :
    (b 0 - a 0) * (c 1 - a 1) = (b 1 - a 1) * (c 0 - a 0) := by
  obtain ⟨β, -, -, h⟩ := seg_coord hc
  rw [h 0, h 1]
  ring

open Classical in
/-- From robot `j`, the robot nearest to `j` on the segment towards `k` is in sight. -/
private theorem near_visible {n : ℕ} (c : Config n) (hc : Function.Injective c) (j k : Fin n)
    (hkj : k ≠ j) : ∃ l, l ≠ j ∧ SeesOpaque c j l ∧ c l ∈ segment ℝ (c j) (c k) := by
  set S := Finset.univ.filter (fun l => l ≠ j ∧ c l ∈ segment ℝ (c j) (c k)) with hS
  have hne : S.Nonempty := ⟨k, by simp [S, hkj, right_mem_segment]⟩
  obtain ⟨l, hl, hmin⟩ := S.exists_min_image (fun l => dist (c j) (c l)) hne
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hl
  refine ⟨l, hl.1, ?_, hl.2⟩
  intro l' hl'j hl'l hmem
  have hseg : c l' ∈ segment ℝ (c j) (c k) :=
    (convex_segment _ _).segment_subset (left_mem_segment _ _ _) hl.2
      (openSegment_subset_segment _ _ _ hmem)
  have h1 := hmin l' (by simp [S, hl'j, hseg])
  have h2 := dist_lt_of_openSegment (fun h => hl.1 (hc h).symm) hmem
  linarith

open Classical in
/-- Even without injectivity of `c`, if `c k ≠ c j`, the nearest robot with `c l ≠ c j`
on `[c j, c k]` is in sight of `j`. -/
private theorem near_visible_ne {n : ℕ} (c : Config n) (j k : Fin n) (hck : c k ≠ c j) :
    ∃ l, l ≠ j ∧ c l ≠ c j ∧ SeesOpaque c j l ∧ c l ∈ segment ℝ (c j) (c k) := by
  set S := Finset.univ.filter (fun l => c l ≠ c j ∧ c l ∈ segment ℝ (c j) (c k)) with hS
  have hne : S.Nonempty := ⟨k, by simp [S, hck, right_mem_segment]⟩
  obtain ⟨l, hl, hmin⟩ := S.exists_min_image (fun l => dist (c j) (c l)) hne
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hl
  have hlj : l ≠ j := fun h => hl.1 (by rw [h])
  refine ⟨l, hlj, hl.1, ?_, hl.2⟩
  intro l' hl'j hl'l hmem
  have hne' : c l' ≠ c j := by
    intro heq
    obtain ⟨β, hβ0, hβ1, hc⟩ := openSeg_coord hmem
    have h0 : c l 0 = c j 0 := by have := hc 0; rw [heq] at this; nlinarith
    have h1 : c l 1 = c j 1 := by have := hc 1; rw [heq] at this; nlinarith
    exact hl.1 (by ext i; fin_cases i <;> assumption)
  have hseg : c l' ∈ segment ℝ (c j) (c k) :=
    (convex_segment _ _).segment_subset (left_mem_segment _ _ _) hl.2
      (openSegment_subset_segment _ _ _ hmem)
  have h1 := hmin l' (by simp [S, hne', hseg])
  have h2 := dist_lt_of_openSegment hl.1.symm hmem
  linarith

/-! ### 3. Pattern normalisation and non-collinear shift `H_F` -/

open Classical in
noncomputable def minCoord (S : Finset P) (d : Fin 2) : ℝ :=
  if h : S.Nonempty then S.inf' h (fun p => p d) else 0

open Classical in
noncomputable def maxCoord (S : Finset P) (d : Fin 2) : ℝ :=
  if h : S.Nonempty then S.sup' h (fun p => p d) else 0

open Classical in
noncomputable def patSpan (F : Multiset P) : ℝ :=
  let S := F.toFinset
  max (maxCoord S 0 - minCoord S 0) (maxCoord S 1 - minCoord S 1) + 1

open Classical in
private theorem patSpan_ge_one (F : Multiset P) : 1 ≤ patSpan F := by
  unfold patSpan
  by_cases h : F.toFinset.Nonempty
  · rcases h with ⟨p, hp⟩
    have hne : F.toFinset.Nonempty := ⟨p, hp⟩
    have h0 : minCoord F.toFinset 0 ≤ maxCoord F.toFinset 0 := by
      simp only [minCoord, maxCoord, hne, dite_true]
      exact (Finset.inf'_le (fun x : P => x 0) hp).trans (Finset.le_sup' (fun x : P => x 0) hp)
    have : 0 ≤ max (maxCoord F.toFinset 0 - minCoord F.toFinset 0)
        (maxCoord F.toFinset 1 - minCoord F.toFinset 1) :=
      le_max_of_le_left (by linarith)
    linarith
  · simp [minCoord, maxCoord, h]

open Classical in
private theorem patSpan_pos (F : Multiset P) : 0 < patSpan F :=
  lt_of_lt_of_le zero_lt_one (patSpan_ge_one F)

open Classical in
/-- Affine normalisation mapping every point of `F` into `[5/4, 7/4]²`. -/
noncomputable def normPt (F : Multiset P) (p : P) : P :=
  let S := F.toFinset
  let sp := patSpan F
  !₂[(p 0 - minCoord S 0) / (2 * sp) + 5 / 4,
     (p 1 - minCoord S 1) / (2 * sp) + 5 / 4]

open Classical in
private theorem normPt_bounds (F : Multiset P) {p : P} (hp : p ∈ F.toFinset) :
    (5 : ℝ) / 4 ≤ normPt F p 0 ∧ normPt F p 0 ≤ 7 / 4 ∧
    (5 : ℝ) / 4 ≤ normPt F p 1 ∧ normPt F p 1 ≤ 7 / 4 := by
  have hne : F.toFinset.Nonempty := ⟨p, hp⟩
  have hsp : 0 < patSpan F := patSpan_pos F
  have h0lo : minCoord F.toFinset 0 ≤ p 0 := by
    simp only [minCoord, hne, dite_true]; exact Finset.inf'_le (fun x : P => x 0) hp
  have h0hi : p 0 ≤ maxCoord F.toFinset 0 := by
    simp only [maxCoord, hne, dite_true]; exact Finset.le_sup' (fun x : P => x 0) hp
  have h1lo : minCoord F.toFinset 1 ≤ p 1 := by
    simp only [minCoord, hne, dite_true]; exact Finset.inf'_le (fun x : P => x 1) hp
  have h1hi : p 1 ≤ maxCoord F.toFinset 1 := by
    simp only [maxCoord, hne, dite_true]; exact Finset.le_sup' (fun x : P => x 1) hp
  have hs0 : maxCoord F.toFinset 0 - minCoord F.toFinset 0 ≤ patSpan F := by
    unfold patSpan; linarith [le_max_left (maxCoord F.toFinset 0 - minCoord F.toFinset 0)
      (maxCoord F.toFinset 1 - minCoord F.toFinset 1)]
  have hs1 : maxCoord F.toFinset 1 - minCoord F.toFinset 1 ≤ patSpan F := by
    unfold patSpan; linarith [le_max_right (maxCoord F.toFinset 0 - minCoord F.toFinset 0)
      (maxCoord F.toFinset 1 - minCoord F.toFinset 1)]
  simp only [normPt, pt2_zero, pt2_one]
  have hd0 : 0 ≤ (p 0 - minCoord F.toFinset 0) / (2 * patSpan F) :=
    div_nonneg (by linarith) (by linarith)
  have hu0 : (p 0 - minCoord F.toFinset 0) / (2 * patSpan F) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hd1 : 0 ≤ (p 1 - minCoord F.toFinset 1) / (2 * patSpan F) :=
    div_nonneg (by linarith) (by linarith)
  have hu1 : (p 1 - minCoord F.toFinset 1) / (2 * patSpan F) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

open Classical in
private theorem normPt_inj (F : Multiset P) : Function.Injective (normPt F) := by
  intro p q h
  have hsp : (2 * patSpan F) ≠ 0 := by linarith [patSpan_pos F]
  have h0 : p 0 = q 0 := by
    have := congrArg (fun z : P => z 0) h
    simp only [normPt, pt2_zero] at this
    have hdiv : (p 0 - minCoord F.toFinset 0) / (2 * patSpan F) =
        (q 0 - minCoord F.toFinset 0) / (2 * patSpan F) := by linarith
    have hsub : p 0 - minCoord F.toFinset 0 = q 0 - minCoord F.toFinset 0 :=
      (div_left_inj' hsp).mp hdiv
    linarith
  have h1 : p 1 = q 1 := by
    have := congrArg (fun z : P => z 1) h
    simp only [normPt, pt2_one] at this
    have hdiv : (p 1 - minCoord F.toFinset 1) / (2 * patSpan F) =
        (q 1 - minCoord F.toFinset 1) / (2 * patSpan F) := by linarith
    have hsub : p 1 - minCoord F.toFinset 1 = q 1 - minCoord F.toFinset 1 :=
      (div_left_inj' hsp).mp hdiv
    linarith
  ext i; fin_cases i <;> assumption

open Classical in
/-- Canonical enumeration of the points of `F` when `F.Nodup`, mapped through `normPt`. -/
noncomputable def patRaw (F : Multiset P) (k : Fin F.card) : P :=
  if h : F.toFinset.card = F.card then
    (F.toFinset.equivFin.symm (k.cast h.symm)).val
  else 0

open Classical in
noncomputable def patPts (F : Multiset P) (k : Fin F.card) : P :=
  normPt F (patRaw F k)

open Classical in
private theorem patRaw_mem {F : Multiset P} (hnd : F.Nodup) (k : Fin F.card) :
    patRaw F k ∈ F.toFinset := by
  have hc : F.toFinset.card = F.card := Multiset.toFinset_card_of_nodup hnd
  simp only [patRaw, hc, dite_true]
  exact (F.toFinset.equivFin.symm (k.cast hc.symm)).property

open Classical in
private theorem patRaw_inj {F : Multiset P} (hnd : F.Nodup) : Function.Injective (patRaw F) := by
  have hc : F.toFinset.card = F.card := Multiset.toFinset_card_of_nodup hnd
  intro i j hij
  simp only [patRaw, hc, dite_true] at hij
  have h1 : F.toFinset.equivFin.symm (i.cast hc.symm) =
      F.toFinset.equivFin.symm (j.cast hc.symm) := Subtype.ext hij
  have h2 := F.toFinset.equivFin.symm.injective h1
  exact Fin.ext (by simpa using congrArg Fin.val h2)

open Classical in
private theorem patPts_inj {F : Multiset P} (hnd : F.Nodup) : Function.Injective (patPts F) :=
  (normPt_inj F).comp (patRaw_inj hnd)

open Classical in
private theorem patPts_bounds {F : Multiset P} (hnd : F.Nodup) (k : Fin F.card) :
    (5 : ℝ) / 4 ≤ patPts F k 0 ∧ patPts F k 0 ≤ 7 / 4 ∧
    (5 : ℝ) / 4 ≤ patPts F k 1 ∧ patPts F k 1 ≤ 7 / 4 :=
  normPt_bounds F (patRaw_mem hnd k)

open Classical in
private theorem patRaw_map {F : Multiset P} (hnd : F.Nodup) :
    Finset.univ.val.map (patRaw F) = F := by
  have hc : F.toFinset.card = F.card := Multiset.toFinset_card_of_nodup hnd
  have hnodup : (Finset.univ.val.map (patRaw F)).Nodup :=
    Finset.univ.nodup.map (patRaw_inj hnd)
  apply (Multiset.Nodup.ext hnodup hnd).mpr
  intro x
  rw [Multiset.mem_map]
  constructor
  · rintro ⟨k, -, rfl⟩
    exact Multiset.mem_toFinset.mp (patRaw_mem hnd k)
  · intro hx
    have hxm : x ∈ F.toFinset := Multiset.mem_toFinset.mpr hx
    let k : Fin F.card := (F.toFinset.equivFin ⟨x, hxm⟩).cast hc
    refine ⟨k, Finset.mem_val.mpr (Finset.mem_univ k), ?_⟩
    simp only [patRaw, hc, dite_true]
    have hcast : k.cast hc.symm = F.toFinset.equivFin ⟨x, hxm⟩ := Fin.ext rfl
    rw [hcast, Equiv.symm_apply_apply]

open Classical in
/-- Normalized reference point `k = 0` is `(0, 0)` (leader); `k ≥ 1` is `S_k` in unit coords. -/
noncomputable def normRef (n : ℕ) (k : ℕ) : P :=
  if k = 0 then !₂[0, 0]
  else !₂[-(k : ℝ), 1 + ((k : ℝ)^2 - 1) / (n : ℝ)^2]

open Classical in
/-- The single `H` that would make `normRef n r`, `(q_i.0, H + q_i.1)`, `(q_j.0, H + q_j.1)`
collinear (when `q_i.0 ≠ q_j.0`), or `0` otherwise. -/
noncomputable def badShift (F : Multiset P) (r i j : Fin F.card) : ℝ :=
  let R := normRef F.card r.val
  let qi := patPts F i
  let qj := patPts F j
  if qi 0 = qj 0 then 0
  else ((qj 0 - R 0) * (qi 1 - R 1) - (qi 0 - R 0) * (qj 1 - R 1)) / (qi 0 - qj 0)

open Classical in
/-- Deterministic vertical shift `H_F ≥ 5` avoiding all ray collinearities from `A` and `S_k`. -/
noncomputable def shiftH (F : Multiset P) : ℝ :=
  5 + ∑ r : Fin F.card, ∑ i : Fin F.card, ∑ j : Fin F.card, |badShift F r i j|

open Classical in
private theorem shiftH_ge_five (F : Multiset P) : 5 ≤ shiftH F := by
  unfold shiftH
  have h0 : 0 ≤ ∑ r : Fin F.card, ∑ i : Fin F.card, ∑ j : Fin F.card, |badShift F r i j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith

open Classical in
private theorem shiftH_ne_badShift (F : Multiset P) (r i j : Fin F.card) :
    shiftH F ≠ badShift F r i j := by
  have h1 : |badShift F r i j| ≤
      ∑ j' : Fin F.card, |badShift F r i j'| :=
    Finset.single_le_sum (f := fun j' => |badShift F r i j'|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have h2 : (∑ j' : Fin F.card, |badShift F r i j'|) ≤
      ∑ i' : Fin F.card, ∑ j' : Fin F.card, |badShift F r i' j'| :=
    Finset.single_le_sum (f := fun i' => ∑ j' : Fin F.card, |badShift F r i' j'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h3 : (∑ i' : Fin F.card, ∑ j' : Fin F.card, |badShift F r i' j'|) ≤
      ∑ r' : Fin F.card, ∑ i' : Fin F.card, ∑ j' : Fin F.card, |badShift F r' i' j'| :=
    Finset.single_le_sum (f := fun r' => ∑ i' : Fin F.card, ∑ j' : Fin F.card, |badShift F r' i' j'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ r)
  have h4 : badShift F r i j ≤ |badShift F r i j| := le_abs_self _
  unfold shiftH
  linarith

open Classical in
/-- No two distinct normalised targets `(q_i 0, H_F + q_i 1)` and `(q_j 0, H_F + q_j 1)`
are collinear with `normRef F.card r.val`. -/
private theorem shiftH_det_ne_zero {F : Multiset P} (hnd : F.Nodup) (r i j : Fin F.card) (hij : i ≠ j) :
    let R := normRef F.card r.val
    let qi := patPts F i
    let qj := patPts F j
    (qi 0 - R 0) * (shiftH F + qj 1 - R 1) ≠ (qj 0 - R 0) * (shiftH F + qi 1 - R 1) := by
  intro R qi qj heq
  by_cases hx : qi 0 = qj 0
  · have hpos : 0 < qi 0 - R 0 := by
      have hb := (patPts_bounds hnd i).1
      have hR : R 0 ≤ 0 := by
        dsimp only [R, normRef]
        split_ifs
        · simp
        · simp only [Matrix.cons_val_zero]
          linarith [Nat.cast_nonneg (α := ℝ) r.val]
      linarith
    have hy : qi 1 = qj 1 := by
      rw [← hx] at heq
      have hsub : shiftH F + qj 1 - R 1 = shiftH F + qi 1 - R 1 :=
        mul_left_cancel₀ hpos.ne' heq
      linarith
    exact hij (patPts_inj hnd (by ext d; fin_cases d <;> assumption))
  · have hne : qi 0 - qj 0 ≠ 0 := sub_ne_zero.mpr hx
    have hbad : shiftH F = badShift F r i j := by
      dsimp only [badShift]
      split_ifs with h
      · exact absurd h hx
      · rw [eq_div_iff hne]; linarith
    exact shiftH_ne_badShift F r i j hbad

/-! ### 4. Parabola staging points `stagePt` and target points `targetPt` -/

open Classical in
noncomputable def stagePt (n : ℕ) (A : P) (σ u : ℝ) (k : ℕ) : P :=
  !₂[A 0 - σ * u * (k : ℝ), A 1 + u * (1 + ((k : ℝ)^2 - 1) / (n : ℝ)^2)]

open Classical in
noncomputable def targetPt (F : Multiset P) (A : P) (σ u : ℝ) (k : Fin F.card) : P :=
  !₂[A 0 + σ * u * patPts F k 0, A 1 + u * (shiftH F + patPts F k 1)]

open Classical in
private theorem stagePt_toLocal {Fr : Frame} (hax : AxF Fr) (n : ℕ) (A : P) (σ u : ℝ) (k : ℕ) :
    Fr.toLocal (stagePt n A σ u k) =
      stagePt n (Fr.toLocal A) (Fr.R 0 0 * σ) (Fr.scale * u) k := by
  ext d; fin_cases d
  · change (Fr.toLocal (stagePt n A σ u k)) 0 = (stagePt n (Fr.toLocal A) (Fr.R 0 0 * σ) (Fr.scale * u) k) 0
    simp only [loc0 hax, stagePt, pt2_zero, Matrix.cons_val_zero]
    ring
  · change (Fr.toLocal (stagePt n A σ u k)) 1 = (stagePt n (Fr.toLocal A) (Fr.R 0 0 * σ) (Fr.scale * u) k) 1
    simp only [loc1 hax, stagePt, pt2_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring

open Classical in
private theorem stagePt_toGlobal {Fr : Frame} (hax : AxF Fr) (n : ℕ) (A : P) (σ u : ℝ) (k : ℕ) :
    Fr.toGlobal (stagePt n (Fr.toLocal A) (Fr.R 0 0 * σ) (Fr.scale * u) k) =
      stagePt n A σ u k := by
  rw [← stagePt_toLocal hax, Fr.toGlobal_toLocal]

open Classical in
private theorem targetPt_toLocal {Fr : Frame} (hax : AxF Fr) (F : Multiset P) (A : P) (σ u : ℝ)
    (k : Fin F.card) :
    Fr.toLocal (targetPt F A σ u k) =
      targetPt F (Fr.toLocal A) (Fr.R 0 0 * σ) (Fr.scale * u) k := by
  ext d; fin_cases d
  · change (Fr.toLocal (targetPt F A σ u k)) 0 = (targetPt F (Fr.toLocal A) (Fr.R 0 0 * σ) (Fr.scale * u) k) 0
    simp only [loc0 hax, targetPt, pt2_zero, Matrix.cons_val_zero]
    ring
  · change (Fr.toLocal (targetPt F A σ u k)) 1 = (targetPt F (Fr.toLocal A) (Fr.R 0 0 * σ) (Fr.scale * u) k) 1
    simp only [loc1 hax, targetPt, pt2_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring

open Classical in
private theorem targetPt_toGlobal {Fr : Frame} (hax : AxF Fr) (F : Multiset P) (A : P) (σ u : ℝ)
    (k : Fin F.card) :
    Fr.toGlobal (targetPt F (Fr.toLocal A) (Fr.R 0 0 * σ) (Fr.scale * u) k) =
      targetPt F A σ u k := by
  rw [← targetPt_toLocal hax, Fr.toGlobal_toLocal]

open Classical in
private theorem stagePt_inj {n : ℕ} {A : P} {σ u : ℝ} (hσ : σ = 1 ∨ σ = -1) (hu : 0 < u) :
    Function.Injective (stagePt n A σ u) := by
  intro i j hij
  have h0 := congrArg (fun z : P => z 0) hij
  simp only [stagePt, pt2_zero] at h0
  have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hcast : (i : ℝ) = (j : ℝ) := by
    have : σ * u * (i : ℝ) = σ * u * (j : ℝ) := by linarith
    exact mul_left_cancel₀ (mul_ne_zero hσne hu.ne') this
  exact Nat.cast_injective hcast

open Classical in
private theorem targetPt_inj {F : Multiset P} (hnd : F.Nodup) {A : P} {σ u : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hu : 0 < u) : Function.Injective (targetPt F A σ u) := by
  intro i j hij
  have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have h0 : patPts F i 0 = patPts F j 0 := by
    have := congrArg (fun z : P => z 0) hij
    simp only [targetPt, pt2_zero] at this
    exact mul_left_cancel₀ (mul_ne_zero hσne hu.ne') (by linarith)
  have h1 : patPts F i 1 = patPts F j 1 := by
    have := congrArg (fun z : P => z 1) hij
    simp only [targetPt, pt2_one] at this
    have : shiftH F + patPts F i 1 = shiftH F + patPts F j 1 :=
      mul_left_cancel₀ hu.ne' (by linarith)
    linarith
  exact patPts_inj hnd (by ext d; fin_cases d <;> assumption)

open Classical in
private theorem stagePt_y_bounds {n : ℕ} (hn : 2 < n) {A : P} {σ u : ℝ} (hu : 0 < u)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    A 1 + u ≤ stagePt n A σ u k 1 ∧ stagePt n A σ u k 1 < A 1 + 2 * u := by
  simp only [stagePt, pt2_one]
  have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hknr : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
  have hlo : 0 ≤ ((k : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2 :=
    div_nonneg (by nlinarith) hn0.le
  have hhi : ((k : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2 < 1 := by
    rw [div_lt_one hn0]; nlinarith
  constructor <;> nlinarith

open Classical in
private theorem stagePt_y_strictMono {n : ℕ} (hn : 2 < n) {A : P} {σ u : ℝ} (hu : 0 < u)
    {i j : ℕ} (hij : i < j) :
    stagePt n A σ u i 1 < stagePt n A σ u j 1 := by
  simp only [stagePt, pt2_one]
  have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hijr : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  have hsq : (i : ℝ) ^ 2 < (j : ℝ) ^ 2 := by nlinarith
  have hdiv : ((i : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2 < ((j : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2 :=
    div_lt_div_of_pos_right (by linarith) hn0
  nlinarith

open Classical in
private theorem targetPt_y_gt_six {F : Multiset P} (hnd : F.Nodup) {A : P} {σ u : ℝ} (hu : 0 < u)
    (k : Fin F.card) : A 1 + 6 * u < targetPt F A σ u k 1 := by
  simp only [targetPt, pt2_one]
  have hH := shiftH_ge_five F
  have hy := (patPts_bounds hnd k).2.2.1
  nlinarith

open Classical in
/-- Similarity map sending `F` onto `{targetPt F A σ u k}`. -/
noncomputable def targetSim (F : Multiset P) (A : P) (σ u : ℝ) (p : P) : P :=
  !₂[A 0 + σ * u * normPt F p 0, A 1 + u * (shiftH F + normPt F p 1)]

open Classical in
private theorem targetSim_isSimilarity (F : Multiset P) (A : P) {σ u : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hu : 0 < u) : MobilityMatters.Specs.IsSimilarity (targetSim F A σ u) := by
  have hsp : 0 < patSpan F := patSpan_pos F
  refine ⟨u / (2 * patSpan F), by positivity, fun x y => ?_⟩
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hr : 0 ≤ u / (2 * patSpan F) := by positivity
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq, targetSim, normPt,
    PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hx :
      (A 0 + σ * u * ((x 0 - minCoord F.toFinset 0) / (2 * patSpan F) + 5 / 4) -
        (A 0 + σ * u * ((y 0 - minCoord F.toFinset 0) / (2 * patSpan F) + 5 / 4))) ^ 2 =
      (u / (2 * patSpan F)) ^ 2 * (x 0 - y 0) ^ 2 := by
    have : A 0 + σ * u * ((x 0 - minCoord F.toFinset 0) / (2 * patSpan F) + 5 / 4) -
        (A 0 + σ * u * ((y 0 - minCoord F.toFinset 0) / (2 * patSpan F) + 5 / 4)) =
        σ * (u / (2 * patSpan F) * (x 0 - y 0)) := by ring
    rw [this, mul_pow, mul_pow, hσ2, one_mul]
  have hy :
      (A 1 + u * (shiftH F + ((x 1 - minCoord F.toFinset 1) / (2 * patSpan F) + 5 / 4)) -
        (A 1 + u * (shiftH F + ((y 1 - minCoord F.toFinset 1) / (2 * patSpan F) + 5 / 4)))) ^ 2 =
      (u / (2 * patSpan F)) ^ 2 * (x 1 - y 1) ^ 2 := by
    have : A 1 + u * (shiftH F + ((x 1 - minCoord F.toFinset 1) / (2 * patSpan F) + 5 / 4)) -
        (A 1 + u * (shiftH F + ((y 1 - minCoord F.toFinset 1) / (2 * patSpan F) + 5 / 4))) =
        u / (2 * patSpan F) * (x 1 - y 1) := by ring
    rw [this, mul_pow]
  rw [sq_abs, sq_abs, sq_abs, sq_abs, hx, hy, ← mul_add, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hr]

open Classical in
private theorem similarTo_of_target_bijection {n : ℕ} {F : Multiset P}
    (hnd : F.Nodup) {A : P} {σ u : ℝ} (hσ : σ = 1 ∨ σ = -1) (hu : 0 < u)
    {pos : Config n} {π : Fin n ≃ Fin F.card}
    (hpos : ∀ i : Fin n, pos i = targetPt F A σ u (π i)) :
    MobilityMatters.Specs.SimilarTo pos F := by
  refine ⟨targetSim F A σ u, targetSim_isSimilarity F A hσ hu, ?_⟩
  have hmap : F.map (targetSim F A σ u) =
      (Finset.univ.val.map (patRaw F)).map (targetSim F A σ u) := by
    rw [patRaw_map hnd]
  rw [strongSnapshot, hmap, Multiset.map_map]
  have hcomp : targetSim F A σ u ∘ patRaw F = targetPt F A σ u := by
    funext k; rfl
  rw [hcomp]
  have hfun : pos = (targetPt F A σ u) ∘ π := funext hpos
  rw [hfun, ← Multiset.map_map]
  congr 1
  have hnd1 : (Finset.univ.val.map π).Nodup := Finset.univ.nodup.map π.injective
  have hnd2 : (Finset.univ : Finset (Fin F.card)).val.Nodup := Finset.univ.nodup
  apply (Multiset.Nodup.ext hnd1 hnd2).mpr
  intro k
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, iff_true]
  exact ⟨π.symm k, π.apply_symm_apply k⟩

/-! ### 5. Geometric non-collinearity and visibility lemmas -/

open Classical in
/-- No three points of `{stagePt n A σ u k | 1 ≤ k < n}` are collinear. -/
private theorem stagePt_not_mem_openSegment {n : ℕ} (hn : 2 < n) {A : P} {σ u : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hu : 0 < u) {i j k : ℕ} (hji : j ≠ i) (hjk : j ≠ k) :
    stagePt n A σ u j ∉ openSegment ℝ (stagePt n A σ u i) (stagePt n A σ u k) := by
  intro hmem
  have hdet := det_eq_zero_of_openSegment hmem
  simp only [stagePt, pt2_zero, pt2_one] at hdet
  have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hn0 : (n : ℝ) ^ 2 ≠ 0 := by positivity
  have hfactor :
      σ * u ^ 2 / (n : ℝ) ^ 2 * ((k : ℝ) - (i : ℝ)) * ((j : ℝ) - (i : ℝ)) *
        ((j : ℝ) - (k : ℝ)) = 0 := by
    have hid :
        (A 0 - σ * u * (k : ℝ) - (A 0 - σ * u * (i : ℝ))) *
          (A 1 + u * (1 + ((j : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2) -
            (A 1 + u * (1 + ((i : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2))) -
        (A 1 + u * (1 + ((k : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2) -
            (A 1 + u * (1 + ((i : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2))) *
          (A 0 - σ * u * (j : ℝ) - (A 0 - σ * u * (i : ℝ))) =
        -(σ * u ^ 2 / (n : ℝ) ^ 2 * ((k : ℝ) - (i : ℝ)) * ((j : ℝ) - (i : ℝ)) *
          ((j : ℝ) - (k : ℝ))) := by ring
    linarith
  have hcoeff : σ * u ^ 2 / (n : ℝ) ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero hσne (pow_ne_zero 2 hu.ne')) hn0
  have h1 : (k : ℝ) - (i : ℝ) = 0 ∨ (j : ℝ) - (i : ℝ) = 0 ∨ (j : ℝ) - (k : ℝ) = 0 := by
    rcases mul_eq_zero.mp hfactor with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd h'' hcoeff
        · exact Or.inl h''
      · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h)
  rcases h1 with h | h | h
  · have hik : k = i := Nat.cast_injective (sub_eq_zero.mp h)
    subst hik
    have hself : stagePt n A σ u j = stagePt n A σ u k := by
      simpa [openSegment_same] using hmem
    exact hji (stagePt_inj hσ hu hself)
  · exact hji (Nat.cast_injective (sub_eq_zero.mp h))
  · exact hjk (Nat.cast_injective (sub_eq_zero.mp h))

open Classical in
/-- No `stagePt j` lies on `openSegment ℝ A (stagePt k)` for `1 ≤ j, k < n`. -/
private theorem stagePt_not_mem_openSegment_leader {n : ℕ} (hn : 2 < n) {A : P} {σ u : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hu : 0 < u) {j k : ℕ}
    (hjn : j < n) (hkn : k < n) (hjk : j ≠ k) :
    stagePt n A σ u j ∉ openSegment ℝ A (stagePt n A σ u k) := by
  intro hmem
  have hdet := det_eq_zero_of_openSegment hmem
  simp only [stagePt, pt2_zero, pt2_one] at hdet
  have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hn0 : (n : ℝ) ^ 2 ≠ 0 := by positivity
  have hprod :
      σ * u ^ 2 / (n : ℝ) ^ 2 * ((j : ℝ) - (k : ℝ)) *
        ((n : ℝ) ^ 2 - 1 - (j : ℝ) * (k : ℝ)) = 0 := by
    have hid :
        (A 0 - σ * u * (k : ℝ) - A 0) *
          (A 1 + u * (1 + ((j : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2) - A 1) -
        (A 1 + u * (1 + ((k : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2) - A 1) *
          (A 0 - σ * u * (j : ℝ) - A 0) =
        σ * u ^ 2 / (n : ℝ) ^ 2 * ((j : ℝ) - (k : ℝ)) *
          ((n : ℝ) ^ 2 - 1 - (j : ℝ) * (k : ℝ)) := by
      field_simp [hn0]
      ring
    linarith
  have hcoeff : σ * u ^ 2 / (n : ℝ) ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero hσne (pow_ne_zero 2 hu.ne')) hn0
  have hjk' : (j : ℝ) - (k : ℝ) ≠ 0 := fun h => hjk (Nat.cast_injective (sub_eq_zero.mp h))
  have hbound : (j : ℝ) * (k : ℝ) < (n : ℝ) ^ 2 - 1 := by
    have hjr : (j : ℝ) ≤ (n : ℝ) - 1 := by
      have : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hjn
      linarith
    have hkr : (k : ℝ) ≤ (n : ℝ) - 1 := by
      have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hkn
      linarith
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    have hnr : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hnz : (n : ℝ) ^ 2 - 1 - (j : ℝ) * (k : ℝ) ≠ 0 := by linarith
  rcases mul_eq_zero.mp hprod with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · exact hcoeff h'
    · exact hjk' h'
  · exact hnz h

open Classical in
/-- No target `targetPt F A σ u j` (`j ≠ i`) lies on `segment ℝ R (targetPt F A σ u i)`
when `R = A` (`r = 0`) or `R = stagePt F.card A σ u r.val` (`r ≥ 1`). -/
private theorem targetPt_not_mem_segment_ref {F : Multiset P} (hnd : F.Nodup) {A : P} {σ u : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hu : 0 < u) (r i j : Fin F.card) (hij : i ≠ j) :
    let R := if r.val = 0 then A else stagePt F.card A σ u r.val
    targetPt F A σ u j ∉ segment ℝ R (targetPt F A σ u i) := by
  intro R hmem
  have hdet := det_eq_zero_of_segment hmem
  have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hR0 : R 0 = A 0 + σ * u * normRef F.card r.val 0 := by
    dsimp only [R, normRef]
    split_ifs
    · simp
    · simp only [stagePt, pt2_zero, Matrix.cons_val_zero]; ring
  have hR1 : R 1 = A 1 + u * normRef F.card r.val 1 := by
    dsimp only [R, normRef]
    split_ifs
    · simp
    · simp only [stagePt, pt2_one, Matrix.cons_val_one, Matrix.cons_val_zero]
  simp only [targetPt, pt2_zero, pt2_one, hR0, hR1] at hdet
  have hscaled :
      σ * u ^ 2 * ((patPts F i 0 - normRef F.card r.val 0) *
          (shiftH F + patPts F j 1 - normRef F.card r.val 1) -
        (patPts F j 0 - normRef F.card r.val 0) *
          (shiftH F + patPts F i 1 - normRef F.card r.val 1)) = 0 := by
    linarith
  have hcoeff : σ * u ^ 2 ≠ 0 := mul_ne_zero hσne (pow_ne_zero 2 hu.ne')
  have hzero := (mul_eq_zero.mp hscaled).resolve_left hcoeff
  exact shiftH_det_ne_zero hnd r i j hij (by linarith)

open Classical in
/-- No two distinct targets `targetPt i` and `targetPt j` lie on the same ray from `A`
(even at different positive scales `u, u'`). -/
private theorem targetPt_ray_unique {F : Multiset P} (hnd : F.Nodup) {A : P} {σ u u' : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hu : 0 < u) (hu' : 0 < u') (hcard : 0 < F.card)
    (i j : Fin F.card) (heq : targetPt F A σ u i = targetPt F A σ u' j) :
    i = j ∧ u = u' := by
  have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have h0 : u * patPts F i 0 = u' * patPts F j 0 := by
    have := congrArg (fun z : P => z 0) heq
    simp only [targetPt, pt2_zero] at this
    have : σ * (u * patPts F i 0) = σ * (u' * patPts F j 0) := by linarith
    exact mul_left_cancel₀ hσne this
  have h1 : u * (shiftH F + patPts F i 1) = u' * (shiftH F + patPts F j 1) := by
    have := congrArg (fun z : P => z 1) heq
    simp only [targetPt, pt2_one] at this
    linarith
  have hij : i = j := by
    by_contra hne
    have hdet : u * u' * (patPts F i 0 * (shiftH F + patPts F j 1) -
        patPts F j 0 * (shiftH F + patPts F i 1)) = 0 := by
      linear_combination (u' * (shiftH F + patPts F j 1)) * h0 - (u' * patPts F j 0) * h1
    have hz := (mul_eq_zero.mp hdet).resolve_left (mul_ne_zero hu.ne' hu'.ne')
    have h0' := shiftH_det_ne_zero hnd ⟨0, hcard⟩ i j hne
    simp only [normRef, ite_true, pt2_zero, pt2_one, sub_zero] at h0'
    exact h0' (by linarith)
  subst hij
  have hxpos : 0 < patPts F i 0 := by linarith [(patPts_bounds hnd i).1]
  exact ⟨rfl, mul_right_cancel₀ hxpos.ne' h0⟩

/-! ### 6. The `formRule` definition -/

open Classical in
noncomputable def colPos (v : OView 0) (c : Fin 6) : Finset P :=
  ((show Finset (P × Fin 6) from v.othersLights).filter fun q => q.2 = c).image Prod.fst

open Classical in
/-- Local leader position in `v` (unique whenever `hasColour v leader` holds in our runs). -/
noncomputable def leaderPos (v : OView 0) : P :=
  if h : (colPos v leader).Nonempty then Classical.choose h else v.own

open Classical in
/-- Local lex-minimum test among visible `off` robots (by agreed coord `1`, then `|· 0 - A 0|`). -/
noncomputable def isLocalLexMin (v : OView 0) (A : P) : Prop :=
  ∀ p ∈ colPos v off, p ≠ v.own →
    v.own 1 < p 1 ∨ (v.own 1 = p 1 ∧ |v.own 0 - A 0| < |p 0 - A 0|)

open Classical in
/-- Stage 1–2 (`off` robot) branch of `formRule`. -/
noncomputable def formRuleOff (F : Multiset P) (v : OView 0) : Fin 6 × P :=
  let n := F.card
  let A := leaderPos v
  let M := colPos v terminal
  let D := colPos v done
  if A 1 < v.own 1 ∧ v.own 0 ≠ A 0 ∧ D = ∅ ∧ isLocalLexMin v A then
    let σ : ℝ := if A 0 < v.own 0 then 1 else -1
    if M = ∅ then (terminal, stagePt n A σ ((v.own 1 - A 1) / 4) 1)
    else if h2 : ∃ u : ℝ, 0 < u ∧ 1 ≤ M.card ∧ M.card < n - 1 ∧
        M = (Finset.Icc 1 M.card).image (stagePt n A σ u) then
      (terminal, stagePt n A σ (Classical.choose h2) (M.card + 1))
    else stay v
  else stay v

open Classical in
/-- Stage 3 (`terminal` robot) branch of `formRule`. -/
noncomputable def formRuleTerm (F : Multiset P) (v : OView 0) : Fin 6 × P :=
  let n := F.card
  let A := leaderPos v
  let O := colPos v off
  let M := colPos v terminal
  let D := colPos v done
  if h3 : ∃ (σ u : ℝ), (σ = 1 ∨ σ = -1) ∧ 0 < u ∧
      stagePt n A σ u 1 ∈ M ∧
      (∀ p ∈ M, ∃ j ∈ Finset.Icc 1 (n - 1), p = stagePt n A σ u j) then
    let σ := Classical.choose h3
    let u := Classical.choose (Classical.choose_spec h3)
    if hidx : ∃ k : Fin n, 0 < k.val ∧ v.own = stagePt n A σ u k.val then
      let k := Classical.choose hidx
      if O = ∅ ∧ M = (Finset.Icc 1 k.val).image (stagePt n A σ u) ∧
          ((Finset.univ.filter fun j : Fin n => k.val < j.val).image (targetPt F A σ u) ⊆ D) then
        (done, targetPt F A σ u k)
      else stay v
    else stay v
  else stay v

open Classical in
/-- Stage 4 (`leader` robot) branch of `formRule`. -/
noncomputable def formRuleLead (F : Multiset P) (v : OView 0) : Fin 6 × P :=
  let n := F.card
  let A := leaderPos v
  let O := colPos v off
  let M := colPos v terminal
  let D := colPos v done
  if h4 : O = ∅ ∧ M = ∅ ∧
      ∃ (σ u : ℝ), (σ = 1 ∨ σ = -1) ∧ 0 < u ∧
        D = (Finset.univ.filter fun j : Fin n => 0 < j.val).image (targetPt F A σ u) then
    if h0 : 0 < n then
      let σ := Classical.choose h4.2.2
      let u := Classical.choose (Classical.choose_spec h4.2.2)
      (done, targetPt F A σ u ⟨0, h0⟩)
    else stay v
  else stay v

open Classical in
/-- **The Phase 3 formation rule** (`form : PatternRule` for `leader_forms`). -/
noncomputable def formRule_Formation : PatternRule := fun F v =>
  if v.ownLight = some off then formRuleOff F v
  else if v.ownLight = some terminal then formRuleTerm F v
  else if v.ownLight = some leader then formRuleLead F v
  else stay v

/-! ### 7. Linear functional `stageFunc` and parameter uniqueness -/

open Classical in
/-- `stageFunc A σ p = (p 1 - A 1) + σ * (p 0 - A 0)`:
vanishes at `S_1`, strictly negative on `S_2..S_{n-1}`, strictly positive on `+σ` half-plane above `A`. -/
noncomputable def stageFunc (A : P) (σ : ℝ) (p : P) : ℝ :=
  (p 1 - A 1) + σ * (p 0 - A 0)

open Classical in
private theorem stageFunc_stagePt_one {n : ℕ} {A : P} {σ u : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    stageFunc A σ (stagePt n A σ u 1) = 0 := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  simp only [stageFunc, stagePt, pt2_zero, pt2_one, Nat.cast_one]
  linear_combination -u * hσ2

open Classical in
private theorem stageFunc_stagePt_lt_zero {n : ℕ} (hn : 2 < n) {A : P} {σ u : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hu : 0 < u) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) :
    stageFunc A σ (stagePt n A σ u k) < 0 := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  simp only [stageFunc, stagePt, pt2_zero, pt2_one]
  have hlt : 1 + ((k : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2 < (k : ℝ) := by
    have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hkr2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hknr : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
    have hnr : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hdiv : ((k : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2 < 1 := by
      rw [div_lt_one hn0]; nlinarith
    linarith
  have heq : (A 1 + u * (1 + ((k : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2) - A 1) +
      σ * (A 0 - σ * u * (k : ℝ) - A 0) =
      u * (1 + ((k : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2 - (k : ℝ)) := by
    linear_combination -u * (k : ℝ) * hσ2
  rw [heq]
  nlinarith

open Classical in
private theorem stageFunc_stagePt_le_zero {n : ℕ} (hn : 2 < n) {A : P} {σ u : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hu : 0 < u) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    stageFunc A σ (stagePt n A σ u k) ≤ 0 := by
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · exact (stageFunc_stagePt_one hσ).le
  · exact (stageFunc_stagePt_lt_zero hn hσ hu hk2 hkn).le

open Classical in
/-- `stagePt n A σ' u' 1 = stagePt n A σ u j` with `1 ≤ j < n` forces `j = 1`, `σ' = σ`, `u' = u`. -/
private theorem stagePt_one_unique {n : ℕ} (hn : 2 < n) {A : P} {σ σ' u u' : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1) (hu : 0 < u) (hu' : 0 < u')
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n)
    (heq : stagePt n A σ' u' 1 = stagePt n A σ u j) :
    j = 1 ∧ σ' = σ ∧ u' = u := by
  have h0 : σ' * u' = σ * u * (j : ℝ) := by
    have := congrArg (fun z : P => z 0) heq
    simp only [stagePt, pt2_zero, Nat.cast_one] at this
    linarith
  have h1 : u' = u * (1 + ((j : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2) := by
    have := congrArg (fun z : P => z 1) heq
    simp only [stagePt, pt2_one, Nat.cast_one] at this
    have : A 1 + u' * (1 + (1 ^ 2 - 1) / (n : ℝ) ^ 2) = A 1 + u' := by ring
    linarith
  have habs : u' = u * (j : ℝ) := by
    have h0a := congrArg abs h0
    have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hσ'a : |σ'| = 1 := by rcases hσ' with rfl | rfl <;> norm_num
    rw [abs_mul, abs_mul, abs_mul, hσ'a, hσa, one_mul, one_mul,
      abs_of_pos hu', abs_of_pos hu, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)] at h0a
    exact h0a
  have hj : j = 1 := by
    by_contra hne
    have hj2 : 2 ≤ j := by omega
    have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hjr2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
    have hjnr : (j : ℝ) < (n : ℝ) := by exact_mod_cast hjn
    have hdiv : ((j : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2 < 1 := by
      rw [div_lt_one hn0]; nlinarith
    nlinarith
  subst hj
  have hu_eq : u' = u := by simpa using habs
  have hσ_eq : σ' = σ := by
    have h0' : σ' * u' = σ * u := by simpa using h0
    rw [hu_eq] at h0'
    exact mul_right_cancel₀ hu.ne' h0'
  exact ⟨rfl, hσ_eq, hu_eq⟩

open Classical in
private theorem stage3_param_unique {n : ℕ} (hn : 2 < n) {A : P} {σ σ' u u' : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1) (hu : 0 < u) (hu' : 0 < u')
    {M : Finset P}
    (h1 : stagePt n A σ' u' 1 ∈ M)
    (hsub : ∀ p ∈ M, ∃ j ∈ Finset.Icc 1 (n - 1), p = stagePt n A σ u j) :
    σ' = σ ∧ u' = u := by
  obtain ⟨j, hj, heq⟩ := hsub _ h1
  rw [Finset.mem_Icc] at hj
  have hjn : j < n := by omega
  have ⟨_, hσe, hue⟩ := stagePt_one_unique hn hσ hσ' hu hu' hj.1 hjn heq
  exact ⟨hσe, hue⟩

open Classical in
private theorem targetPt_eq_param {F : Multiset P} (hnd : F.Nodup) (hF : 2 < F.card)
    {A : P} {σ σ' u u' : ℝ} (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1)
    (hu : 0 < u) (hu' : 0 < u') {i j : Fin F.card}
    (heq : targetPt F A σ u i = targetPt F A σ' u' j) :
    σ' = σ ∧ i = j ∧ u' = u := by
  have h0 := congrArg (fun z : P => z 0) heq
  simp only [targetPt, pt2_zero] at h0
  have hxi : 0 < patPts F i 0 := by linarith [(patPts_bounds hnd i).1]
  have hxj : 0 < patPts F j 0 := by linarith [(patPts_bounds hnd j).1]
  have hσeq : σ' = σ := by
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
    · rfl
    · exfalso; nlinarith
    · exfalso; nlinarith
    · rfl
  rw [hσeq] at heq
  have ⟨hij, hue⟩ := targetPt_ray_unique hnd hσ hu hu' (by omega) i j heq
  exact ⟨hσeq, hij, hue.symm⟩

open Classical in
private theorem stage4_param_unique {F : Multiset P} (hnd : F.Nodup) (hF : 2 < F.card)
    {A : P} {σ σ' u u' : ℝ} (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1)
    (hu : 0 < u) (hu' : 0 < u')
    (heq : (Finset.univ.filter fun j : Fin F.card => 0 < j.val).image (targetPt F A σ u) =
      (Finset.univ.filter fun j : Fin F.card => 0 < j.val).image (targetPt F A σ' u')) :
    σ' = σ ∧ u' = u := by
  let j1 : Fin F.card := ⟨1, by omega⟩
  have hmem : targetPt F A σ u j1 ∈
      (Finset.univ.filter fun j : Fin F.card => 0 < j.val).image (targetPt F A σ' u') := by
    rw [← heq]
    exact Finset.mem_image.mpr ⟨j1, by simp [j1], rfl⟩
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
  have ⟨hσe, _, hue⟩ := targetPt_eq_param hnd hF hσ hσ' hu hu' hk.symm
  exact ⟨hσe, hue⟩

open Classical in
/-- While `r₁` is in flight at `q ≠ T₁`, the leader cannot match `D = {T₁(σ', u'), ..., T_{n-1}(σ', u')}`. -/
private theorem stage4_flight_no_match {F : Multiset P} (hnd : F.Nodup) (hF : 2 < F.card)
    {A : P} {σ u : ℝ} (hσ : σ = 1 ∨ σ = -1) (hu : 0 < u) {q : P} {D : Finset P}
    (hq : q ≠ targetPt F A σ u ⟨1, by omega⟩)
    (hDsub : D ⊆ insert q ((Finset.univ.filter fun j : Fin F.card => 1 < j.val).image (targetPt F A σ u))) :
    ¬ ∃ (σ' u' : ℝ), (σ' = 1 ∨ σ' = -1) ∧ 0 < u' ∧
        D = (Finset.univ.filter fun j : Fin F.card => 0 < j.val).image (targetPt F A σ' u') := by
  rintro ⟨σ', u', hσ', hu', hDeq⟩
  set S0 := (Finset.univ.filter fun j : Fin F.card => 0 < j.val)
  set S1 := (Finset.univ.filter fun j : Fin F.card => 1 < j.val)
  have hS0card : S0.card = F.card - 1 := by
    have h0 : S0 = Finset.univ.erase ⟨0, by omega⟩ := by
      ext j; simp [S0, Fin.ext_iff]; omega
    rw [h0, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have hS1card : S1.card = F.card - 2 := by
    have h1 : S1 = (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩ := by
      ext j; simp [S1, Fin.ext_iff]; omega
    rw [h1, Finset.card_erase_of_mem (by simp [Fin.ext_iff]),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    omega
  have hDcard : D.card = F.card - 1 := by
    rw [hDeq, Finset.card_image_of_injective _ (targetPt_inj hnd hσ' hu'), hS0card]
  have hRcard : (insert q (S1.image (targetPt F A σ u))).card ≤ F.card - 1 := by
    have h1 := Finset.card_insert_le q (S1.image (targetPt F A σ u))
    have h2 : (S1.image (targetPt F A σ u)).card ≤ S1.card := Finset.card_image_le
    omega
  have hDeq_ins : D = insert q (S1.image (targetPt F A σ u)) :=
    Finset.eq_of_subset_of_card_le hDsub (by omega)
  let j2 : Fin F.card := ⟨2, hF⟩
  have hj2mem : targetPt F A σ u j2 ∈ D := by
    rw [hDeq_ins]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j2, by simp [S1, j2], rfl⟩)
  rw [hDeq] at hj2mem
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hj2mem
  have ⟨hσe, _, hue⟩ := targetPt_eq_param hnd hF hσ hσ' hu hu' hk.symm
  rw [hσe, hue] at hDeq
  let j1 : Fin F.card := ⟨1, by omega⟩
  have hj1mem : targetPt F A σ u j1 ∈ D := by
    rw [hDeq]
    exact Finset.mem_image.mpr ⟨j1, by simp [S0, j1], rfl⟩
  rw [hDeq_ins, Finset.mem_insert] at hj1mem
  rcases hj1mem with hq1 | hmem1
  · exact hq hq1.symm
  · obtain ⟨k', hk', heq'⟩ := Finset.mem_image.mp hmem1
    have hkj := targetPt_inj hnd hσ hu heq'
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hk'
    have : k'.val = 1 := congrArg Fin.val hkj
    omega

/-! ### 8. View, `colPos`, `dispatch`, and `runRule` helpers -/

open Classical in
noncomputable def r0 {m : ℕ} (v : OView m) : OView 0 :=
  ⟨v.own, v.seen, v.ownLight, v.othersLights⟩

open Classical in
private theorem runRule_r0 {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P) (v : OView n) :
    runRule phaseTwo form F v = dispatch phaseTwo form F (r0 v) := rfl

open Classical in
private theorem mem_colPos {n : ℕ} (Fr : Frame) (cf : OSnap n (Fin 6)) (i : Fin n)
    (c : Fin 6) (p : P) :
    p ∈ colPos (r0 (oview .unlimited (opaqueSight n) Fr cf i)) c ↔
      (p = Fr.toLocal (cf i).1 ∧ (cf i).2 = c) ∨
      ∃ j : Fin n, j ≠ i ∧ SeesOpaque (fun l => (cf l).1) i j ∧
        p = Fr.toLocal (cf j).1 ∧ (cf j).2 = c := by
  unfold colPos
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨q, l⟩, hmem, rfl⟩
    simp only [Finset.mem_filter] at hmem
    rcases (mem_othersLights .unlimited (opaqueSight n) Fr cf i (q, l)).mp hmem.1 with h | ⟨j, hj, h⟩
    · cases h; exact Or.inl ⟨rfl, hmem.2⟩
    · cases h
      have ⟨hji, hsee⟩ := (mem_inSight_unlimited cf i j).mp hj
      exact Or.inr ⟨j, hji, hsee, rfl, hmem.2⟩
  · rintro (⟨rfl, hc⟩ | ⟨j, hji, hsee, rfl, hc⟩)
    · refine ⟨(Fr.toLocal (cf i).1, (cf i).2), Finset.mem_filter.mpr ⟨?_, hc⟩, rfl⟩
      exact (mem_othersLights .unlimited (opaqueSight n) Fr cf i _).mpr (Or.inl rfl)
    · refine ⟨(Fr.toLocal (cf j).1, (cf j).2), Finset.mem_filter.mpr ⟨?_, hc⟩, rfl⟩
      exact (mem_othersLights .unlimited (opaqueSight n) Fr cf i _).mpr
        (Or.inr ⟨j, (mem_inSight_unlimited cf i j).mpr ⟨hji, hsee⟩, rfl⟩)

open Classical in
private theorem hasColour_iff (v : OView 0) (c : Fin 6) :
    hasColour v c ↔ (colPos v c).Nonempty := by
  unfold hasColour colPos
  constructor
  · rintro ⟨q, hq, hqc⟩
    exact ⟨q.1, Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hqc⟩, rfl⟩⟩
  · rintro ⟨p, hp⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩

open Classical in
private theorem leaderPos_eq_of_singleton {v : OView 0} {p : P} (h : colPos v leader = {p}) :
    hasColour v leader ∧ leaderPos v = p := by
  have hne : (colPos v leader).Nonempty := by rw [h]; exact Finset.singleton_nonempty p
  refine ⟨(hasColour_iff v leader).mpr hne, ?_⟩
  unfold leaderPos
  simp only [hne, ↓reduceDIte]
  have hmem : Classical.choose hne ∈ ({p} : Finset P) := h ▸ Classical.choose_spec hne
  exact Finset.mem_singleton.mp hmem

open Classical in
private theorem runRule_done {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P)
    (Fr : Frame) (cf : OSnap n (Fin 6)) (i : Fin n) (hd : (cf i).2 = done) :
    runRule phaseTwo form F (oview .unlimited (opaqueSight n) Fr cf i) =
      (done, Fr.toLocal (cf i).1) := by
  rw [runRule_r0]
  unfold dispatch
  have hown : (r0 (oview .unlimited (opaqueSight n) Fr cf i)).ownLight = some done := by
    simp [r0, oview, hd]
  rw [ite_eq_left_iff.mpr fun hn => absurd (Or.inr hown) hn]
  simp [stay, r0, oview, hd]

open Classical in
private theorem runRule_hasLeader {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P)
    (hF : 2 < F.card) (Fr : Frame) (cf : OSnap n (Fin 6)) (i : Fin n)
    (hnd : (cf i).2 ≠ done)
    (hl : hasColour (r0 (oview .unlimited (opaqueSight n) Fr cf i)) leader) :
    runRule phaseTwo form F (oview .unlimited (opaqueSight n) Fr cf i) =
      form F (r0 (oview .unlimited (opaqueSight n) Fr cf i)) := by
  rw [runRule_r0]
  unfold dispatch
  have h1 : ¬ (F.card ≤ 2 ∨ (r0 (oview .unlimited (opaqueSight n) Fr cf i)).ownLight = some done) := by
    rintro (h | h)
    · omega
    · simp only [r0, oview] at h
      exact hnd (Option.some_injective _ h)
  simp only [h1, hl, ↓reduceIte]

open Classical in
/-- An `off` robot that cannot see any `leader` stays via `phaseOne` whenever no robot shows
`candidate` or `symmetry` and some robot lies strictly below it on coord `1`. -/
private theorem runRule_off_hidden_stay {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P)
    (hF : 2 < F.card) {Fr : Frame} (hax : AxF Fr) (cf : OSnap n (Fin 6)) (i : Fin n)
    (hoff : (cf i).2 = off)
    (hcols : ∀ j : Fin n, (cf j).2 ≠ candidate ∧ (cf j).2 ≠ symmetry)
    (hbelow : ∃ a : Fin n, (cf a).1 1 < (cf i).1 1)
    (hnol : ¬ hasColour (r0 (oview .unlimited (opaqueSight n) Fr cf i)) leader) :
    runRule phaseTwo form F (oview .unlimited (opaqueSight n) Fr cf i) =
      (off, Fr.toLocal (cf i).1) := by
  set w := r0 (oview .unlimited (opaqueSight n) Fr cf i) with hw
  rw [runRule_r0]
  have h1 : ¬ (F.card ≤ 2 ∨ w.ownLight = some done) := by
    rintro (h | h)
    · omega
    · simp only [w, r0, oview, hoff] at h
      exact absurd (Option.some_injective _ h) (by decide)
  have hno2 : ¬ usePhaseTwo w := by
    unfold usePhaseTwo
    rintro (⟨q, hq, hqc⟩ | ⟨q, hq, _, _, hqc, _⟩)
    · rcases (mem_othersLights .unlimited (opaqueSight n) Fr cf i q).mp hq with rfl | ⟨j, _, rfl⟩
      · exact (hcols i).2 hqc
      · exact (hcols j).2 hqc
    · rcases (mem_othersLights .unlimited (opaqueSight n) Fr cf i q).mp hq with rfl | ⟨j, _, rfl⟩
      · exact (hcols i).1 hqc
      · exact (hcols j).1 hqc
  unfold dispatch
  rw [ite_eq_right_iff.mpr fun h => absurd h h1,
      ite_eq_right_iff.mpr fun h => absurd h hnol,
      ite_eq_right_iff.mpr fun h => absurd h hno2]
  obtain ⟨a, ha⟩ := hbelow
  have hne_ai : (cf a).1 ≠ (cf i).1 := fun h => by rw [h] at ha; exact lt_irrefl _ ha
  obtain ⟨l, hli, hcl_ne, hsee, hseg⟩ := near_visible_ne (fun j => (cf j).1) i a hne_ai
  obtain ⟨β, hβ0, hβ1, hco⟩ := seg_coord hseg
  have hβpos : 0 < β := by
    rcases eq_or_lt_of_le hβ0 with rfl | hpos
    · exfalso; apply hcl_ne; ext d; have := hco d; simp at this; exact this
    · exact hpos
  have hl_lt : (cf l).1 1 < (cf i).1 1 := by
    have := hco 1; nlinarith
  have hlt_loc : (Fr.toLocal (cf l).1) 1 < w.own 1 := by
    change (Fr.toLocal (cf l).1) 1 < (Fr.toLocal (cf i).1) 1
    rw [loc1 hax, loc1 hax]
    exact mul_lt_mul_of_pos_left (by linarith) Fr.scale_pos
  have hin : l ∈ inSight .unlimited (opaqueSight n) cf i :=
    (mem_inSight_unlimited cf i l).mpr ⟨hli, hsee⟩
  have hmem_oL : (Fr.toLocal (cf l).1, (cf l).2) ∈ (show Finset (P × Fin 6) from w.othersLights) :=
    (mem_othersLights .unlimited (opaqueSight n) Fr cf i _).mpr (Or.inr ⟨l, hin, rfl⟩)
  have hmem_oP : Fr.toLocal (cf l).1 ∈ otherPositions w := by
    unfold otherPositions
    rw [Finset.mem_erase]
    refine ⟨fun h => hcl_ne (toLocal_inj Fr h), ?_⟩
    exact (mem_seen .unlimited (opaqueSight n) Fr cf i _).mpr (Or.inr ⟨l, hin, rfl⟩)
  have hnotL : ¬ ((∀ p ∈ otherPositions w, w.own 1 < p 1) ∧
      ∀ q ∈ (show Finset (P × Fin 6) from w.othersLights), q.2 = off) :=
    fun h => absurd (h.1 _ hmem_oP) (not_lt.mpr hlt_loc.le)
  have hnotT : ¬ leftmostTerminal w := by
    unfold leftmostTerminal
    rintro (⟨hl_empty, -⟩ | ⟨q', hq', -, hc, -⟩)
    · exact Finset.filter_eq_empty_iff.mp hl_empty hmem_oL hlt_loc
    · have hq'_mem := (Finset.mem_filter.mp hq').1
      rcases (mem_othersLights .unlimited (opaqueSight n) Fr cf i q').mp hq'_mem with rfl | ⟨j, _, rfl⟩
      · exact (hcols i).1 hc
      · exact (hcols j).1 hc
  change phaseOne w = (off, Fr.toLocal (cf i).1)
  unfold phaseOne
  have hown' : w.ownLight = some off := by simp [w, r0, oview, hoff]
  simp only [hown', Option.getD_some, ↓reduceIte]
  rw [ite_eq_right_iff.mpr fun h => absurd h hnotL,
      ite_eq_right_iff.mpr fun h => absurd h hnotT]
  simp [stay, w, r0, oview, hoff]

open Classical in
private theorem formRule_off {F : Multiset P} {v : OView 0} (h : v.ownLight = some off) :
    formRule_Formation F v = formRuleOff F v := by
  unfold formRule_Formation; simp only [h, ↓reduceIte]

open Classical in
private theorem formRule_terminal {F : Multiset P} {v : OView 0} (h : v.ownLight = some terminal) :
    formRule_Formation F v = formRuleTerm F v := by
  unfold formRule_Formation
  have h1 : v.ownLight ≠ some off := by rw [h]; intro h'; exact absurd (Option.some.inj h') (by decide)
  rw [ite_eq_right_iff.mpr fun hc => absurd hc h1, ite_eq_left_iff.mpr fun hn => absurd h hn]

open Classical in
private theorem formRule_leader {F : Multiset P} {v : OView 0} (h : v.ownLight = some leader) :
    formRule_Formation F v = formRuleLead F v := by
  unfold formRule_Formation
  have h1 : v.ownLight ≠ some off := by rw [h]; intro h'; exact absurd (Option.some.inj h') (by decide)
  have h2 : v.ownLight ≠ some terminal := by rw [h]; intro h'; exact absurd (Option.some.inj h') (by decide)
  rw [ite_eq_right_iff.mpr fun hc => absurd hc h1,
      ite_eq_right_iff.mpr fun hc => absurd hc h2,
      ite_eq_left_iff.mpr fun hn => absurd h hn]

open Classical in
private theorem stay_noop {n : ℕ} (Fr : Frame) (g : GS n (Fin 6)) (i : Fin n) :
    let w := r0 (oview .unlimited (opaqueSight n) Fr (cur g) i)
    (stay w).1 = g.lt i ∧ Fr.toGlobal (stay w).2 = g.pos i :=
  ⟨rfl, Fr.toGlobal_toLocal _⟩

/-! ### 9. Canonical global lex ordering from a `Leader` start -/

open Classical in
noncomputable def lexLt (A p q : P) : Prop :=
  p 1 < q 1 ∨ (p 1 = q 1 ∧ |p 0 - A 0| < |q 0 - A 0|)

open Classical in
private theorem lexLt_irrefl (A p : P) : ¬ lexLt A p p := by
  rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h

open Classical in
private theorem lexLt_trans {A p q r : P} (h1 : lexLt A p q) (h2 : lexLt A q r) :
    lexLt A p r := by
  rcases h1 with h1y | ⟨h1y, h1x⟩ <;> rcases h2 with h2y | ⟨h2y, h2x⟩
  · exact Or.inl (lt_trans h1y h2y)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨h1y.trans h2y, lt_trans h1x h2x⟩

open Classical in
private theorem lexLt_trich {n : ℕ} {p₀ : Config n} (hp₀ : Function.Injective p₀)
    {a : Fin n} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hx : ∀ i ≠ a, 0 < σ * (p₀ i 0 - p₀ a 0))
    {i j : Fin n} (hi : i ≠ a) (hj : j ≠ a) (hij : i ≠ j) :
    lexLt (p₀ a) (p₀ i) (p₀ j) ∨ lexLt (p₀ a) (p₀ j) (p₀ i) := by
  rcases lt_trichotomy (p₀ i 1) (p₀ j 1) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy |p₀ i 0 - p₀ a 0| |p₀ j 0 - p₀ a 0| with hlt | habs | hgt
    · exact Or.inl (Or.inr ⟨heq, hlt⟩)
    · exfalso
      have h0 : p₀ i 0 = p₀ j 0 := by
        have hxi := hx i hi
        have hxj := hx j hj
        rcases hσ with rfl | rfl
        · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at habs; linarith
        · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at habs; linarith
      exact hij (hp₀ (by ext d; fin_cases d <;> assumption))
    · exact Or.inr (Or.inr ⟨heq.symm, hgt⟩)
  · exact Or.inr (Or.inl hgt)

open Classical in
noncomputable def rankOf {n : ℕ} (p₀ : Config n) (a : Fin n) (i : Fin n) : ℕ :=
  if i = a then 0
  else 1 + (Finset.univ.filter fun j : Fin n => j ≠ a ∧ lexLt (p₀ a) (p₀ j) (p₀ i)).card

open Classical in
private theorem exists_lexIdx {n : ℕ} {p₀ : Config n} (hp₀ : Function.Injective p₀)
    {a : Fin n} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hx : ∀ i ≠ a, 0 < σ * (p₀ i 0 - p₀ a 0)) :
    ∃ idx : Fin n ≃ Fin n,
      (idx a).val = 0 ∧
      (∀ i j : Fin n, i ≠ a → j ≠ a →
        ((idx i).val < (idx j).val ↔ lexLt (p₀ a) (p₀ i) (p₀ j))) := by
  have hlt_n : ∀ i : Fin n, rankOf p₀ a i < n := by
    intro i
    unfold rankOf
    split_ifs with hi
    · exact Fin.pos_iff_nonempty.mpr ⟨a⟩
    · set S := Finset.univ.filter fun j : Fin n => j ≠ a ∧ lexLt (p₀ a) (p₀ j) (p₀ i)
      have hsub : S ⊆ (Finset.univ.erase a).erase i := by
        intro j hj
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => lexLt_irrefl (p₀ a) (p₀ i) (h ▸ hj.2), hj.1⟩
      have hcard_le := Finset.card_le_card hsub
      have hi_mem : i ∈ (Finset.univ.erase a : Finset (Fin n)) :=
        Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      rw [Finset.card_erase_of_mem hi_mem, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_fin] at hcard_le
      have hpos : 2 ≤ n := by
        have h2 : ({a, i} : Finset (Fin n)).card = 2 := Finset.card_pair (Ne.symm hi)
        have hle : ({a, i} : Finset (Fin n)).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
        rw [Fintype.card_fin] at hle
        omega
      omega
  have hmono : ∀ i j : Fin n, i ≠ a → j ≠ a →
      lexLt (p₀ a) (p₀ i) (p₀ j) → rankOf p₀ a i < rankOf p₀ a j := by
    intro i j hi hj hlt
    unfold rankOf
    simp only [hi, hj, ↓reduceIte]
    have hss : (Finset.univ.filter fun k : Fin n => k ≠ a ∧ lexLt (p₀ a) (p₀ k) (p₀ i)) ⊂
        (Finset.univ.filter fun k : Fin n => k ≠ a ∧ lexLt (p₀ a) (p₀ k) (p₀ j)) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨i, by simp [hi, hlt], ?_⟩
        simp [lexLt_irrefl]
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact ⟨hk.1, lexLt_trans hk.2 hlt⟩
    have := Finset.card_lt_card hss
    omega
  let f : Fin n → Fin n := fun i => ⟨rankOf p₀ a i, hlt_n i⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hval : rankOf p₀ a i = rankOf p₀ a j := congrArg Fin.val hij
    by_contra hne
    by_cases hi : i = a
    · have hj : j ≠ a := fun h => hne (hi.trans h.symm)
      simp only [rankOf, hi, hj, ↓reduceIte] at hval
      omega
    · by_cases hj : j = a
      · simp only [rankOf, hi, hj, ↓reduceIte] at hval
        omega
      · rcases lexLt_trich hp₀ hσ hx hi hj hne with h1 | h2
        · exact absurd hval (ne_of_lt (hmono i j hi hj h1))
        · exact absurd hval.symm (ne_of_lt (hmono j i hj hi h2))
  let idx : Fin n ≃ Fin n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨idx, ?_, ?_⟩
  · show rankOf p₀ a a = 0
    simp [rankOf]
  · intro i j hi hj
    change rankOf p₀ a i < rankOf p₀ a j ↔ lexLt (p₀ a) (p₀ i) (p₀ j)
    constructor
    · intro hlt
      have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hlt
      rcases lexLt_trich hp₀ hσ hx hi hj hne with h | h
      · exact h
      · exact absurd (hmono j i hj hi h) (not_lt.mpr hlt.le)
    · exact hmono i j hi hj

/-! ### 10. Global stage state machine `Stage` and invariant `StageInv` -/

open Classical in
inductive Stage (n : ℕ) where
  | staging (m : ℕ) (hm : m < n - 1) (moving : Bool)
  | placing (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) (moving : Bool)
  | leaderMove (moving : Bool)
  | finished

open Classical in
noncomputable def stageRank {n : ℕ} : Stage n → ℕ
  | .staging m _ false => 2 * m
  | .staging m _ true => 2 * m + 1
  | .placing k _ _ false => 2 * (n - 1) + 2 * (n - 1 - k)
  | .placing k _ _ true => 2 * (n - 1) + 2 * (n - 1 - k) + 1
  | .leaderMove false => 4 * (n - 1)
  | .leaderMove true => 4 * (n - 1) + 1
  | .finished => 4 * (n - 1) + 2

open Classical in
/-- Transition from `moving = false` to `moving = true` within the same step. -/
noncomputable def toMoving {n : ℕ} : Stage n → Stage n
  | .staging m hm false => .staging m hm true
  | .placing k hk1 hkn false => .placing k hk1 hkn true
  | .leaderMove false => .leaderMove true
  | st => st

open Classical in
/-- Transition from `moving = true` to the next resting stage upon arrival at `dest`. -/
noncomputable def nextStage {n : ℕ} (hn : 2 < n) : Stage n → Stage n
  | .staging m hm true =>
      if h : m + 1 < n - 1 then .staging (m + 1) h false
      else .placing (n - 1) (by omega) (by omega) false
  | .placing k hk1 hkn true =>
      if h : 1 < k then .placing (k - 1) (by omega) (by omega) false
      else .leaderMove false
  | .leaderMove true => .finished
  | st => st

open Classical in
private theorem stageRank_toMoving_gt {n : ℕ} {st : Stage n} :
    (∀ m hm, st = .staging m hm false → stageRank st < stageRank (toMoving st)) ∧
    (∀ k hk1 hkn, st = .placing k hk1 hkn false → stageRank st < stageRank (toMoving st)) ∧
    (st = .leaderMove false → stageRank st < stageRank (toMoving st)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro m hm rfl; simp [stageRank, toMoving]
  · rintro k hk1 hkn rfl; simp [stageRank, toMoving]
  · rintro rfl; simp [stageRank, toMoving]

open Classical in
private theorem stageRank_nextStage_gt {n : ℕ} (hn : 2 < n) {st : Stage n} :
    (∀ m hm, st = .staging m hm true → stageRank st < stageRank (nextStage hn st)) ∧
    (∀ k hk1 hkn, st = .placing k hk1 hkn true → stageRank st < stageRank (nextStage hn st)) ∧
    (st = .leaderMove true → stageRank st < stageRank (nextStage hn st)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro m hm rfl
    simp only [nextStage]
    split_ifs <;> simp [stageRank] <;> omega
  · rintro k hk1 hkn rfl
    simp only [nextStage]
    split_ifs <;> simp [stageRank] <;> omega
  · rintro rfl
    simp [stageRank, nextStage]

open Classical in
/-- Fixed parameters of a formation run from a `Leader` configuration. -/
structure FormCtx (F : Multiset P) where
  hF : 2 < F.card
  hnd : F.Nodup
  p₀ : Config F.card
  hp₀ : Function.Injective p₀
  a : Fin F.card
  σ : ℝ
  hσ : σ = 1 ∨ σ = -1
  ha_y : ∀ i ≠ a, p₀ a 1 < p₀ i 1
  ha_x : ∀ i ≠ a, 0 < σ * (p₀ i 0 - p₀ a 0)
  idx : Fin F.card ≃ Fin F.card
  hidx_a : (idx a).val = 0
  hidx_lt : ∀ i j : Fin F.card, i ≠ a → j ≠ a →
    ((idx i).val < (idx j).val ↔ lexLt (p₀ a) (p₀ i) (p₀ j))

open Classical in
abbrev FormCtx.A {F : Multiset P} (C : FormCtx F) : P := C.p₀ C.a

open Classical in
noncomputable def FormCtx.r {F : Multiset P} (C : FormCtx F) (k : ℕ) (hk : k < F.card) :
    Fin F.card :=
  C.idx.symm ⟨k, hk⟩

open Classical in
noncomputable def FormCtx.u {F : Multiset P} (C : FormCtx F) : ℝ :=
  (C.p₀ (C.r 1 (by have := C.hF; omega)) 1 - C.A 1) / 4

open Classical in
private theorem FormCtx.idx_r {F : Multiset P} (C : FormCtx F) (k : ℕ) (hk : k < F.card) :
    (C.idx (C.r k hk)).val = k := by
  simp [FormCtx.r]

open Classical in
private theorem FormCtx.r_zero {F : Multiset P} (C : FormCtx F) :
    C.r 0 (by have := C.hF; omega) = C.a := by
  apply C.idx.injective
  apply Fin.ext
  rw [C.idx_r, C.hidx_a]

open Classical in
private theorem FormCtx.r_ne_a {F : Multiset P} (C : FormCtx F) {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < F.card) : C.r k hkn ≠ C.a := by
  intro h
  have := congrArg (fun i => (C.idx i).val) h
  rw [C.idx_r, C.hidx_a] at this
  omega

open Classical in
private theorem FormCtx.u_pos {F : Multiset P} (C : FormCtx F) : 0 < C.u := by
  unfold FormCtx.u FormCtx.A
  have hne := C.r_ne_a (k := 1) le_rfl (by have := C.hF; omega)
  linarith [C.ha_y _ hne]

open Classical in
private theorem FormCtx.p0_y_ge_four_u {F : Multiset P} (C : FormCtx F) {i : Fin F.card}
    (hi : i ≠ C.a) : C.A 1 + 4 * C.u ≤ C.p₀ i 1 := by
  have hidx_pos : 1 ≤ (C.idx i).val := by
    by_contra h
    have h0 : (C.idx i).val = 0 := by omega
    exact hi (C.idx.injective (Fin.ext (h0.trans C.hidx_a.symm)))
  unfold FormCtx.u FormCtx.A
  rcases eq_or_lt_of_le hidx_pos with heq | hgt
  · have hi1 : i = C.r 1 (by have := C.hF; omega) := by
      apply C.idx.injective; apply Fin.ext; rw [C.idx_r]; exact heq.symm
    rw [hi1]; linarith
  · have hlex : lexLt (C.p₀ C.a) (C.p₀ (C.r 1 (by have := C.hF; omega))) (C.p₀ i) := by
      rw [← C.hidx_lt _ _ (C.r_ne_a le_rfl (by have := C.hF; omega)) hi, C.idx_r]
      exact hgt
    rcases hlex with h | ⟨h, -⟩ <;> linarith

open Classical in
noncomputable abbrev FormCtx.S {F : Multiset P} (C : FormCtx F) (k : ℕ) : P :=
  stagePt F.card C.A C.σ C.u k

open Classical in
noncomputable abbrev FormCtx.T {F : Multiset P} (C : FormCtx F) (k : Fin F.card) : P :=
  targetPt F C.A C.σ C.u k

open Classical in
/-- Position and light specification of a state `g` in stage `st`. -/
noncomputable def StageGeom {F : Multiset P} (C : FormCtx F) (st : Stage F.card)
    (g : GS F.card (Fin 6)) : Prop :=
  match st with
  | .staging m _ false =>
      ∀ i : Fin F.card,
        if i = C.a then g.pos i = C.A ∧ g.lt i = leader
        else if (C.idx i).val ≤ m then g.pos i = C.S (C.idx i).val ∧ g.lt i = terminal
        else g.pos i = C.p₀ i ∧ g.lt i = off
  | .staging m _ true =>
      ∀ i : Fin F.card,
        if i = C.a then g.pos i = C.A ∧ g.lt i = leader
        else if (C.idx i).val ≤ m then g.pos i = C.S (C.idx i).val ∧ g.lt i = terminal
        else if (C.idx i).val = m + 1 then
          g.pos i ∈ segment ℝ (C.p₀ i) (C.S (m + 1)) ∧ g.pos i ≠ C.S (m + 1) ∧
          g.lt i = terminal ∧ g.ph i = .moving (C.S (m + 1))
        else g.pos i = C.p₀ i ∧ g.lt i = off
  | .placing k _ _ false =>
      ∀ i : Fin F.card,
        if i = C.a then g.pos i = C.A ∧ g.lt i = leader
        else if (C.idx i).val ≤ k then g.pos i = C.S (C.idx i).val ∧ g.lt i = terminal
        else g.pos i = C.T (C.idx i) ∧ g.lt i = done
  | .placing k _ _ true =>
      ∀ i : Fin F.card,
        if i = C.a then g.pos i = C.A ∧ g.lt i = leader
        else if (C.idx i).val < k then g.pos i = C.S (C.idx i).val ∧ g.lt i = terminal
        else if (C.idx i).val = k then
          g.pos i ∈ segment ℝ (C.S k) (C.T (C.idx i)) ∧ g.pos i ≠ C.T (C.idx i) ∧
          g.lt i = done ∧ g.ph i = .moving (C.T (C.idx i))
        else g.pos i = C.T (C.idx i) ∧ g.lt i = done
  | .leaderMove false =>
      ∀ i : Fin F.card,
        if i = C.a then g.pos i = C.A ∧ g.lt i = leader
        else g.pos i = C.T (C.idx i) ∧ g.lt i = done
  | .leaderMove true =>
      ∀ i : Fin F.card,
        if i = C.a then
          g.pos i ∈ segment ℝ C.A (C.T ⟨0, by have := C.hF; omega⟩) ∧
          g.pos i ≠ C.T ⟨0, by have := C.hF; omega⟩ ∧
          g.lt i = done ∧ g.ph i = .moving (C.T ⟨0, by have := C.hF; omega⟩)
        else g.pos i = C.T (C.idx i) ∧ g.lt i = done
  | .finished =>
      ∀ i : Fin F.card, g.pos i = C.T (C.idx i) ∧ g.lt i = done

open Classical in
/-- Whether robot `i` is the active moving robot in `st`, and (when `moving = false`)
what authorized move `(newLt, dest)` it is permitted to hold in `.looked`. -/
noncomputable def isMovingRobot {F : Multiset P} (C : FormCtx F) (st : Stage F.card)
    (i : Fin F.card) : Prop :=
  match st with
  | .staging m _ true => (C.idx i).val = m + 1
  | .placing k _ _ true => (C.idx i).val = k
  | .leaderMove true => i = C.a
  | _ => False

open Classical in
noncomputable def authMove {F : Multiset P} (C : FormCtx F) (st : Stage F.card)
    (i : Fin F.card) : Option (Fin 6 × P) :=
  match st with
  | .staging m _ false =>
      if (C.idx i).val = m + 1 then some (terminal, C.S (m + 1)) else none
  | .placing k _ _ false =>
      if (C.idx i).val = k then some (done, C.T (C.idx i)) else none
  | .leaderMove false =>
      if i = C.a then some (done, C.T ⟨0, by have := C.hF; omega⟩) else none
  | _ => none

open Classical in
/-- Full global invariant for `Stage st` at state `g`. -/
noncomputable def StageInv {F : Multiset P} (C : FormCtx F) (rule : Rule F.card)
    (st : Stage F.card) (g : GS F.card (Fin 6)) : Prop :=
  StageGeom C st g ∧
  ∀ i : Fin F.card, ¬ isMovingRobot C st i →
    match g.ph i with
    | .idle => True
    | .moving y => y = g.pos i
    | .looked Fr _ cf =>
        let out := rule (oview .unlimited (opaqueSight F.card) Fr cf i)
        (out.1 = g.lt i ∧ Fr.toGlobal out.2 = g.pos i) ∨
        (authMove C st i = some (out.1, Fr.toGlobal out.2))

open Classical in
private theorem stageInv_init {F : Multiset P} (C : FormCtx F) (rule : Rule F.card)
    {g : GS F.card (Fin 6)}
    (hpos : g.pos = C.p₀)
    (hlta : g.lt C.a = leader)
    (hlto : ∀ i ≠ C.a, g.lt i = off)
    (hnoop : PendingNoops rule g) :
    StageInv C rule (.staging 0 (by have := C.hF; omega) false) g := by
  refine ⟨?_, ?_⟩
  · intro i
    split_ifs with ha hle
    · subst ha; exact ⟨congrFun hpos C.a, hlta⟩
    · exfalso
      have h0 : (C.idx i).val = 0 := Nat.eq_zero_of_le_zero hle
      exact ha (C.idx.injective (Fin.ext (h0.trans C.hidx_a.symm)))
    · exact ⟨congrFun hpos i, hlto i ha⟩
  · intro i _
    have hn := hnoop i
    cases hph : g.ph i with
    | idle => trivial
    | moving y => rw [hph] at hn; exact hn
    | looked Fr τ cf =>
        rw [hph] at hn
        exact Or.inl hn

/-! ### 11. Single-snapshot rule evaluation and `gstep` preservation -/

open Classical in
private theorem FormCtx.idx_eq_zero_iff {F : Multiset P} (C : FormCtx F) {i : Fin F.card} :
    (C.idx i).val = 0 ↔ i = C.a := by
  constructor
  · intro h
    exact C.idx.injective (Fin.ext (h.trans C.hidx_a.symm))
  · rintro rfl; exact C.hidx_a

open Classical in
private theorem FormCtx.idx_pos_of_ne_a {F : Multiset P} (C : FormCtx F) {i : Fin F.card}
    (hi : i ≠ C.a) : 1 ≤ (C.idx i).val := by
  have hne : (C.idx i).val ≠ 0 := mt C.idx_eq_zero_iff.mp hi
  omega

open Classical in
private theorem FormCtx.stageGeom_no_cand_sym {F : Multiset P} (C : FormCtx F)
    {st : Stage F.card} {g : GS F.card (Fin 6)} (hG : StageGeom C st g) (j : Fin F.card) :
    g.lt j ≠ candidate ∧ g.lt j ≠ symmetry := by
  cases st with
  | staging m hm mv =>
    cases mv with
    | false =>
      have hj := hG j
      split_ifs at hj
      · rw [hj.2]; decide
      · rw [hj.2]; decide
      · rw [hj.2]; decide
    | true =>
      have hj := hG j
      split_ifs at hj
      · rw [hj.2]; decide
      · rw [hj.2]; decide
      · rw [hj.2.2.1]; decide
      · rw [hj.2]; decide
  | placing k hk1 hkn mv =>
    cases mv with
    | false =>
      have hj := hG j
      split_ifs at hj
      · rw [hj.2]; decide
      · rw [hj.2]; decide
      · rw [hj.2]; decide
    | true =>
      have hj := hG j
      split_ifs at hj
      · rw [hj.2]; decide
      · rw [hj.2]; decide
      · rw [hj.2.2.1]; decide
      · rw [hj.2]; decide
  | leaderMove mv =>
    cases mv with
    | false =>
      have hj := hG j
      split_ifs at hj
      · rw [hj.2]; decide
      · rw [hj.2]; decide
    | true =>
      have hj := hG j
      split_ifs at hj
      · rw [hj.2.2.1]; decide
      · rw [hj.2]; decide
  | finished =>
    rw [(hG j).2]; decide

open Classical in
private theorem axF_mul_sign {Fr : Frame} (hax : AxF Fr) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Fr.R 0 0 * σ = 1 ∨ Fr.R 0 0 * σ = -1 := by
  rcases axF_sign hax with h1 | h1 <;> rcases hσ with rfl | rfl <;> norm_num [h1]

open Classical in
private theorem local_sign_eq {Fr : Frame} (hax : AxF Fr) {A p : P} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hx : 0 < σ * (p 0 - A 0)) :
    (Fr.toLocal p) 0 ≠ (Fr.toLocal A) 0 ∧
    (if (Fr.toLocal A) 0 < (Fr.toLocal p) 0 then (1 : ℝ) else -1) = Fr.R 0 0 * σ := by
  have hdiff : (Fr.toLocal p) 0 - (Fr.toLocal A) 0 = Fr.scale * (Fr.R 0 0 * (p 0 - A 0)) := by
    rw [loc0 hax, loc0 hax]; ring
  have hs := Fr.scale_pos
  rcases axF_sign hax with hR | hR <;> rcases hσ with rfl | rfl
  · have hpos : (Fr.toLocal A) 0 < (Fr.toLocal p) 0 := by rw [hR] at hdiff; nlinarith
    exact ⟨hpos.ne', by simp [hpos, hR]⟩
  · have hneg : (Fr.toLocal p) 0 < (Fr.toLocal A) 0 := by rw [hR] at hdiff; nlinarith
    exact ⟨hneg.ne, by simp [not_lt.mpr hneg.le, hR]⟩
  · have hneg : (Fr.toLocal p) 0 < (Fr.toLocal A) 0 := by rw [hR] at hdiff; nlinarith
    exact ⟨hneg.ne, by simp [not_lt.mpr hneg.le, hR]⟩
  · have hpos : (Fr.toLocal A) 0 < (Fr.toLocal p) 0 := by rw [hR] at hdiff; nlinarith
    exact ⟨hpos.ne', by simp [hpos, hR]⟩

open Classical in
private theorem local_lexLt_iff {Fr : Frame} (hax : AxF Fr) (A p q : P) :
    lexLt (Fr.toLocal A) (Fr.toLocal p) (Fr.toLocal q) ↔ lexLt A p q := by
  unfold lexLt
  have hs := Fr.scale_pos
  have h1p := loc1 hax p
  have h1q := loc1 hax q
  have h0p : |(Fr.toLocal p) 0 - (Fr.toLocal A) 0| = Fr.scale * |p 0 - A 0| := by
    have : (Fr.toLocal p) 0 - (Fr.toLocal A) 0 = Fr.scale * (Fr.R 0 0 * (p 0 - A 0)) := by
      rw [loc0 hax, loc0 hax]; ring
    rw [this, abs_mul, abs_mul, abs_of_pos hs]
    have hR : |Fr.R 0 0| = 1 := by rcases axF_sign hax with h | h <;> simp [h]
    rw [hR, one_mul]
  have h0q : |(Fr.toLocal q) 0 - (Fr.toLocal A) 0| = Fr.scale * |q 0 - A 0| := by
    have : (Fr.toLocal q) 0 - (Fr.toLocal A) 0 = Fr.scale * (Fr.R 0 0 * (q 0 - A 0)) := by
      rw [loc0 hax, loc0 hax]; ring
    rw [this, abs_mul, abs_mul, abs_of_pos hs]
    have hR : |Fr.R 0 0| = 1 := by rcases axF_sign hax with h | h <;> simp [h]
    rw [hR, one_mul]
  rw [h1p, h1q, h0p, h0q]
  constructor
  · rintro (h | ⟨he, hx⟩)
    · left; nlinarith
    · right; exact ⟨by nlinarith, by nlinarith⟩
  · rintro (h | ⟨he, hx⟩)
    · left; nlinarith
    · right; exact ⟨by nlinarith, by nlinarith⟩

open Classical in
private theorem stageFunc_toLocal {Fr : Frame} (hax : AxF Fr) (A p : P) (σ : ℝ) :
    stageFunc (Fr.toLocal A) (Fr.R 0 0 * σ) (Fr.toLocal p) = Fr.scale * stageFunc A σ p := by
  have hR2 : Fr.R 0 0 ^ 2 = 1 := by rcases axF_sign hax with h | h <;> simp [h]
  unfold stageFunc
  rw [loc0 hax, loc0 hax, loc1 hax, loc1 hax]
  linear_combination Fr.scale * σ * (p 0 - A 0) * hR2

open Classical in
private theorem colPos_leader_singleton {F : Multiset P} (C : FormCtx F)
    (Fr : Frame) (g : GS F.card (Fin 6)) (i : Fin F.card)
    (ha_pos : g.pos C.a = C.A) (ha_lt : g.lt C.a = leader)
    (hother : ∀ j ≠ C.a, g.lt j ≠ leader)
    (hsee : i = C.a ∨ SeesOpaque g.pos i C.a) :
    colPos (r0 (oview .unlimited (opaqueSight F.card) Fr (cur g) i)) leader = {Fr.toLocal C.A} := by
  ext p
  rw [mem_colPos, Finset.mem_singleton]
  constructor
  · rintro (⟨rfl, hc⟩ | ⟨j, _, _, rfl, hc⟩)
    · have : i = C.a := by by_contra h; exact hother i h hc
      subst this; simp [cur, ha_pos]
    · have : j = C.a := by by_contra h; exact hother j h hc
      subst this; simp [cur, ha_pos]
  · rintro rfl
    rcases hsee with rfl | hs
    · exact Or.inl ⟨by simp [cur, ha_pos], ha_lt⟩
    · by_cases hi : i = C.a
      · subst hi; exact Or.inl ⟨by simp [cur, ha_pos], ha_lt⟩
      · exact Or.inr ⟨C.a, Ne.symm hi, hs, by simp [cur, ha_pos], ha_lt⟩

open Classical in
/-- Helper: if `x ∈ segment ℝ p q` with `x ≠ p` and `lexLt A q p` and `0 < σ*(p 0 - A 0)` and
`0 < σ*(q 0 - A 0)` (or `q 1 < p 1`), then `lexLt A x p`. -/
private theorem lexLt_of_seg_ne {A p q x : P} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hp : 0 < σ * (p 0 - A 0)) (hseg : x ∈ segment ℝ p q) (hxp : x ≠ p)
    (hqp : q 1 < p 1 ∨ (q 1 = p 1 ∧ 0 < σ * (q 0 - A 0) ∧ |q 0 - A 0| < |p 0 - A 0|)) :
    lexLt A x p := by
  obtain ⟨β, hβ0, hβ1, hco⟩ := seg_coord hseg
  have hβpos : 0 < β := by
    rcases eq_or_lt_of_le hβ0 with rfl | hpos
    · exfalso; apply hxp; ext d; have := hco d; simp at this; exact this
    · exact hpos
  rcases hqp with hlt | ⟨heq, hq0, habs⟩
  · left; have := hco 1; nlinarith
  · right
    have hx1 : x 1 = p 1 := by have := hco 1; nlinarith
    refine ⟨hx1, ?_⟩
    have hx0 := hco 0
    rcases hσ with rfl | rfl
    · rw [abs_of_pos (show 0 < q 0 - A 0 by linarith),
          abs_of_pos (show 0 < p 0 - A 0 by linarith)] at habs
      rw [abs_of_pos (show 0 < x 0 - A 0 by nlinarith),
          abs_of_pos (show 0 < p 0 - A 0 by linarith)]
      nlinarith
    · rw [abs_of_neg (show q 0 - A 0 < 0 by linarith),
          abs_of_neg (show p 0 - A 0 < 0 by linarith)] at habs
      rw [abs_of_neg (show x 0 - A 0 < 0 by nlinarith),
          abs_of_neg (show p 0 - A 0 < 0 by linarith)]
      nlinarith

open Classical in
/-- Rule evaluation for `leaderMove false`. -/
private theorem eval_leaderMove_false {F : Multiset P} (C : FormCtx F) (phaseTwo : PatternRule)
    {Fr : Frame} (hax : AxF Fr) {g : GS F.card (Fin 6)}
    (hG : StageGeom C (.leaderMove false) g) (i : Fin F.card) :
    let out := runRule phaseTwo formRule_Formation F (oview .unlimited (opaqueSight F.card) Fr (cur g) i)
    if i = C.a then out.1 = done ∧ Fr.toGlobal out.2 = C.T ⟨0, by have := C.hF; omega⟩
    else out.1 = g.lt i ∧ Fr.toGlobal out.2 = g.pos i := by
  dsimp only
  split_ifs with hi
  · subst hi
    have ha := hG C.a; simp only [↓reduceIte] at ha
    have hother : ∀ j ≠ C.a, g.pos j = C.T (C.idx j) ∧ g.lt j = done := fun j hj => by
      have := hG j; simp only [hj, ↓reduceIte] at this; exact this
    have hl := colPos_leader_singleton C Fr g C.a ha.1 ha.2
      (fun j hj => by rw [(hother j hj).2]; decide) (Or.inl rfl)
    have ⟨hhas, hA⟩ := leaderPos_eq_of_singleton hl
    rw [runRule_hasLeader phaseTwo formRule_Formation F C.hF Fr (cur g) C.a
      (by simp [cur, ha.2]; decide) hhas]
    set w := r0 (oview .unlimited (opaqueSight F.card) Fr (cur g) C.a)
    have hown : w.ownLight = some leader := by simp [w, r0, oview, cur, ha.2]
    have hO : colPos w off = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rcases (mem_colPos Fr (cur g) C.a off p).mp hp with ⟨_, hc⟩ | ⟨j, hja, _, _, hc⟩
      · simp only [cur, ha.2] at hc; exact absurd hc (by decide)
      · simp only [cur, (hother j hja).2] at hc; exact absurd hc (by decide)
    have hM : colPos w terminal = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rcases (mem_colPos Fr (cur g) C.a terminal p).mp hp with ⟨_, hc⟩ | ⟨j, hja, _, _, hc⟩
      · simp only [cur, ha.2] at hc; exact absurd hc (by decide)
      · simp only [cur, (hother j hja).2] at hc; exact absurd hc (by decide)
    have hsee_all : ∀ j ≠ C.a, SeesOpaque g.pos C.a j := by
      intro j hj l hla hlj hmem
      have h1 : g.pos C.a = C.A := ha.1
      have h2 : g.pos j = C.T (C.idx j) := (hother j hj).1
      have h3 : g.pos l = C.T (C.idx l) := (hother l hla).1
      rw [h1, h2, h3] at hmem
      have hne_idx : C.idx j ≠ C.idx l := fun h => hlj (C.idx.injective h).symm
      have hnot := targetPt_not_mem_segment_ref C.hnd (A := C.A) C.hσ C.u_pos
        ⟨0, by have := C.hF; omega⟩ (C.idx j) (C.idx l) hne_idx
      simp only [↓reduceIte] at hnot
      exact hnot (openSegment_subset_segment _ _ _ hmem)
    have hD : colPos w done =
        (Finset.univ.filter fun k : Fin F.card => 0 < k.val).image
          (targetPt F (Fr.toLocal C.A) (Fr.R 0 0 * C.σ) (Fr.scale * C.u)) := by
      ext p
      rw [mem_colPos, Finset.mem_image]
      constructor
      · rintro (⟨_, hc⟩ | ⟨j, hja, _, rfl, _⟩)
        · simp only [cur, ha.2] at hc; exact absurd hc (by decide)
        · refine ⟨C.idx j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.idx_pos_of_ne_a hja⟩, ?_⟩
          simp only [cur, (hother j hja).1, FormCtx.T]
          exact (targetPt_toLocal hax F C.A C.σ C.u (C.idx j)).symm
      · rintro ⟨k, hk, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        let j := C.idx.symm k
        have hja : j ≠ C.a := by
          intro h; have := congrArg (fun x => (C.idx x).val) h
          simp only [j, Equiv.apply_symm_apply, C.hidx_a] at this; omega
        refine Or.inr ⟨j, hja, hsee_all j hja, ?_, (hother j hja).2⟩
        simp only [cur, (hother j hja).1, FormCtx.T, j, Equiv.apply_symm_apply]
        exact (targetPt_toLocal hax F C.A C.σ C.u k).symm
    have hσl := axF_mul_sign hax C.hσ
    have hul : 0 < Fr.scale * C.u := mul_pos Fr.scale_pos C.u_pos
    have h4 : colPos w off = ∅ ∧ colPos w terminal = ∅ ∧
        ∃ (σ' u' : ℝ), (σ' = 1 ∨ σ' = -1) ∧ 0 < u' ∧
          colPos w done = (Finset.univ.filter fun j : Fin F.card => 0 < j.val).image
            (targetPt F (leaderPos w) σ' u') :=
      ⟨hO, hM, Fr.R 0 0 * C.σ, Fr.scale * C.u, hσl, hul, by rw [hA]; exact hD⟩
    have h0 : 0 < F.card := by have := C.hF; omega
    change (formRule_Formation F w).1 = done ∧ Fr.toGlobal (formRule_Formation F w).2 = C.T ⟨0, by have := C.hF; omega⟩
    rw [formRule_leader hown]; unfold formRuleLead; dsimp only
    simp only [h4, h0, ↓reduceDIte]
    have hspec := Classical.choose_spec (Classical.choose_spec h4.2.2)
    set σ' := Classical.choose h4.2.2
    set u' := Classical.choose (Classical.choose_spec h4.2.2)
    have hDeq : (Finset.univ.filter fun j : Fin F.card => 0 < j.val).image
        (targetPt F (Fr.toLocal C.A) (Fr.R 0 0 * C.σ) (Fr.scale * C.u)) =
      (Finset.univ.filter fun j : Fin F.card => 0 < j.val).image
        (targetPt F (Fr.toLocal C.A) σ' u') := by
      ext p
      rw [← hD, hspec.2.2, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, congrArg (fun q => targetPt F q σ' u' k) hA.symm⟩
      · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, congrArg (fun q => targetPt F q σ' u' k) hA⟩
    have ⟨hσeq, hueq⟩ := stage4_param_unique C.hnd C.hF hσl hspec.1 hul hspec.2.1 hDeq
    refine ⟨rfl, ?_⟩
    change Fr.toGlobal (targetPt F (leaderPos w) σ' u' ⟨0, h0⟩) = C.T ⟨0, h0⟩
    rw [show σ' = Fr.R 0 0 * C.σ from hσeq, show u' = Fr.scale * C.u from hueq, hA]
    exact targetPt_toGlobal hax F C.A C.σ C.u ⟨0, h0⟩
  · have hi' := hG i; simp only [hi, ↓reduceIte] at hi'
    rw [runRule_done phaseTwo formRule_Formation F Fr (cur g) i hi'.2]
    exact ⟨hi'.2.symm, Fr.toGlobal_toLocal _⟩

open Classical in
/-- Rule evaluation for `placing k false`. -/
private theorem eval_placing_false {F : Multiset P} (C : FormCtx F) (phaseTwo : PatternRule)
    {Fr : Frame} (hax : AxF Fr) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < F.card)
    {g : GS F.card (Fin 6)} (hG : StageGeom C (.placing k hk1 hkn false) g) (i : Fin F.card) :
    let out := runRule phaseTwo formRule_Formation F (oview .unlimited (opaqueSight F.card) Fr (cur g) i)
    if (C.idx i).val = k then out.1 = done ∧ Fr.toGlobal out.2 = C.T (C.idx i)
    else out.1 = g.lt i ∧ Fr.toGlobal out.2 = g.pos i := by
  dsimp only
  have ha := hG C.a; simp only [↓reduceIte] at ha
  have hother : ∀ j ≠ C.a, g.lt j ≠ leader := fun j hj => by
    have := hG j; simp only [hj, ↓reduceIte] at this
    split_ifs at this <;> (rw [this.2]; decide)
  have hS_pos : ∀ j, j ≠ C.a → (C.idx j).val ≤ k → g.pos j = C.S (C.idx j).val ∧ g.lt j = terminal := by
    intro j hj hle; have := hG j; simp only [hj, hle, ↓reduceIte] at this; exact this
  have hT_pos : ∀ j, k < (C.idx j).val → g.pos j = C.T (C.idx j) ∧ g.lt j = done := by
    intro j hgt
    have hj : j ≠ C.a := fun h => by rw [h, C.hidx_a] at hgt; omega
    have hle : ¬ (C.idx j).val ≤ k := by omega
    have := hG j; simp only [hj, hle, ↓reduceIte] at this; exact this
  have hS1_lt : ∀ l, l ≠ C.a → l ≠ C.r 1 (by have := C.hF; omega) → C.S 1 1 < g.pos l 1 := by
    intro l hla hl1
    have hl_pos : 1 < (C.idx l).val := by
      have h1 := C.idx_pos_of_ne_a hla
      have hne : (C.idx l).val ≠ 1 := fun h => hl1 (C.idx.injective (Fin.ext (by rw [C.idx_r]; exact h)))
      omega
    by_cases hle : (C.idx l).val ≤ k
    · rw [(hS_pos l hla hle).1]
      exact stagePt_y_strictMono C.hF (A := C.A) (σ := C.σ) C.u_pos hl_pos
    · rw [(hT_pos l (by omega)).1]
      have h1 := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos (k := 1) le_rfl (by have := C.hF; omega)).2
      have h2 := targetPt_y_gt_six C.hnd (A := C.A) (σ := C.σ) C.u_pos (C.idx l)
      linarith [C.u_pos]
  by_cases hi_gt : k < (C.idx i).val
  · have hne : (C.idx i).val ≠ k := by omega
    simp only [hne, ↓reduceIte]
    rw [runRule_done phaseTwo formRule_Formation F Fr (cur g) i (hT_pos i hi_gt).2]
    exact ⟨(hT_pos i hi_gt).2.symm, Fr.toGlobal_toLocal _⟩
  · by_cases hi_a : i = C.a
    · subst hi_a
      have hne : (C.idx C.a).val ≠ k := by rw [C.hidx_a]; omega
      simp only [hne, ↓reduceIte]
      have hl := colPos_leader_singleton C Fr g C.a ha.1 ha.2 hother (Or.inl rfl)
      have ⟨hhas, _⟩ := leaderPos_eq_of_singleton hl
      rw [runRule_hasLeader phaseTwo formRule_Formation F C.hF Fr (cur g) C.a
        (by simp [cur, ha.2]; decide) hhas]
      set w := r0 (oview .unlimited (opaqueSight F.card) Fr (cur g) C.a)
      have hsee1 : SeesOpaque g.pos C.a (C.r 1 (by have := C.hF; omega)) := by
        intro l hla hl1 hmem
        obtain ⟨β, hβ0, hβ1, hco⟩ := openSeg_coord hmem
        have h1 : g.pos (C.r 1 (by have := C.hF; omega)) = C.S 1 := by
          have := (hS_pos (C.r 1 (by have := C.hF; omega)) (C.r_ne_a le_rfl _) (by rw [C.idx_r]; exact hk1)).1
          simpa [C.idx_r] using this
        have hA1 : C.A 1 < C.S 1 1 := by
          have := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos (k := 1) le_rfl (by have := C.hF; omega)).1
          linarith [C.u_pos]
        have hl_y := hS1_lt l hla hl1
        have hco1 := hco 1
        rw [ha.1, h1] at hco1
        nlinarith
      have hMne : colPos w terminal ≠ ∅ := by
        intro hemp
        have hmem : Fr.toLocal (C.S 1) ∈ colPos w terminal := by
          rw [mem_colPos]
          refine Or.inr ⟨C.r 1 (by have := C.hF; omega), C.r_ne_a le_rfl _, hsee1, ?_, ?_⟩
          · have := (hS_pos (C.r 1 (by have := C.hF; omega)) (C.r_ne_a le_rfl _) (by rw [C.idx_r]; exact hk1)).1
            simp [cur, this, C.idx_r]
          · exact (hS_pos (C.r 1 (by have := C.hF; omega)) (C.r_ne_a le_rfl _) (by rw [C.idx_r]; exact hk1)).2
        rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
      have hown : w.ownLight = some leader := by simp [w, r0, oview, cur, ha.2]
      change (formRule_Formation F w).1 = g.lt C.a ∧ Fr.toGlobal (formRule_Formation F w).2 = g.pos C.a
      rw [formRule_leader hown]; unfold formRuleLead; dsimp only
      have hno4 : ¬ (colPos w off = ∅ ∧ colPos w terminal = ∅ ∧
          ∃ (σ' u' : ℝ), (σ' = 1 ∨ σ' = -1) ∧ 0 < u' ∧
            colPos w done = (Finset.univ.filter fun j : Fin F.card => 0 < j.val).image
              (targetPt F (leaderPos w) σ' u')) := fun h4 => hMne h4.2.1
      simp only [hno4, ↓reduceDIte]
      exact stay_noop Fr g C.a
    · -- i ≠ C.a and (C.idx i).val ≤ k
      have hi_le : (C.idx i).val ≤ k := by omega
      have hi_pos : 1 ≤ (C.idx i).val := C.idx_pos_of_ne_a hi_a
      have hi_gt := hS_pos i hi_a hi_le
      have hsee_a : SeesOpaque g.pos i C.a := by
        intro l hli hla hmem
        rw [hi_gt.1, ha.1] at hmem
        by_cases hl_le : (C.idx l).val ≤ k
        · rw [(hS_pos l hla hl_le).1] at hmem
          have hne_idx : (C.idx l).val ≠ (C.idx i).val := fun h => hli (C.idx.injective (Fin.ext h))
          exact stagePt_not_mem_openSegment_leader C.hF C.hσ C.u_pos (C.idx l).isLt (C.idx i).isLt hne_idx
            (by rwa [openSegment_symm])
        · rw [(hT_pos l (by omega)).1] at hmem
          obtain ⟨β, hβ0, hβ1, hco⟩ := openSeg_coord hmem
          have h1 := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos hi_pos (C.idx i).isLt).2
          have h2 := targetPt_y_gt_six C.hnd (A := C.A) (σ := C.σ) C.u_pos (C.idx l)
          have hco1 := hco 1
          nlinarith [C.u_pos]
      have hl := colPos_leader_singleton C Fr g i ha.1 ha.2 hother (Or.inr hsee_a)
      have ⟨hhas, hA⟩ := leaderPos_eq_of_singleton hl
      rw [runRule_hasLeader phaseTwo formRule_Formation F C.hF Fr (cur g) i
        (by simp [cur, hi_gt.2]; decide) hhas]
      set w := r0 (oview .unlimited (opaqueSight F.card) Fr (cur g) i)
      have hown : w.ownLight = some terminal := by simp [w, r0, oview, cur, hi_gt.2]
      have hO : colPos w off = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        rcases (mem_colPos Fr (cur g) i off p).mp hp with ⟨_, hc⟩ | ⟨j, _, _, _, hc⟩
        · simp only [cur, hi_gt.2] at hc; exact absurd hc (by decide)
        · have hj := hG j
          by_cases hja : j = C.a
          · simp only [cur, hja, ha.2] at hc; exact absurd hc (by decide)
          · by_cases hjl : (C.idx j).val ≤ k
            · simp only [cur, (hS_pos j hja hjl).2] at hc; exact absurd hc (by decide)
            · simp only [cur, (hT_pos j (by omega)).2] at hc; exact absurd hc (by decide)
      have hsee_S : ∀ j, j ≠ C.a → (C.idx j).val ≤ k → j ≠ i → SeesOpaque g.pos i j := by
        intro j hja hjl hji l hli hlj hmem
        rw [hi_gt.1, (hS_pos j hja hjl).1] at hmem
        by_cases hla : l = C.a
        · subst hla; rw [ha.1] at hmem
          obtain ⟨β, hβ0, hβ1, hco⟩ := openSeg_coord hmem
          have h1 := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos hi_pos (C.idx i).isLt).1
          have h2 := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos (C.idx_pos_of_ne_a hja) (C.idx j).isLt).1
          have hco1 := hco 1; nlinarith [C.u_pos]
        · by_cases hll : (C.idx l).val ≤ k
          · rw [(hS_pos l hla hll).1] at hmem
            exact stagePt_not_mem_openSegment C.hF C.hσ C.u_pos
              (fun h => hli (C.idx.injective (Fin.ext h)))
              (fun h => hlj (C.idx.injective (Fin.ext h))) hmem
          · rw [(hT_pos l (by omega)).1] at hmem
            obtain ⟨β, hβ0, hβ1, hco⟩ := openSeg_coord hmem
            have h1 := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos hi_pos (C.idx i).isLt).2
            have h2 := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos (C.idx_pos_of_ne_a hja) (C.idx j).isLt).2
            have h3 := targetPt_y_gt_six C.hnd (A := C.A) (σ := C.σ) C.u_pos (C.idx l)
            have hco1 := hco 1; nlinarith [C.u_pos]
      have hσl := axF_mul_sign hax C.hσ
      have hul : 0 < Fr.scale * C.u := mul_pos Fr.scale_pos C.u_pos
      have hM : colPos w terminal =
          (Finset.Icc 1 k).image (stagePt F.card (Fr.toLocal C.A) (Fr.R 0 0 * C.σ) (Fr.scale * C.u)) := by
        ext p
        rw [mem_colPos, Finset.mem_image]
        constructor
        · rintro (⟨rfl, _⟩ | ⟨j, _, _, rfl, hc⟩)
          · refine ⟨(C.idx i).val, Finset.mem_Icc.mpr ⟨hi_pos, hi_le⟩, ?_⟩
            simp only [cur, hi_gt.1, FormCtx.S]
            exact (stagePt_toLocal hax F.card C.A C.σ C.u (C.idx i).val).symm
          · have hja : j ≠ C.a := fun h => by simp only [cur, h, ha.2] at hc; exact absurd hc (by decide)
            have hjl : (C.idx j).val ≤ k := by
              by_contra hgt; have := (hT_pos j (by omega)).2; simp only [cur, this] at hc; exact absurd hc (by decide)
            refine ⟨(C.idx j).val, Finset.mem_Icc.mpr ⟨C.idx_pos_of_ne_a hja, hjl⟩, ?_⟩
            simp only [cur, (hS_pos j hja hjl).1, FormCtx.S]
            exact (stagePt_toLocal hax F.card C.A C.σ C.u (C.idx j).val).symm
        · rintro ⟨t, ht, rfl⟩
          rw [Finset.mem_Icc] at ht
          let j := C.r t (by omega)
          have hja : j ≠ C.a := C.r_ne_a ht.1 (by omega)
          have hjl : (C.idx j).val ≤ k := by rw [C.idx_r]; exact ht.2
          by_cases hji : j = i
          · refine Or.inl ⟨?_, hi_gt.2⟩
            have hidx_i : (C.idx i).val = t := by rw [← hji, C.idx_r]
            simp only [cur, hi_gt.1, hidx_i]
            exact (stagePt_toLocal hax F.card C.A C.σ C.u t).symm
          · refine Or.inr ⟨j, hji, hsee_S j hja hjl hji, ?_, (hS_pos j hja hjl).2⟩
            have hidx_j : (C.idx j).val = t := C.idx_r t (by omega)
            simp only [cur, (hS_pos j hja hjl).1, hidx_j]
            exact (stagePt_toLocal hax F.card C.A C.σ C.u t).symm
      have h3 : ∃ (σ' u' : ℝ), (σ' = 1 ∨ σ' = -1) ∧ 0 < u' ∧
          stagePt F.card (leaderPos w) σ' u' 1 ∈ colPos w terminal ∧
          (∀ p ∈ colPos w terminal, ∃ j ∈ Finset.Icc 1 (F.card - 1),
            p = stagePt F.card (leaderPos w) σ' u' j) := by
        refine ⟨Fr.R 0 0 * C.σ, Fr.scale * C.u, hσl, hul, ?_, ?_⟩
        · rw [hA, hM]; exact Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩, rfl⟩
        · intro p hp
          rw [hM] at hp
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
          rw [Finset.mem_Icc] at ht
          exact ⟨t, Finset.mem_Icc.mpr ⟨ht.1, by omega⟩, by rw [hA]⟩
      change if (C.idx i).val = k then (formRule_Formation F w).1 = done ∧ Fr.toGlobal (formRule_Formation F w).2 = C.T (C.idx i)
        else (formRule_Formation F w).1 = g.lt i ∧ Fr.toGlobal (formRule_Formation F w).2 = g.pos i
      rw [formRule_terminal hown]; unfold formRuleTerm; dsimp only
      simp only [h3, ↓reduceDIte]
      set σ' := Classical.choose h3
      set u' := Classical.choose (Classical.choose_spec h3)
      have hspec := Classical.choose_spec (Classical.choose_spec h3)
      have hMsub : ∀ p ∈ colPos w terminal, ∃ t ∈ Finset.Icc 1 (F.card - 1),
          p = stagePt F.card (Fr.toLocal C.A) (Fr.R 0 0 * C.σ) (Fr.scale * C.u) t := by
        intro p hp; rw [hM] at hp
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
        rw [Finset.mem_Icc] at ht
        exact ⟨t, Finset.mem_Icc.mpr ⟨ht.1, by omega⟩, rfl⟩
      have ⟨hσeq, hueq⟩ := stage3_param_unique C.hF hσl hspec.1 hul hspec.2.1
        (by rw [← hA]; exact hspec.2.2.1) hMsub
      have hidx_ex : ∃ m' : Fin F.card, 0 < m'.val ∧
          w.own = stagePt F.card (leaderPos w) σ' u' m'.val := by
        refine ⟨C.idx i, by omega, ?_⟩
        rw [show σ' = Fr.R 0 0 * C.σ from hσeq, show u' = Fr.scale * C.u from hueq, hA]
        simp only [w, r0, oview, cur, hi_gt.1]
        exact stagePt_toLocal hax F.card C.A C.σ C.u (C.idx i).val
      simp only [hidx_ex, σ', u', ↓reduceDIte]
      set m' := Classical.choose hidx_ex
      have hm'_spec := Classical.choose_spec hidx_ex
      have hm'_eq : m' = C.idx i := by
        have h1 : stagePt F.card (Fr.toLocal C.A) (Fr.R 0 0 * C.σ) (Fr.scale * C.u) m'.val =
            stagePt F.card (Fr.toLocal C.A) (Fr.R 0 0 * C.σ) (Fr.scale * C.u) (C.idx i).val := by
          calc stagePt F.card (Fr.toLocal C.A) (Fr.R 0 0 * C.σ) (Fr.scale * C.u) m'.val
              = stagePt F.card (leaderPos w) σ' u' m'.val := by rw [show σ' = Fr.R 0 0 * C.σ from hσeq, show u' = Fr.scale * C.u from hueq, hA]
            _ = w.own := hm'_spec.2.symm
            _ = Fr.toLocal (C.S (C.idx i).val) := by simp [w, r0, oview, cur, hi_gt.1]
            _ = stagePt F.card (Fr.toLocal C.A) (Fr.R 0 0 * C.σ) (Fr.scale * C.u) (C.idx i).val :=
                stagePt_toLocal hax F.card C.A C.σ C.u (C.idx i).val
        exact Fin.ext (stagePt_inj hσl hul h1)
      by_cases hik : (C.idx i).val = k
      · simp only [hik, ↓reduceIte]
        have hDsub : (Finset.univ.filter fun j : Fin F.card => m'.val < j.val).image
            (targetPt F (leaderPos w) σ' u') ⊆ colPos w done := by
          intro p hp
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          rw [hm'_eq, hik] at ht
          let j := C.idx.symm t
          have hjt : k < (C.idx j).val := by simp [j]; exact ht
          have hji : j ≠ i := fun h => by rw [h, hik] at hjt; omega
          have hsee_j : SeesOpaque g.pos i j := by
            intro l hli hlj hmem
            rw [hi_gt.1, (hT_pos j hjt).1] at hmem
            by_cases hla : l = C.a
            · subst hla; rw [ha.1] at hmem
              obtain ⟨β, hβ0, hβ1, hco⟩ := openSeg_coord hmem
              have h1 := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos hi_pos (C.idx i).isLt).1
              have h2 := targetPt_y_gt_six C.hnd (A := C.A) (σ := C.σ) C.u_pos (C.idx j)
              have hco1 := hco 1; nlinarith [C.u_pos]
            · by_cases hll : (C.idx l).val ≤ k
              · rw [(hS_pos l hla hll).1] at hmem
                have hlt_l : (C.idx l).val < (C.idx i).val := by
                  have hne : (C.idx l).val ≠ (C.idx i).val := fun h => hli (C.idx.injective (Fin.ext h))
                  omega
                obtain ⟨β, hβ0, hβ1, hco⟩ := openSeg_coord hmem
                have h1 := stagePt_y_strictMono C.hF (A := C.A) (σ := C.σ) C.u_pos hlt_l
                have h2 := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos hi_pos (C.idx i).isLt).2
                have h3 := targetPt_y_gt_six C.hnd (A := C.A) (σ := C.σ) C.u_pos (C.idx j)
                have hco1 := hco 1; nlinarith [C.u_pos]
              · rw [(hT_pos l (by omega)).1] at hmem
                have hne_idx : C.idx j ≠ C.idx l := fun h => hlj (C.idx.injective h).symm
                have hnot := targetPt_not_mem_segment_ref C.hnd (A := C.A) C.hσ C.u_pos
                  (C.idx i) (C.idx j) (C.idx l) hne_idx
                have hne0 : (C.idx i).val ≠ 0 := by omega
                simp only [hne0, ↓reduceIte] at hnot
                exact hnot (openSegment_subset_segment _ _ _ hmem)
          rw [mem_colPos]
          refine Or.inr ⟨j, hji, hsee_j, ?_, (hT_pos j hjt).2⟩
          rw [show σ' = Fr.R 0 0 * C.σ from hσeq, show u' = Fr.scale * C.u from hueq, hA]
          simp only [cur, (hT_pos j hjt).1, j, Equiv.apply_symm_apply]
          exact (targetPt_toLocal hax F C.A C.σ C.u t).symm
        have hcond : colPos w off = ∅ ∧
            colPos w terminal = (Finset.Icc 1 m'.val).image (stagePt F.card (leaderPos w) σ' u') ∧
            (Finset.univ.filter fun j : Fin F.card => m'.val < j.val).image
              (targetPt F (leaderPos w) σ' u') ⊆ colPos w done :=
          ⟨hO, by rw [show σ' = Fr.R 0 0 * C.σ from hσeq, show u' = Fr.scale * C.u from hueq, hA, hm'_eq, hik]; exact hM, hDsub⟩
        split_ifs with hc
        · refine ⟨rfl, ?_⟩
          change Fr.toGlobal (targetPt F (leaderPos w) σ' u' m') = C.T (C.idx i)
          rw [show σ' = Fr.R 0 0 * C.σ from hσeq, show u' = Fr.scale * C.u from hueq, hA, hm'_eq]
          exact targetPt_toGlobal hax F C.A C.σ C.u (C.idx i)
        · exact absurd hcond hc
      · simp only [hik, ↓reduceIte]
        split_ifs with hc
        · exfalso
          have hL : (colPos w terminal).card = k := by
            rw [hM, Finset.card_image_of_injective _ (stagePt_inj hσl hul), Nat.card_Icc]; omega
          have hR : (Finset.image (stagePt F.card (leaderPos w) σ' u') (Finset.Icc 1 m'.val)).card = (C.idx i).val := by
            rw [Finset.card_image_of_injective _ (stagePt_inj hspec.1 hspec.2.1), Nat.card_Icc, hm'_eq]; omega
          have hcard_eq : (colPos w terminal).card =
              (Finset.image (stagePt F.card (leaderPos w) σ' u') (Finset.Icc 1 m'.val)).card :=
            congrArg Finset.card hc.2.1
          omega
        · exact stay_noop Fr g i




open Classical in
/-- Rule evaluation for `placing k true` on any robot `i` other than the moving robot `r_k`. -/
private theorem eval_placing_true {F : Multiset P} (C : FormCtx F) (phaseTwo : PatternRule)
    {Fr : Frame} (hax : AxF Fr) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < F.card)
    {g : GS F.card (Fin 6)} (hG : StageGeom C (.placing k hk1 hkn true) g)
    (i : Fin F.card) (hnm : ¬ isMovingRobot C (.placing k hk1 hkn true) i) :
    let out := runRule phaseTwo formRule_Formation F (oview .unlimited (opaqueSight F.card) Fr (cur g) i)
    out.1 = g.lt i ∧ Fr.toGlobal out.2 = g.pos i := by
  dsimp only
  simp only [isMovingRobot] at hnm
  have ha := hG C.a; simp only [↓reduceIte] at ha
  have hother : ∀ j ≠ C.a, g.lt j ≠ leader := fun j hj => by
    have := hG j; simp only [hj, ↓reduceIte] at this
    split_ifs at this
    · rw [this.2]; decide
    · rw [this.2.2.1]; decide
    · rw [this.2]; decide
  have hS_pos : ∀ j, j ≠ C.a → (C.idx j).val < k → g.pos j = C.S (C.idx j).val ∧ g.lt j = terminal := by
    intro j hj hlt; have := hG j; simp only [hj, hlt, ↓reduceIte] at this; exact this
  have hM_pos : ∀ j, (C.idx j).val = k →
      g.pos j ∈ segment ℝ (C.S k) (C.T (C.idx j)) ∧ g.pos j ≠ C.T (C.idx j) ∧ g.lt j = done := by
    intro j heq
    have hj : j ≠ C.a := fun h => by rw [h, C.hidx_a] at heq; omega
    have hlt : ¬ (C.idx j).val < k := by omega
    have := hG j; simp only [hj, hlt, ↓reduceIte] at this; simp only [heq, ↓reduceIte] at this
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  have hT_pos : ∀ j, k < (C.idx j).val → g.pos j = C.T (C.idx j) ∧ g.lt j = done := by
    intro j hgt
    have hj : j ≠ C.a := fun h => by rw [h, C.hidx_a] at hgt; omega
    have hlt : ¬ (C.idx j).val < k := by omega
    have hne : ¬ (C.idx j).val = k := by omega
    have := hG j; simp only [hj, hlt, hne, ↓reduceIte] at this; exact this
  have hq_y : ∀ j, (C.idx j).val = k → C.S k 1 ≤ g.pos j 1 := by
    intro j heq
    obtain ⟨β, hβ0, hβ1, hco⟩ := seg_coord (hM_pos j heq).1
    have h1 := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos hk1 hkn).2
    have h2 := targetPt_y_gt_six C.hnd (A := C.A) (σ := C.σ) C.u_pos (C.idx j)
    have hco1 := hco 1; nlinarith [C.u_pos]
  by_cases hi_gt : k < (C.idx i).val
  · rw [runRule_done phaseTwo formRule_Formation F Fr (cur g) i (hT_pos i hi_gt).2]
    exact ⟨(hT_pos i hi_gt).2.symm, Fr.toGlobal_toLocal _⟩
  · by_cases hi_a : i = C.a
    · subst hi_a
      have hl := colPos_leader_singleton C Fr g C.a ha.1 ha.2 hother (Or.inl rfl)
      have ⟨hhas, hA⟩ := leaderPos_eq_of_singleton hl
      rw [runRule_hasLeader phaseTwo formRule_Formation F C.hF Fr (cur g) C.a
        (by simp [cur, ha.2]; decide) hhas]
      set w := r0 (oview .unlimited (opaqueSight F.card) Fr (cur g) C.a)
      have hown : w.ownLight = some leader := by simp [w, r0, oview, cur, ha.2]
      change (formRule_Formation F w).1 = g.lt C.a ∧ Fr.toGlobal (formRule_Formation F w).2 = g.pos C.a
      rw [formRule_leader hown]; unfold formRuleLead; dsimp only
      by_cases h4 : colPos w off = ∅ ∧ colPos w terminal = ∅ ∧
          ∃ (σ' u' : ℝ), (σ' = 1 ∨ σ' = -1) ∧ 0 < u' ∧
            colPos w done = (Finset.univ.filter fun j : Fin F.card => 0 < j.val).image
              (targetPt F (leaderPos w) σ' u')
      swap
      · simp only [h4, ↓reduceDIte]; exact stay_noop Fr g C.a
      · exfalso
        by_cases hk2 : 1 < k
        · -- r_1 is at S_1 (terminal) and visible to a
          have hsee1 : SeesOpaque g.pos C.a (C.r 1 (by have := C.hF; omega)) := by
            intro l hla hl1 hmem
            obtain ⟨β, hβ0, hβ1, hco⟩ := openSeg_coord hmem
            have h1 : g.pos (C.r 1 (by have := C.hF; omega)) = C.S 1 := by
              have := (hS_pos (C.r 1 (by have := C.hF; omega)) (C.r_ne_a le_rfl _) (by rw [C.idx_r]; exact hk2)).1
              simpa [C.idx_r] using this
            have hA1 : C.A 1 < C.S 1 1 := by
              have := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos (k := 1) le_rfl (by have := C.hF; omega)).1
              linarith [C.u_pos]
            have hl_gt : C.S 1 1 < g.pos l 1 := by
              have h1l : 1 < (C.idx l).val := by
                have hpos := C.idx_pos_of_ne_a hla
                have hne : (C.idx l).val ≠ 1 := fun h => hl1 (C.idx.injective (Fin.ext (by rw [C.idx_r]; exact h)))
                omega
              by_cases hll : (C.idx l).val < k
              · rw [(hS_pos l hla hll).1]; exact stagePt_y_strictMono C.hF (A := C.A) (σ := C.σ) C.u_pos h1l
              · by_cases hle : (C.idx l).val = k
                · exact lt_of_lt_of_le (stagePt_y_strictMono C.hF (A := C.A) (σ := C.σ) C.u_pos hk2) (hq_y l hle)
                · rw [(hT_pos l (by omega)).1]
                  have h1' := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos (k := 1) le_rfl (by have := C.hF; omega)).2
                  have h2' := targetPt_y_gt_six C.hnd (A := C.A) (σ := C.σ) C.u_pos (C.idx l)
                  linarith
            have hco1 := hco 1; rw [ha.1, h1] at hco1; nlinarith
          have hmem : Fr.toLocal (C.S 1) ∈ colPos w terminal := by
            rw [mem_colPos]
            refine Or.inr ⟨C.r 1 (by have := C.hF; omega), C.r_ne_a le_rfl _, hsee1, ?_, ?_⟩
            · have := (hS_pos (C.r 1 (by have := C.hF; omega)) (C.r_ne_a le_rfl _) (by rw [C.idx_r]; exact hk2)).1
              simp [cur, this, C.idx_r]
            · exact (hS_pos (C.r 1 (by have := C.hF; omega)) (C.r_ne_a le_rfl _) (by rw [C.idx_r]; exact hk2)).2
          rw [h4.2.1] at hmem; exact Finset.notMem_empty _ hmem
        · -- k = 1: apply stage4_flight_no_match
          have hk_eq : k = 1 := by omega
          subst hk_eq
          let r1 := C.r 1 (by have := C.hF; omega)
          have hr1_idx : (C.idx r1).val = 1 := C.idx_r 1 _
          have hr1_ne : g.pos r1 ≠ C.T ⟨1, by have := C.hF; omega⟩ := by
            have := (hM_pos r1 hr1_idx).2.1
            have hfin : C.idx r1 = ⟨1, by have := C.hF; omega⟩ := Fin.ext hr1_idx
            rwa [hfin] at this
          have hq_loc : Fr.toLocal (g.pos r1) ≠
              targetPt F (Fr.toLocal C.A) (Fr.R 0 0 * C.σ) (Fr.scale * C.u) ⟨1, by have := C.hF; omega⟩ := by
            intro h
            rw [← targetPt_toLocal hax] at h
            exact hr1_ne (toLocal_inj Fr h)
          have hDsub : colPos w done ⊆ insert (Fr.toLocal (g.pos r1))
              ((Finset.univ.filter fun j : Fin F.card => 1 < j.val).image
                (targetPt F (Fr.toLocal C.A) (Fr.R 0 0 * C.σ) (Fr.scale * C.u))) := by
            intro p hp
            rcases (mem_colPos Fr (cur g) C.a done p).mp hp with ⟨_, hc⟩ | ⟨j, hja, _, rfl, _⟩
            · simp only [cur, ha.2] at hc; exact absurd hc (by decide)
            · by_cases hj1 : (C.idx j).val = 1
              · have hjr : j = r1 := C.idx.injective (Fin.ext (hj1.trans hr1_idx.symm))
                subst hjr; exact Finset.mem_insert_self _ _
              · have hjgt : 1 < (C.idx j).val := by have := C.idx_pos_of_ne_a hja; omega
                refine Finset.mem_insert_of_mem (Finset.mem_image.mpr
                  ⟨C.idx j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjgt⟩, ?_⟩)
                simp only [cur, (hT_pos j hjgt).1, FormCtx.T]
                exact (targetPt_toLocal hax F C.A C.σ C.u (C.idx j)).symm
          have hσl := axF_mul_sign hax C.hσ
          have hul : 0 < Fr.scale * C.u := mul_pos Fr.scale_pos C.u_pos
          have hno := stage4_flight_no_match C.hnd C.hF hσl hul hq_loc hDsub
          exact hno (by rw [← hA]; exact h4.2.2)
    · -- i ≠ C.a and (C.idx i).val < k
      have hi_lt : (C.idx i).val < k := by omega
      have hi_pos : 1 ≤ (C.idx i).val := C.idx_pos_of_ne_a hi_a
      have hi_gt := hS_pos i hi_a hi_lt
      have hsee_a : SeesOpaque g.pos i C.a := by
        intro l hli hla hmem
        rw [hi_gt.1, ha.1] at hmem
        by_cases hll : (C.idx l).val < k
        · rw [(hS_pos l hla hll).1] at hmem
          exact stagePt_not_mem_openSegment_leader C.hF C.hσ C.u_pos (C.idx l).isLt (C.idx i).isLt
            (fun h => hli (C.idx.injective (Fin.ext h))) (by rwa [openSegment_symm])
        · obtain ⟨β, hβ0, hβ1, hco⟩ := openSeg_coord hmem
          have hco1 := hco 1
          have h1 := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos hi_pos (C.idx i).isLt).2
          have hA_lt : C.A 1 < C.S (C.idx i).val 1 := by
            have := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos hi_pos (C.idx i).isLt).1; linarith [C.u_pos]
          by_cases hle : (C.idx l).val = k
          · have h2 := lt_of_lt_of_le (stagePt_y_strictMono C.hF (A := C.A) (σ := C.σ) C.u_pos hi_lt) (hq_y l hle)
            nlinarith
          · rw [(hT_pos l (by omega)).1] at hco1
            have h2 := targetPt_y_gt_six C.hnd (A := C.A) (σ := C.σ) C.u_pos (C.idx l)
            nlinarith [C.u_pos]
      have hl := colPos_leader_singleton C Fr g i ha.1 ha.2 hother (Or.inr hsee_a)
      have ⟨hhas, hA⟩ := leaderPos_eq_of_singleton hl
      rw [runRule_hasLeader phaseTwo formRule_Formation F C.hF Fr (cur g) i
        (by simp [cur, hi_gt.2]; decide) hhas]
      set w := r0 (oview .unlimited (opaqueSight F.card) Fr (cur g) i)
      have hown : w.ownLight = some terminal := by simp [w, r0, oview, cur, hi_gt.2]
      have hσl := axF_mul_sign hax C.hσ
      have hul : 0 < Fr.scale * C.u := mul_pos Fr.scale_pos C.u_pos
      change (formRule_Formation F w).1 = g.lt i ∧ Fr.toGlobal (formRule_Formation F w).2 = g.pos i
      rw [formRule_terminal hown]; unfold formRuleTerm; dsimp only
      split_ifs with h3' hidx' hc
      · exfalso
        set σ' := Classical.choose h3'
        set u' := Classical.choose (Classical.choose_spec h3')
        have hspec := Classical.choose_spec (Classical.choose_spec h3')
        have hMsub : ∀ p ∈ colPos w terminal, ∃ t ∈ Finset.Icc 1 (F.card - 1),
            p = stagePt F.card (Fr.toLocal C.A) (Fr.R 0 0 * C.σ) (Fr.scale * C.u) t := by
          intro p hp
          rcases (mem_colPos Fr (cur g) i terminal p).mp hp with ⟨rfl, _⟩ | ⟨j, _, _, rfl, hcj⟩
          · refine ⟨(C.idx i).val, Finset.mem_Icc.mpr ⟨hi_pos, by omega⟩, ?_⟩
            simp only [cur, hi_gt.1, FormCtx.S]
            exact stagePt_toLocal hax F.card C.A C.σ C.u (C.idx i).val
          · have hja : j ≠ C.a := fun h => by simp only [cur, h, ha.2] at hcj; exact absurd hcj (by decide)
            have hjl : (C.idx j).val < k := by
              by_contra hge
              by_cases he : (C.idx j).val = k
              · have := (hM_pos j he).2.2; simp only [cur, this] at hcj; exact absurd hcj (by decide)
              · have := (hT_pos j (by omega)).2; simp only [cur, this] at hcj; exact absurd hcj (by decide)
            refine ⟨(C.idx j).val, Finset.mem_Icc.mpr ⟨C.idx_pos_of_ne_a hja, by omega⟩, ?_⟩
            simp only [cur, (hS_pos j hja hjl).1, FormCtx.S]
            exact stagePt_toLocal hax F.card C.A C.σ C.u (C.idx j).val
        have ⟨hσeq, hueq⟩ := stage3_param_unique C.hF hσl hspec.1 hul hspec.2.1
          (by rw [← hA]; exact hspec.2.2.1) hMsub
        set m' := Classical.choose hidx'
        have hm'_spec := Classical.choose_spec hidx'
        have hm'_eq : m' = C.idx i := by
          have h1 : stagePt F.card (Fr.toLocal C.A) (Fr.R 0 0 * C.σ) (Fr.scale * C.u) m'.val =
              stagePt F.card (Fr.toLocal C.A) (Fr.R 0 0 * C.σ) (Fr.scale * C.u) (C.idx i).val := by
            calc stagePt F.card (Fr.toLocal C.A) (Fr.R 0 0 * C.σ) (Fr.scale * C.u) m'.val
                = stagePt F.card (leaderPos w) σ' u' m'.val := by
                    rw [show σ' = Fr.R 0 0 * C.σ from hσeq, show u' = Fr.scale * C.u from hueq, hA]
              _ = w.own := hm'_spec.2.symm
              _ = Fr.toLocal (C.S (C.idx i).val) := by simp [w, r0, oview, cur, hi_gt.1]
              _ = stagePt F.card (Fr.toLocal C.A) (Fr.R 0 0 * C.σ) (Fr.scale * C.u) (C.idx i).val :=
                  stagePt_toLocal hax F.card C.A C.σ C.u (C.idx i).val
          exact Fin.ext (stagePt_inj hσl hul h1)
        -- Target k must be in D, impossible since r_k is at q ≠ T_k!
        have hTk_mem : targetPt F (leaderPos w) σ' u' ⟨k, hkn⟩ ∈ colPos w done := by
          apply hc.2.2
          refine Finset.mem_image.mpr ⟨⟨k, hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rw [hm'_eq]; exact hi_lt
        rw [show σ' = Fr.R 0 0 * C.σ from hσeq, show u' = Fr.scale * C.u from hueq, hA, ← targetPt_toLocal hax] at hTk_mem
        rcases (mem_colPos Fr (cur g) i done _).mp hTk_mem with ⟨_, hci⟩ | ⟨j, _, _, heq, hcj⟩
        · simp only [cur, hi_gt.2] at hci; exact absurd hci (by decide)
        · have hpos_eq : C.T ⟨k, hkn⟩ = g.pos j := toLocal_inj Fr heq
          have hja : j ≠ C.a := fun h => by simp only [cur, h, ha.2] at hcj; exact absurd hcj (by decide)
          by_cases hjl : (C.idx j).val < k
          · have := (hS_pos j hja hjl).2; simp only [cur, this] at hcj; exact absurd hcj (by decide)
          · by_cases hje : (C.idx j).val = k
            · have hne := (hM_pos j hje).2.1
              have hfin : C.idx j = ⟨k, hkn⟩ := Fin.ext hje
              rw [hfin] at hne
              exact hne hpos_eq.symm
            · have hjgt : k < (C.idx j).val := by omega
              rw [(hT_pos j hjgt).1] at hpos_eq
              have hidx_eq := targetPt_inj C.hnd C.hσ C.u_pos hpos_eq
              have : k = (C.idx j).val := congrArg Fin.val hidx_eq
              omega
      · exact stay_noop Fr g i
      · exact stay_noop Fr g i
      · exact stay_noop Fr g i

open Classical in
/-- `staging m false`: active robot `r_{m+1}` computes `(terminal, S_{m+1})`. -/
private theorem eval_staging_false_active {F : Multiset P} (C : FormCtx F) (phaseTwo : PatternRule)
    {Fr : Frame} (hax : AxF Fr) {m : ℕ} (hm : m < F.card - 1)
    {g : GS F.card (Fin 6)} (hG : StageGeom C (.staging m hm false) g)
    (i : Fin F.card) (hi_act : (C.idx i).val = m + 1) :
    let out := runRule phaseTwo formRule_Formation F (oview .unlimited (opaqueSight F.card) Fr (cur g) i)
    out.1 = terminal ∧ Fr.toGlobal out.2 = C.S (m + 1) := by
  dsimp only
  have hi_a : i ≠ C.a := fun h => by rw [h, C.hidx_a] at hi_act; omega
  have ha := hG C.a; simp only [↓reduceIte] at ha
  have hother : ∀ j ≠ C.a, g.lt j ≠ leader := fun j hj => by
    have := hG j; simp only [hj, ↓reduceIte] at this
    split_ifs at this <;> (rw [this.2]; decide)
  have hS_pos : ∀ j, j ≠ C.a → (C.idx j).val ≤ m → g.pos j = C.S (C.idx j).val ∧ g.lt j = terminal := by
    intro j hj hle; have := hG j; simp only [hj, hle, ↓reduceIte] at this; exact this
  have hO_pos : ∀ j, m < (C.idx j).val → g.pos j = C.p₀ j ∧ g.lt j = off := by
    intro j hgt
    have hj : j ≠ C.a := fun h => by rw [h, C.hidx_a] at hgt; omega
    have hle : ¬ (C.idx j).val ≤ m := by omega
    have := hG j; simp only [hj, hle, ↓reduceIte] at this; exact this
  have hno_done : ∀ j : Fin F.card, g.lt j ≠ done := fun j => by
    have := hG j; split_ifs at this <;> (rw [this.2]; decide)
  have hσl := axF_mul_sign hax C.hσ
  have hul : 0 < Fr.scale * C.u := mul_pos Fr.scale_pos C.u_pos
  have hi_gt := hO_pos i (by omega)
  have hsee_a : SeesOpaque g.pos i C.a := by
    intro l hli hla hmem
    rw [hi_gt.1, ha.1] at hmem
    obtain ⟨β, hβ0, hβ1, hco⟩ := openSeg_coord hmem
    by_cases hll : (C.idx l).val ≤ m
    · rw [(hS_pos l hla hll).1] at hco
      have h0 := hco 0
      have hx_i := C.ha_x i hi_a
      have hσ2 : C.σ ^ 2 = 1 := by rcases C.hσ with hσ | hσ <;> rw [hσ] <;> norm_num
      have hS0 : C.σ * (C.S (C.idx l).val 0 - C.A 0) = -C.u * ((C.idx l).val : ℝ) := by
        simp only [stagePt, pt2_zero]
        linear_combination -C.u * ((C.idx l).val : ℝ) * hσ2
      have hl_pos : (1 : ℝ) ≤ ((C.idx l).val : ℝ) := by exact_mod_cast C.idx_pos_of_ne_a hla
      have hmul : C.σ * (C.S (C.idx l).val 0 - C.A 0) = (1 - β) * (C.σ * (C.p₀ i 0 - C.A 0)) := by
        linear_combination C.σ * h0
      nlinarith [C.u_pos]
    · rw [(hO_pos l (by omega)).1] at hco
      have hlt_idx : (C.idx i).val < (C.idx l).val := by
        have hne : (C.idx l).val ≠ (C.idx i).val := fun h => hli (C.idx.injective (Fin.ext h))
        omega
      have hlex := (C.hidx_lt i l hi_a hla).mp hlt_idx
      have hle_y : C.p₀ i 1 ≤ C.p₀ l 1 := by rcases hlex with h | ⟨h, -⟩ <;> linarith
      have hA_y := C.ha_y i hi_a
      have hco1 := hco 1
      nlinarith
  have hsee_S : ∀ j, j ≠ C.a → (C.idx j).val ≤ m → SeesOpaque g.pos i j := by
    intro j hja hjl l hli hlj hmem
    rw [hi_gt.1, (hS_pos j hja hjl).1] at hmem
    obtain ⟨β, hβ0, hβ1, hco⟩ := openSeg_coord hmem
    have hj_pos := C.idx_pos_of_ne_a hja
    have hj_y := stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos hj_pos (C.idx j).isLt
    have hi_y := C.p0_y_ge_four_u hi_a
    by_cases hla : l = C.a
    · subst hla; rw [ha.1] at hco
      have hco1 := hco 1; nlinarith [C.u_pos]
    · by_cases hll : (C.idx l).val ≤ m
      · rw [(hS_pos l hla hll).1] at hco
        have hne_idx : (C.idx l).val ≠ (C.idx j).val := fun h => hlj (C.idx.injective (Fin.ext h))
        rcases lt_or_gt_of_ne hne_idx with hlt | hgt
        · have hyl := stagePt_y_strictMono C.hF (A := C.A) (σ := C.σ) C.u_pos hlt
          have hco1 := hco 1; nlinarith [C.u_pos]
        · have hσ2 : C.σ ^ 2 = 1 := by rcases C.hσ with hσ | hσ <;> rw [hσ] <;> norm_num
          have hx_i := C.ha_x i hi_a
          have hS0j : C.σ * (C.S (C.idx j).val 0 - C.A 0) = -C.u * ((C.idx j).val : ℝ) := by
            simp only [stagePt, pt2_zero]; linear_combination -C.u * ((C.idx j).val : ℝ) * hσ2
          have hS0l : C.σ * (C.S (C.idx l).val 0 - C.A 0) = -C.u * ((C.idx l).val : ℝ) := by
            simp only [stagePt, pt2_zero]; linear_combination -C.u * ((C.idx l).val : ℝ) * hσ2
          have hgt_r : ((C.idx j).val : ℝ) < ((C.idx l).val : ℝ) := by exact_mod_cast hgt
          have hmul : C.σ * (C.S (C.idx l).val 0 - C.A 0) =
              (1 - β) * (C.σ * (C.p₀ i 0 - C.A 0)) + β * (C.σ * (C.S (C.idx j).val 0 - C.A 0)) := by
            linear_combination C.σ * (hco 0)
          have hpos1 : 0 < (1 - β) * (C.σ * (C.p₀ i 0 - C.A 0)) := mul_pos (by linarith) hx_i
          have hpos2 : 0 < C.u * (((C.idx l).val : ℝ) - ((C.idx j).val : ℝ)) := mul_pos C.u_pos (by linarith)
          have hpos3 : (0 : ℝ) ≤ (1 - β) * (C.u * ((C.idx j).val : ℝ)) :=
            mul_nonneg (by linarith) (mul_nonneg C.u_pos.le (Nat.cast_nonneg _))
          rw [hS0j, hS0l] at hmul
          linarith
      · rw [(hO_pos l (by omega)).1] at hco
        have hlt_idx : (C.idx i).val < (C.idx l).val := by
          have hne : (C.idx l).val ≠ (C.idx i).val := fun h => hli (C.idx.injective (Fin.ext h))
          omega
        have hlex := (C.hidx_lt i l hi_a hla).mp hlt_idx
        have hle_y : C.p₀ i 1 ≤ C.p₀ l 1 := by rcases hlex with h | ⟨h, -⟩ <;> linarith
        have hco1 := hco 1; nlinarith [C.u_pos]
  have hl := colPos_leader_singleton C Fr g i ha.1 ha.2 hother (Or.inr hsee_a)
  have ⟨hhas, hA⟩ := leaderPos_eq_of_singleton hl
  rw [runRule_hasLeader phaseTwo formRule_Formation F C.hF Fr (cur g) i (by simp [cur, hi_gt.2]; decide) hhas]
  set w := r0 (oview .unlimited (opaqueSight F.card) Fr (cur g) i)
  have hown : w.ownLight = some off := by simp [w, r0, oview, cur, hi_gt.2]
  have hD : colPos w done = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rcases (mem_colPos Fr (cur g) i done p).mp hp with ⟨_, hc⟩ | ⟨j, _, _, _, hc⟩
    · exact hno_done i hc
    · exact hno_done j hc
  have hlex_loc : isLocalLexMin w (leaderPos w) := by
    intro p hp hne
    rw [hA]
    rcases (mem_colPos Fr (cur g) i off p).mp hp with ⟨rfl, _⟩ | ⟨j, hji, _, rfl, hcj⟩
    · exact absurd rfl hne
    · have hja : j ≠ C.a := fun h => by simp only [cur, h, ha.2] at hcj; exact absurd hcj (by decide)
      have hjm : m < (C.idx j).val := by
        by_contra hle; have := (hS_pos j hja (by omega)).2; simp only [cur, this] at hcj; exact absurd hcj (by decide)
      have hlt_idx : (C.idx i).val < (C.idx j).val := by
        have hne_idx : (C.idx j).val ≠ (C.idx i).val := fun h => hji (C.idx.injective (Fin.ext h))
        omega
      have hlex := (C.hidx_lt i j hi_a hja).mp hlt_idx
      have hloc := (local_lexLt_iff hax C.A (C.p₀ i) (C.p₀ j)).mpr hlex
      simpa [w, r0, oview, cur, hi_gt.1, (hO_pos j hjm).1, lexLt] using hloc
  have ⟨h0_ne, hσ_eq⟩ := local_sign_eq hax C.hσ (C.ha_x i hi_a)
  have h1_lt : (Fr.toLocal C.A) 1 < (Fr.toLocal (C.p₀ i)) 1 := by
    rw [loc1 hax, loc1 hax]
    exact mul_lt_mul_of_pos_left (by linarith [C.ha_y i hi_a]) Fr.scale_pos
  have hguard : leaderPos w 1 < w.own 1 ∧ w.own 0 ≠ leaderPos w 0 ∧
      colPos w done = ∅ ∧ isLocalLexMin w (leaderPos w) :=
    ⟨by rw [hA]; simpa [w, r0, oview, cur, hi_gt.1] using h1_lt,
     by rw [hA]; change (Fr.toLocal (g.pos i)) 0 ≠ (Fr.toLocal C.A) 0; rw [hi_gt.1]; exact h0_ne,
     hD, hlex_loc⟩
  have hM : colPos w terminal =
      (Finset.Icc 1 m).image (stagePt F.card (Fr.toLocal C.A) (Fr.R 0 0 * C.σ) (Fr.scale * C.u)) := by
    ext p
    rw [mem_colPos, Finset.mem_image]
    constructor
    · rintro (⟨_, hc⟩ | ⟨j, _, _, rfl, hcj⟩)
      · simp only [cur, hi_gt.2] at hc; exact absurd hc (by decide)
      · have hja : j ≠ C.a := fun h => by simp only [cur, h, ha.2] at hcj; exact absurd hcj (by decide)
        have hjl : (C.idx j).val ≤ m := by
          by_contra hgt; have := (hO_pos j (by omega)).2; simp only [cur, this] at hcj; exact absurd hcj (by decide)
        refine ⟨(C.idx j).val, Finset.mem_Icc.mpr ⟨C.idx_pos_of_ne_a hja, hjl⟩, ?_⟩
        simp only [cur, (hS_pos j hja hjl).1]
        exact (stagePt_toLocal hax F.card C.A C.σ C.u (C.idx j).val).symm
    · rintro ⟨t, ht, rfl⟩
      rw [Finset.mem_Icc] at ht
      let j := C.r t (by omega)
      have hja : j ≠ C.a := C.r_ne_a ht.1 (by omega)
      have hjl : (C.idx j).val ≤ m := by rw [C.idx_r]; exact ht.2
      have hji : j ≠ i := fun h => by rw [h, hi_act] at hjl; omega
      refine Or.inr ⟨j, hji, hsee_S j hja hjl, ?_, (hS_pos j hja hjl).2⟩
      have hidx_j : (C.idx j).val = t := C.idx_r t (by omega)
      simp only [cur, (hS_pos j hja hjl).1, hidx_j]
      exact (stagePt_toLocal hax F.card C.A C.σ C.u t).symm
  have hσ_eq' : (if leaderPos w 0 < w.own 0 then (1 : ℝ) else -1) = Fr.R 0 0 * C.σ := by
    rw [hA]
    have hown_pos : w.own = Fr.toLocal (C.p₀ i) := by change Fr.toLocal (g.pos i) = _; rw [hi_gt.1]
    rw [hown_pos]; exact hσ_eq
  change (formRule_Formation F w).1 = terminal ∧ Fr.toGlobal (formRule_Formation F w).2 = C.S (m + 1)
  rw [formRule_off hown]; unfold formRuleOff; dsimp only
  rw [ite_eq_left_iff.mpr fun hn => absurd hguard hn]
  by_cases hm_emp : colPos w terminal = ∅
  · rw [ite_eq_left_iff.mpr fun hn => absurd hm_emp hn]
    have hm0 : m = 0 := by
      by_contra hne0
      have hmem : stagePt F.card (Fr.toLocal C.A) (Fr.R 0 0 * C.σ) (Fr.scale * C.u) 1 ∈ colPos w terminal := by
        rw [hM]; exact Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
      rw [hm_emp] at hmem; exact Finset.notMem_empty _ hmem
    subst hm0
    have hi_r1 : i = C.r 1 (by have := C.hF; omega) :=
      C.idx.injective (Fin.ext (by rw [hi_act, C.idx_r]))
    have hu_eq : (w.own 1 - leaderPos w 1) / 4 = Fr.scale * C.u := by
      rw [hA]
      have hown_pos : w.own = Fr.toLocal (C.p₀ (C.r 1 (by have := C.hF; omega))) := by
        change Fr.toLocal (g.pos i) = _; rw [hi_gt.1, hi_r1]
      rw [hown_pos, loc1 hax, loc1 hax]
      unfold FormCtx.u; ring
    refine ⟨rfl, ?_⟩
    dsimp only
    rw [hσ_eq', hu_eq, hA]
    exact stagePt_toGlobal hax F.card C.A C.σ C.u 1
  · rw [ite_eq_right_iff.mpr fun hc => absurd hc hm_emp]
    have hm1 : 1 ≤ m := by
      by_contra h0; have : m = 0 := by omega
      subst this; simp at hM; exact hm_emp hM
    have hMcard : (colPos w terminal).card = m := by
      rw [hM, Finset.card_image_of_injective _ (stagePt_inj hσl hul), Nat.card_Icc]; omega
    have h2_ex : ∃ u' : ℝ, 0 < u' ∧ 1 ≤ (colPos w terminal).card ∧
        (colPos w terminal).card < F.card - 1 ∧
        colPos w terminal = (Finset.Icc 1 (colPos w terminal).card).image
          (stagePt F.card (leaderPos w) (if leaderPos w 0 < w.own 0 then 1 else -1) u') :=
      ⟨Fr.scale * C.u, hul, by omega, by omega, by rw [hσ_eq', hA, hMcard]; exact hM⟩
    simp only [h2_ex, ↓reduceDIte]
    set u' := Classical.choose h2_ex
    have hspec := Classical.choose_spec h2_ex
    have hu'_eq : u' = Fr.scale * C.u := by
      have h1mem : stagePt F.card (Fr.toLocal C.A) (Fr.R 0 0 * C.σ) u' 1 ∈ colPos w terminal := by
        have h1' : stagePt F.card (leaderPos w) (if leaderPos w 0 < w.own 0 then 1 else -1) u' 1 ∈ colPos w terminal := by
          rw [hspec.2.2.2]
          exact Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by rw [hMcard]; exact hm1⟩, rfl⟩
        have hpt : stagePt F.card (leaderPos w) (if leaderPos w 0 < w.own 0 then 1 else -1) u' 1 =
            stagePt F.card (Fr.toLocal C.A) (Fr.R 0 0 * C.σ) u' 1 := by
          rw [hσ_eq', hA]
        rwa [← hpt]
      rw [hM] at h1mem
      obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp h1mem
      rw [Finset.mem_Icc] at ht
      exact (stagePt_one_unique C.hF hσl hσl hul hspec.1 ht.1 (by omega) heq.symm).2.2
    refine ⟨trivial, ?_⟩
    change Fr.toGlobal (stagePt F.card (leaderPos w)
      (if leaderPos w 0 < w.own 0 then 1 else -1) u' ((colPos w terminal).card + 1)) = C.S (m + 1)
    rw [show u' = Fr.scale * C.u from hu'_eq, hσ_eq', hA, hMcard]
    exact stagePt_toGlobal hax F.card C.A C.σ C.u (m + 1)

open Classical in
/-- Rule evaluation for `staging m false`. -/
private theorem eval_staging_false {F : Multiset P} (C : FormCtx F) (phaseTwo : PatternRule)
    {Fr : Frame} (hax : AxF Fr) {m : ℕ} (hm : m < F.card - 1)
    {g : GS F.card (Fin 6)} (hG : StageGeom C (.staging m hm false) g) (i : Fin F.card) :
    let out := runRule phaseTwo formRule_Formation F (oview .unlimited (opaqueSight F.card) Fr (cur g) i)
    if (C.idx i).val = m + 1 then out.1 = terminal ∧ Fr.toGlobal out.2 = C.S (m + 1)
    else out.1 = g.lt i ∧ Fr.toGlobal out.2 = g.pos i := by
  dsimp only
  have ha := hG C.a; simp only [↓reduceIte] at ha
  have hother : ∀ j ≠ C.a, g.lt j ≠ leader := fun j hj => by
    have := hG j; simp only [hj, ↓reduceIte] at this
    split_ifs at this <;> (rw [this.2]; decide)
  have hS_pos : ∀ j, j ≠ C.a → (C.idx j).val ≤ m → g.pos j = C.S (C.idx j).val ∧ g.lt j = terminal := by
    intro j hj hle; have := hG j; simp only [hj, hle, ↓reduceIte] at this; exact this
  have hO_pos : ∀ j, m < (C.idx j).val → g.pos j = C.p₀ j ∧ g.lt j = off := by
    intro j hgt
    have hj : j ≠ C.a := fun h => by rw [h, C.hidx_a] at hgt; omega
    have hle : ¬ (C.idx j).val ≤ m := by omega
    have := hG j; simp only [hj, hle, ↓reduceIte] at this; exact this
  have hno_done : ∀ j : Fin F.card, g.lt j ≠ done := fun j => by
    have := hG j; split_ifs at this <;> (rw [this.2]; decide)
  have hσl := axF_mul_sign hax C.hσ
  have hul : 0 < Fr.scale * C.u := mul_pos Fr.scale_pos C.u_pos
  by_cases hi_a : i = C.a
  · subst hi_a
    have hne : (C.idx C.a).val ≠ m + 1 := by rw [C.hidx_a]; omega
    simp only [hne, ↓reduceIte]
    have hl := colPos_leader_singleton C Fr g C.a ha.1 ha.2 hother (Or.inl rfl)
    have ⟨hhas, _⟩ := leaderPos_eq_of_singleton hl
    rw [runRule_hasLeader phaseTwo formRule_Formation F C.hF Fr (cur g) C.a
      (by simp [cur, ha.2]; decide) hhas]
    set w := r0 (oview .unlimited (opaqueSight F.card) Fr (cur g) C.a)
    have hown : w.ownLight = some leader := by simp [w, r0, oview, cur, ha.2]
    change (formRule_Formation F w).1 = g.lt C.a ∧ Fr.toGlobal (formRule_Formation F w).2 = g.pos C.a
    rw [formRule_leader hown]; unfold formRuleLead; dsimp only
    by_cases h4 : colPos w off = ∅ ∧ colPos w terminal = ∅ ∧
        ∃ (σ' u' : ℝ), (σ' = 1 ∨ σ' = -1) ∧ 0 < u' ∧
          colPos w done = (Finset.univ.filter fun j : Fin F.card => 0 < j.val).image
            (targetPt F (leaderPos w) σ' u')
    swap
    · simp only [h4, ↓reduceDIte]; exact stay_noop Fr g C.a
    · exfalso
      -- Nearest robot on (A, g.pos (r 1)] is visible and is either off or terminal
      let r1 := C.r 1 (by have := C.hF; omega)
      have hr1_ne_a : r1 ≠ C.a := C.r_ne_a le_rfl _
      have hr1_y : C.A 1 < g.pos r1 1 := by
        by_cases hm0 : m = 0
        · rw [(hO_pos r1 (by rw [C.idx_r]; omega)).1]; exact C.ha_y r1 hr1_ne_a
        · rw [(hS_pos r1 hr1_ne_a (by rw [C.idx_r]; omega)).1, C.idx_r]
          have := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos (k := 1) le_rfl (by have := C.hF; omega)).1
          linarith [C.u_pos]
      have hne_pos : g.pos r1 ≠ g.pos C.a := fun h => by rw [h, ha.1] at hr1_y; exact lt_irrefl _ hr1_y
      obtain ⟨l, hla, _, hsee, _⟩ := near_visible_ne g.pos C.a r1 hne_pos
      by_cases hll : (C.idx l).val ≤ m
      · have hmem : Fr.toLocal (g.pos l) ∈ colPos w terminal :=
          (mem_colPos Fr (cur g) C.a terminal _).mpr (Or.inr ⟨l, hla, hsee, rfl, (hS_pos l hla hll).2⟩)
        rw [h4.2.1] at hmem; exact Finset.notMem_empty _ hmem
      · have hmem : Fr.toLocal (g.pos l) ∈ colPos w off :=
          (mem_colPos Fr (cur g) C.a off _).mpr (Or.inr ⟨l, hla, hsee, rfl, (hO_pos l (by omega)).2⟩)
        rw [h4.1] at hmem; exact Finset.notMem_empty _ hmem
  · by_cases hi_le : (C.idx i).val ≤ m
    · -- i is at S_{idx i} (terminal); D = ∅ prevents firing since idx i ≤ m < n - 1
      have hne : (C.idx i).val ≠ m + 1 := by omega
      simp only [hne, ↓reduceIte]
      have hi_pos : 1 ≤ (C.idx i).val := C.idx_pos_of_ne_a hi_a
      have hi_gt := hS_pos i hi_a hi_le
      have hsee_a : SeesOpaque g.pos i C.a := by
        intro l hli hla hmem
        rw [hi_gt.1, ha.1] at hmem
        by_cases hll : (C.idx l).val ≤ m
        · rw [(hS_pos l hla hll).1] at hmem
          exact stagePt_not_mem_openSegment_leader C.hF C.hσ C.u_pos (C.idx l).isLt (C.idx i).isLt
            (fun h => hli (C.idx.injective (Fin.ext h))) (by rwa [openSegment_symm])
        · rw [(hO_pos l (by omega)).1] at hmem
          obtain ⟨β, hβ0, hβ1, hco⟩ := openSeg_coord hmem
          have h1 := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos hi_pos (C.idx i).isLt).2
          have h2 := C.p0_y_ge_four_u hla
          have hco1 := hco 1; nlinarith [C.u_pos]
      have hl := colPos_leader_singleton C Fr g i ha.1 ha.2 hother (Or.inr hsee_a)
      have ⟨hhas, hA⟩ := leaderPos_eq_of_singleton hl
      rw [runRule_hasLeader phaseTwo formRule_Formation F C.hF Fr (cur g) i (by simp [cur, hi_gt.2]; decide) hhas]
      set w := r0 (oview .unlimited (opaqueSight F.card) Fr (cur g) i)
      have hown : w.ownLight = some terminal := by simp [w, r0, oview, cur, hi_gt.2]
      have hD : colPos w done = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        rcases (mem_colPos Fr (cur g) i done p).mp hp with ⟨_, hc⟩ | ⟨j, _, _, _, hc⟩
        · exact hno_done i hc
        · exact hno_done j hc
      change (formRule_Formation F w).1 = g.lt i ∧ Fr.toGlobal (formRule_Formation F w).2 = g.pos i
      rw [formRule_terminal hown]; unfold formRuleTerm; dsimp only
      split_ifs with h3' hidx' hc
      · exfalso
        set σ' := Classical.choose h3'
        set u' := Classical.choose (Classical.choose_spec h3')
        have hspec := Classical.choose_spec (Classical.choose_spec h3')
        have hMsub : ∀ p ∈ colPos w terminal, ∃ t ∈ Finset.Icc 1 (F.card - 1),
            p = stagePt F.card (Fr.toLocal C.A) (Fr.R 0 0 * C.σ) (Fr.scale * C.u) t := by
          intro p hp
          rcases (mem_colPos Fr (cur g) i terminal p).mp hp with ⟨rfl, _⟩ | ⟨j, _, _, rfl, hcj⟩
          · refine ⟨(C.idx i).val, Finset.mem_Icc.mpr ⟨hi_pos, by omega⟩, ?_⟩
            simp only [cur, hi_gt.1, FormCtx.S]
            exact stagePt_toLocal hax F.card C.A C.σ C.u (C.idx i).val
          · have hja : j ≠ C.a := fun h => by simp only [cur, h, ha.2] at hcj; exact absurd hcj (by decide)
            have hjl : (C.idx j).val ≤ m := by
              by_contra hgt; have := (hO_pos j (by omega)).2; simp only [cur, this] at hcj; exact absurd hcj (by decide)
            refine ⟨(C.idx j).val, Finset.mem_Icc.mpr ⟨C.idx_pos_of_ne_a hja, by omega⟩, ?_⟩
            simp only [cur, (hS_pos j hja hjl).1, FormCtx.S]
            exact stagePt_toLocal hax F.card C.A C.σ C.u (C.idx j).val
        have ⟨hσeq, hueq⟩ := stage3_param_unique C.hF hσl hspec.1 hul hspec.2.1
          (by rw [← hA]; exact hspec.2.2.1) hMsub
        set m' := Classical.choose hidx'
        have hm'_spec := Classical.choose_spec hidx'
        have hm'_eq : m' = C.idx i := by
          have h1 : stagePt F.card (Fr.toLocal C.A) (Fr.R 0 0 * C.σ) (Fr.scale * C.u) m'.val =
              stagePt F.card (Fr.toLocal C.A) (Fr.R 0 0 * C.σ) (Fr.scale * C.u) (C.idx i).val := by
            calc stagePt F.card (Fr.toLocal C.A) (Fr.R 0 0 * C.σ) (Fr.scale * C.u) m'.val
                = stagePt F.card (leaderPos w) σ' u' m'.val := by
                    rw [show σ' = Fr.R 0 0 * C.σ from hσeq, show u' = Fr.scale * C.u from hueq, hA]
              _ = w.own := hm'_spec.2.symm
              _ = Fr.toLocal (C.S (C.idx i).val) := by simp [w, r0, oview, cur, hi_gt.1]
              _ = stagePt F.card (Fr.toLocal C.A) (Fr.R 0 0 * C.σ) (Fr.scale * C.u) (C.idx i).val :=
                  stagePt_toLocal hax F.card C.A C.σ C.u (C.idx i).val
          exact Fin.ext (stagePt_inj hσl hul h1)
        have hmem_D : targetPt F (leaderPos w) σ' u' ⟨F.card - 1, by have := C.hF; omega⟩ ∈ colPos w done := by
          apply hc.2.2
          refine Finset.mem_image.mpr ⟨⟨F.card - 1, by have := C.hF; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          dsimp only; rw [hm'_eq]; omega
        rw [hD] at hmem_D; exact Finset.notMem_empty _ hmem_D
      · exact stay_noop Fr g i
      · exact stay_noop Fr g i
      · exact stay_noop Fr g i
    · -- i is an off robot (m + 1 ≤ idx i)
      have hi_gt := hO_pos i (by omega)
      by_cases hi_act : (C.idx i).val = m + 1
      · simp only [hi_act, ↓reduceIte]; exact eval_staging_false_active C phaseTwo hax hm hG i hi_act
      · -- Non-minimal off robot (m + 2 ≤ idx i)
        simp only [hi_act, ↓reduceIte]
        by_cases hsee_l : hasColour (r0 (oview .unlimited (opaqueSight F.card) Fr (cur g) i)) leader
        · -- Sees leader: show ¬ isLocalLexMin via near_visible_ne towards r_{m+1}
          have hsee_a : SeesOpaque g.pos i C.a := by
            obtain ⟨q, hq, hqc⟩ := hsee_l
            rcases (mem_othersLights .unlimited (opaqueSight F.card) Fr (cur g) i q).mp hq with rfl | ⟨j, hj, rfl⟩
            · simp only [cur, hi_gt.2] at hqc; exact absurd hqc (by decide)
            · have ⟨_, hsee⟩ := (mem_inSight_unlimited (cur g) i j).mp hj
              have hja : j = C.a := by by_contra h; exact hother j h hqc
              rwa [← hja]
          have hl := colPos_leader_singleton C Fr g i ha.1 ha.2 hother (Or.inr hsee_a)
          have ⟨_, hA⟩ := leaderPos_eq_of_singleton hl
          rw [runRule_hasLeader phaseTwo formRule_Formation F C.hF Fr (cur g) i (by simp [cur, hi_gt.2]; decide) hsee_l]
          set w := r0 (oview .unlimited (opaqueSight F.card) Fr (cur g) i)
          have hown : w.ownLight = some off := by simp [w, r0, oview, cur, hi_gt.2]
          have hnot_lex : ¬ isLocalLexMin w (leaderPos w) := by
            intro hlex_loc
            let rm := C.r (m + 1) (by omega)
            have hrm_ne_a : rm ≠ C.a := C.r_ne_a (by omega) (by omega)
            have hrm_gt := hO_pos rm (by rw [C.idx_r]; omega)
            have hrm_ne_i : rm ≠ i := fun h => by
              have := congrArg (fun x => (C.idx x).val) h
              rw [C.idx_r] at this; exact hi_act this.symm
            have hne_pos : g.pos rm ≠ g.pos i := fun h => by
              rw [hrm_gt.1, hi_gt.1] at h; exact hrm_ne_i (C.hp₀ h)
            obtain ⟨l, hli, hcl_ne, hsee, hseg⟩ := near_visible_ne g.pos i rm hne_pos
            have hlt_rm : (C.idx rm).val < (C.idx i).val := by rw [C.idx_r]; omega
            have hlex_rm : lexLt C.A (C.p₀ rm) (C.p₀ i) := (C.hidx_lt rm i hrm_ne_a hi_a).mp hlt_rm
            have hrm_y_le : C.p₀ rm 1 ≤ C.p₀ i 1 := by rcases hlex_rm with h | ⟨h, -⟩ <;> linarith
            have hl_y_ge : C.A 1 + 4 * C.u ≤ g.pos l 1 := by
              obtain ⟨β, hβ0, hβ1, hco⟩ := seg_coord hseg
              rw [hi_gt.1, hrm_gt.1] at hco
              have h1 := C.p0_y_ge_four_u hi_a
              have h2 := C.p0_y_ge_four_u hrm_ne_a
              have hco1 := hco 1; nlinarith
            have hla : l ≠ C.a := fun h => by rw [h, ha.1] at hl_y_ge; linarith [C.u_pos]
            have hlo : m < (C.idx l).val := by
              by_contra hle
              have h1 := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos (C.idx_pos_of_ne_a hla) (C.idx l).isLt).2
              rw [(hS_pos l hla (by omega)).1] at hl_y_ge
              linarith [C.u_pos]
            have hl_off := hO_pos l hlo
            have hlex_li : lexLt C.A (g.pos l) (C.p₀ i) := by
              apply lexLt_of_seg_ne C.hσ (C.ha_x i hi_a) (by rwa [hi_gt.1, hrm_gt.1] at hseg)
                (by rwa [hi_gt.1] at hcl_ne)
              rcases hlex_rm with h | ⟨he, hx⟩
              · exact Or.inl h
              · exact Or.inr ⟨he, C.ha_x rm hrm_ne_a, hx⟩
            have hmem : Fr.toLocal (g.pos l) ∈ colPos w off :=
              (mem_colPos Fr (cur g) i off _).mpr (Or.inr ⟨l, hli, hsee, rfl, hl_off.2⟩)
            have hne_loc : Fr.toLocal (g.pos l) ≠ w.own := fun h => hcl_ne (toLocal_inj Fr h)
            have hloc_il := hlex_loc _ hmem hne_loc
            rw [hA] at hloc_il
            have hglob_il : lexLt C.A (C.p₀ i) (g.pos l) :=
              (local_lexLt_iff hax C.A (C.p₀ i) (g.pos l)).mp
                (by simpa [w, r0, oview, cur, hi_gt.1, lexLt] using hloc_il)
            exact lexLt_irrefl C.A (C.p₀ i) (lexLt_trans hglob_il hlex_li)
          change (formRule_Formation F w).1 = g.lt i ∧ Fr.toGlobal (formRule_Formation F w).2 = g.pos i
          rw [formRule_off hown]; unfold formRuleOff; dsimp only
          rw [ite_eq_right_iff.mpr fun hg => absurd hg.2.2.2 hnot_lex]
          exact stay_noop Fr g i
        · rw [runRule_off_hidden_stay phaseTwo formRule_Formation F C.hF hax (cur g) i hi_gt.2
            (C.stageGeom_no_cand_sym hG) ⟨C.a, by simp only [cur, ha.1, hi_gt.1]; exact C.ha_y i hi_a⟩ hsee_l]
          exact ⟨hi_gt.2.symm, Fr.toGlobal_toLocal _⟩

open Classical in
/-- Key geometric bounds on the moving robot `r_{m+1}` during `staging m true`. -/
private theorem staging_true_mover_bounds {F : Multiset P} (C : FormCtx F)
    {m : ℕ} (hm : m < F.card - 1) {g : GS F.card (Fin 6)}
    (hG : StageGeom C (.staging m hm true) g) :
    let rm := C.r (m + 1) (by omega)
    C.S (m + 1) 1 < g.pos rm 1 ∧
    -C.u * ((m + 1 : ℕ) : ℝ) < C.σ * (g.pos rm 0 - C.A 0) ∧
    (∀ t, 1 ≤ t → t < F.card → g.pos rm ≠ C.S t) ∧
    (∃ βq : ℝ, 0 ≤ βq ∧ βq < 1 ∧ ∀ d : Fin 2, g.pos rm d = (1 - βq) * C.p₀ rm d + βq * C.S (m + 1) d) := by
  intro rm
  have hrm_ne_a : rm ≠ C.a := C.r_ne_a (by omega) (by omega)
  have hrm_idx : (C.idx rm).val = m + 1 := C.idx_r (m + 1) _
  have hle : ¬ (C.idx rm).val ≤ m := by omega
  have hrm_info := hG rm
  simp only [hrm_ne_a, hle, ↓reduceIte] at hrm_info
  simp only [hrm_idx, ↓reduceIte] at hrm_info
  obtain ⟨βq, hβq0, hβq1, hqco⟩ := seg_coord hrm_info.1
  have hβq_lt1 : βq < 1 := by
    rcases eq_or_lt_of_le hβq1 with rfl | hlt
    · exfalso; apply hrm_info.2.1; ext d; have := hqco d; simp at this; exact this
    · exact hlt
  have hq_y_gt : C.S (m + 1) 1 < g.pos rm 1 := by
    have h1 := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos (k := m + 1) (by omega) (by omega)).2
    have h2 := C.p0_y_ge_four_u hrm_ne_a
    have h3 : C.S (m + 1) 1 < C.p₀ rm 1 := by linarith [C.u_pos]
    have hq1 := hqco 1; nlinarith
  have hq_x_gt : -C.u * ((m + 1 : ℕ) : ℝ) < C.σ * (g.pos rm 0 - C.A 0) := by
    have hσ2 : C.σ ^ 2 = 1 := by rcases C.hσ with hσ | hσ <;> rw [hσ] <;> norm_num
    have hS0 : C.σ * (C.S (m + 1) 0 - C.A 0) = -C.u * ((m + 1 : ℕ) : ℝ) := by
      simp only [stagePt, pt2_zero]
      linear_combination -C.u * ((m + 1 : ℕ) : ℝ) * hσ2
    have hx_rm := C.ha_x rm hrm_ne_a
    have hmul : C.σ * (g.pos rm 0 - C.A 0) =
        (1 - βq) * (C.σ * (C.p₀ rm 0 - C.A 0)) + βq * (C.σ * (C.S (m + 1) 0 - C.A 0)) := by
      linear_combination C.σ * (hqco 0)
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hp1 : 0 < (1 - βq) * (C.σ * (C.p₀ rm 0 - C.A 0)) := mul_pos (by linarith) hx_rm
    have hp2 : 0 < (1 - βq) * (C.u * ((m + 1 : ℕ) : ℝ)) := mul_pos (by linarith) (mul_pos C.u_pos hm_pos)
    rw [hS0] at hmul
    linarith
  have hq_ne_S : ∀ t, 1 ≤ t → t < F.card → g.pos rm ≠ C.S t := by
    intro t ht1 htn heq
    by_cases htm : t ≤ m
    · have hlt := stagePt_y_strictMono C.hF (A := C.A) (σ := C.σ) C.u_pos (i := t) (j := m + 1) (by omega)
      rw [heq] at hq_y_gt; linarith
    · have hσ2 : C.σ ^ 2 = 1 := by rcases C.hσ with hσ | hσ <;> rw [hσ] <;> norm_num
      have hS0t : C.σ * (C.S t 0 - C.A 0) = -C.u * (t : ℝ) := by
        simp only [stagePt, pt2_zero]
        linear_combination -C.u * (t : ℝ) * hσ2
      have hge : ((m + 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show m + 1 ≤ t by omega)
      have hmul_le : C.u * ((m + 1 : ℕ) : ℝ) ≤ C.u * (t : ℝ) := mul_le_mul_of_nonneg_left hge C.u_pos.le
      rw [heq, hS0t] at hq_x_gt
      linarith
  exact ⟨hq_y_gt, hq_x_gt, hq_ne_S, βq, hβq0, hβq_lt1, hqco⟩

open Classical in
/-- `staging m true`: leader `a` stays. -/
private theorem eval_staging_true_leader {F : Multiset P} (C : FormCtx F) (phaseTwo : PatternRule)
    {Fr : Frame} {m : ℕ} (hm : m < F.card - 1)
    {g : GS F.card (Fin 6)} (hG : StageGeom C (.staging m hm true) g) :
    let out := runRule phaseTwo formRule_Formation F (oview .unlimited (opaqueSight F.card) Fr (cur g) C.a)
    out.1 = g.lt C.a ∧ Fr.toGlobal out.2 = g.pos C.a := by
  dsimp only
  have ha := hG C.a; simp only [↓reduceIte] at ha
  have hother : ∀ j ≠ C.a, g.lt j ≠ leader := fun j hj => by
    have := hG j; simp only [hj, ↓reduceIte] at this
    split_ifs at this
    · rw [this.2]; decide
    · rw [this.2.2.1]; decide
    · rw [this.2]; decide
  have hl := colPos_leader_singleton C Fr g C.a ha.1 ha.2 hother (Or.inl rfl)
  have ⟨hhas, _⟩ := leaderPos_eq_of_singleton hl
  rw [runRule_hasLeader phaseTwo formRule_Formation F C.hF Fr (cur g) C.a (by simp [cur, ha.2]; decide) hhas]
  set w := r0 (oview .unlimited (opaqueSight F.card) Fr (cur g) C.a)
  have hown : w.ownLight = some leader := by simp [w, r0, oview, cur, ha.2]
  change (formRule_Formation F w).1 = g.lt C.a ∧ Fr.toGlobal (formRule_Formation F w).2 = g.pos C.a
  rw [formRule_leader hown]; unfold formRuleLead; dsimp only
  by_cases h4 : colPos w off = ∅ ∧ colPos w terminal = ∅ ∧
      ∃ (σ' u' : ℝ), (σ' = 1 ∨ σ' = -1) ∧ 0 < u' ∧
        colPos w done = (Finset.univ.filter fun j : Fin F.card => 0 < j.val).image
          (targetPt F (leaderPos w) σ' u')
  swap
  · simp only [h4, ↓reduceDIte]; exact stay_noop Fr g C.a
  · exfalso
    let rm := C.r (m + 1) (by omega)
    have ⟨hq_y_gt, _, _, _⟩ := staging_true_mover_bounds C hm hG
    have hA_lt_q : C.A 1 < g.pos rm 1 := by
      have := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos (k := m + 1) (by omega) (by omega)).1
      linarith [C.u_pos]
    have hne_pos : g.pos rm ≠ g.pos C.a := fun h => by rw [h, ha.1] at hA_lt_q; exact lt_irrefl _ hA_lt_q
    obtain ⟨l, hla, _, hsee, _⟩ := near_visible_ne g.pos C.a rm hne_pos
    have hl_info := hG l; simp only [hla, ↓reduceIte] at hl_info
    split_ifs at hl_info
    · have hmem : Fr.toLocal (g.pos l) ∈ colPos w terminal :=
        (mem_colPos Fr (cur g) C.a terminal _).mpr (Or.inr ⟨l, hla, hsee, rfl, hl_info.2⟩)
      rw [h4.2.1] at hmem; exact Finset.notMem_empty _ hmem
    · have hmem : Fr.toLocal (g.pos l) ∈ colPos w terminal :=
        (mem_colPos Fr (cur g) C.a terminal _).mpr (Or.inr ⟨l, hla, hsee, rfl, hl_info.2.2.1⟩)
      rw [h4.2.1] at hmem; exact Finset.notMem_empty _ hmem
    · have hmem : Fr.toLocal (g.pos l) ∈ colPos w off :=
        (mem_colPos Fr (cur g) C.a off _).mpr (Or.inr ⟨l, hla, hsee, rfl, hl_info.2⟩)
      rw [h4.1] at hmem; exact Finset.notMem_empty _ hmem

open Classical in
/-- `staging m true`: any staged `terminal` robot `i` (`1 ≤ idx i ≤ m`) stays. -/
private theorem eval_staging_true_term {F : Multiset P} (C : FormCtx F) (phaseTwo : PatternRule)
    {Fr : Frame} (hax : AxF Fr) {m : ℕ} (hm : m < F.card - 1)
    {g : GS F.card (Fin 6)} (hG : StageGeom C (.staging m hm true) g)
    (i : Fin F.card) (hi_a : i ≠ C.a) (hi_le : (C.idx i).val ≤ m) :
    let out := runRule phaseTwo formRule_Formation F (oview .unlimited (opaqueSight F.card) Fr (cur g) i)
    out.1 = g.lt i ∧ Fr.toGlobal out.2 = g.pos i := by
  dsimp only
  have ha := hG C.a; simp only [↓reduceIte] at ha
  have hother : ∀ j ≠ C.a, g.lt j ≠ leader := fun j hj => by
    have := hG j; simp only [hj, ↓reduceIte] at this
    split_ifs at this
    · rw [this.2]; decide
    · rw [this.2.2.1]; decide
    · rw [this.2]; decide
  have hS_pos : ∀ j, j ≠ C.a → (C.idx j).val ≤ m → g.pos j = C.S (C.idx j).val ∧ g.lt j = terminal := by
    intro j hj hle; have := hG j; simp only [hj, hle, ↓reduceIte] at this; exact this
  have hO_pos : ∀ j, m + 1 < (C.idx j).val → g.pos j = C.p₀ j ∧ g.lt j = off := by
    intro j hgt
    have hj : j ≠ C.a := fun h => by rw [h, C.hidx_a] at hgt; omega
    have hle : ¬ (C.idx j).val ≤ m := by omega
    have hne : ¬ (C.idx j).val = m + 1 := by omega
    have := hG j; simp only [hj, hle, ↓reduceIte] at this; simp only [hne, ↓reduceIte] at this; exact this
  have hno_done : ∀ j : Fin F.card, g.lt j ≠ done := fun j => by
    have := hG j; split_ifs at this
    · rw [this.2]; decide
    · rw [this.2]; decide
    · rw [this.2.2.1]; decide
    · rw [this.2]; decide
  let rm := C.r (m + 1) (by omega)
  have hrm_idx : (C.idx rm).val = m + 1 := C.idx_r (m + 1) _
  have ⟨hq_y_gt, _, hq_ne_S, _⟩ := staging_true_mover_bounds C hm hG
  have hi_pos : 1 ≤ (C.idx i).val := C.idx_pos_of_ne_a hi_a
  have hi_gt := hS_pos i hi_a hi_le
  have hsee_a : SeesOpaque g.pos i C.a := by
    intro l hli hla hmem
    rw [hi_gt.1, ha.1] at hmem
    by_cases hll : (C.idx l).val ≤ m
    · rw [(hS_pos l hla hll).1] at hmem
      exact stagePt_not_mem_openSegment_leader C.hF C.hσ C.u_pos (C.idx l).isLt (C.idx i).isLt
        (fun h => hli (C.idx.injective (Fin.ext h))) (by rwa [openSegment_symm])
    · obtain ⟨β, hβ0, hβ1, hco⟩ := openSeg_coord hmem
      have hco1 := hco 1
      have h1 := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos hi_pos (C.idx i).isLt).2
      have hA_lt : C.A 1 < C.S (C.idx i).val 1 := by
        have := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos hi_pos (C.idx i).isLt).1; linarith [C.u_pos]
      by_cases hle : (C.idx l).val = m + 1
      · have hlr : l = rm := C.idx.injective (Fin.ext (hle.trans hrm_idx.symm))
        rw [hlr] at hco1
        have h2 := stagePt_y_strictMono C.hF (A := C.A) (σ := C.σ) C.u_pos (i := (C.idx i).val) (j := m + 1) (by omega)
        nlinarith
      · rw [(hO_pos l (by omega)).1] at hco1
        have h2 := C.p0_y_ge_four_u hla; nlinarith [C.u_pos]
  have hl := colPos_leader_singleton C Fr g i ha.1 ha.2 hother (Or.inr hsee_a)
  have ⟨hhas, hA⟩ := leaderPos_eq_of_singleton hl
  rw [runRule_hasLeader phaseTwo formRule_Formation F C.hF Fr (cur g) i (by simp [cur, hi_gt.2]; decide) hhas]
  set w := r0 (oview .unlimited (opaqueSight F.card) Fr (cur g) i)
  have hown : w.ownLight = some terminal := by simp [w, r0, oview, cur, hi_gt.2]
  have hD : colPos w done = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rcases (mem_colPos Fr (cur g) i done p).mp hp with ⟨_, hc⟩ | ⟨j, _, _, _, hc⟩
    · exact hno_done i hc
    · exact hno_done j hc
  have hσl := axF_mul_sign hax C.hσ
  have hul : 0 < Fr.scale * C.u := mul_pos Fr.scale_pos C.u_pos
  change (formRule_Formation F w).1 = g.lt i ∧ Fr.toGlobal (formRule_Formation F w).2 = g.pos i
  rw [formRule_terminal hown]; unfold formRuleTerm; dsimp only
  split_ifs with h3' hidx' hc
  · exfalso
    set σ' := Classical.choose h3'
    set u' := Classical.choose (Classical.choose_spec h3')
    have hspec := Classical.choose_spec (Classical.choose_spec h3')
    set m' := Classical.choose hidx'
    by_cases hlt_end : m'.val < F.card - 1
    · have hmem_D : targetPt F (leaderPos w) σ' u' ⟨F.card - 1, by have := C.hF; omega⟩ ∈ colPos w done := by
        apply hc.2.2
        exact Finset.mem_image.mpr ⟨⟨F.card - 1, by have := C.hF; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_end⟩, rfl⟩
      rw [hD] at hmem_D; exact Finset.notMem_empty _ hmem_D
    · have hm'_val : m'.val = F.card - 1 := by omega
      have hMcard : (colPos w terminal).card = F.card - 1 := by
        rw [hc.2.1, hm'_val, Finset.card_image_of_injective _ (stagePt_inj hspec.1 hspec.2.1),
          Nat.card_Icc]
        have := C.hF; omega
      have hMsub_idx : colPos w terminal ⊆
          (Finset.univ.filter fun j : Fin F.card => 1 ≤ (C.idx j).val ∧ (C.idx j).val ≤ m + 1).image
            (fun j => Fr.toLocal (g.pos j)) := by
        intro p hp
        rcases (mem_colPos Fr (cur g) i terminal p).mp hp with ⟨rfl, _⟩ | ⟨j, _, _, rfl, hcj⟩
        · exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_pos, by omega⟩, rfl⟩
        · have hja : j ≠ C.a := fun h => by simp only [cur, h, ha.2] at hcj; exact absurd hcj (by decide)
          have hjl : (C.idx j).val ≤ m + 1 := by
            by_contra hgt; have := (hO_pos j (by omega)).2; simp only [cur, this] at hcj; exact absurd hcj (by decide)
          exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.idx_pos_of_ne_a hja, hjl⟩, rfl⟩
      have hfilt_card : (Finset.univ.filter fun j : Fin F.card =>
          1 ≤ (C.idx j).val ∧ (C.idx j).val ≤ m + 1).card = m + 1 := by
        have heq : (Finset.univ.filter fun j : Fin F.card =>
            1 ≤ (C.idx j).val ∧ (C.idx j).val ≤ m + 1) =
          (Finset.Icc 1 (m + 1)).attach.image (fun t => C.r t.val (by
            have := (Finset.mem_Icc.mp t.property).2; omega)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨⟨(C.idx j).val, Finset.mem_Icc.mpr ⟨h1, h2⟩⟩, ?_⟩
            apply C.idx.injective; apply Fin.ext; exact C.idx_r _ _
          · rintro ⟨⟨t, ht⟩, rfl⟩
            rw [C.idx_r]; exact Finset.mem_Icc.mp ht
        rw [heq, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Nat.card_Icc]; omega
        · intro ⟨t1, h1⟩ ⟨t2, h2⟩ heq'
          have := congrArg (fun x => (C.idx x).val) heq'
          simp only [C.idx_r] at this
          exact Subtype.ext this
      have hcard_le : (colPos w terminal).card ≤ m + 1 :=
        (Finset.card_le_card hMsub_idx).trans (Finset.card_image_le.trans (le_of_eq hfilt_card))
      have hM_eq_all : colPos w terminal =
          (Finset.univ.filter fun j : Fin F.card => 1 ≤ (C.idx j).val ∧ (C.idx j).val ≤ m + 1).image
            (fun j => Fr.toLocal (g.pos j)) := by
        apply Finset.eq_of_subset_of_card_le hMsub_idx
        have hle' : ((Finset.univ.filter fun j : Fin F.card =>
            1 ≤ (C.idx j).val ∧ (C.idx j).val ≤ m + 1).image (fun j => Fr.toLocal (g.pos j))).card ≤ m + 1 :=
          Finset.card_image_le.trans (le_of_eq hfilt_card)
        omega
      have hm1 : 1 ≤ m := by omega
      have hS1_mem : Fr.toLocal (C.S 1) ∈ colPos w terminal := by
        rw [hM_eq_all]
        let r1 := C.r 1 (by have := C.hF; omega)
        have hr1_pos := (hS_pos r1 (C.r_ne_a le_rfl _) (by rw [C.idx_r]; exact hm1)).1
        refine Finset.mem_image.mpr ⟨r1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [C.idx_r]; omega⟩, ?_⟩
        rw [hr1_pos, C.idx_r]
      have hq_mem : Fr.toLocal (g.pos rm) ∈ colPos w terminal := by
        rw [hM_eq_all]
        exact Finset.mem_image.mpr ⟨rm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hrm_idx]; omega⟩, rfl⟩
      have h1mem : stagePt F.card (leaderPos w) σ' u' 1 ∈
          (Finset.univ.filter fun j : Fin F.card => 1 ≤ (C.idx j).val ∧ (C.idx j).val ≤ m + 1).image
            (fun j => Fr.toLocal (g.pos j)) := hM_eq_all ▸ hspec.2.2.1
      obtain ⟨j0, hj0, hj0_eq⟩ := Finset.mem_image.mp h1mem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj0
      by_cases hj0_le : (C.idx j0).val ≤ m
      · have hj0_a : j0 ≠ C.a := fun h => by rw [h, C.hidx_a] at hj0; omega
        rw [(hS_pos j0 hj0_a hj0_le).1, stagePt_toLocal hax, hA] at hj0_eq
        have ⟨_, hσe, hue⟩ := stagePt_one_unique C.hF hσl hspec.1 hul hspec.2.1
          hj0.1 (C.idx j0).isLt hj0_eq.symm
        obtain ⟨tq, htq, hq_eq⟩ := hspec.2.2.2 _ hq_mem
        rw [Finset.mem_Icc] at htq
        have hq_eq' : Fr.toLocal (g.pos rm) = stagePt F.card (leaderPos w) σ' u' tq := hq_eq
        rw [show σ' = Fr.R 0 0 * C.σ from hσe, show u' = Fr.scale * C.u from hue, hA, ← stagePt_toLocal hax] at hq_eq'
        exact hq_ne_S tq htq.1 (by omega) (toLocal_inj Fr hq_eq')
      · have hj0_r : j0 = rm := C.idx.injective (Fin.ext (by rw [hrm_idx]; omega))
        rw [hj0_r] at hj0_eq
        have hu'_gt : Fr.scale * C.u < u' := by
          have h1 := congrArg (fun z : P => z 1) hj0_eq
          rw [hA] at h1
          simp only [stagePt, pt2_one, Nat.cast_one, loc1 hax] at h1
          have hS1_lt_q : C.S 1 1 < g.pos rm 1 := by
            have h1' : C.S 1 1 ≤ C.S (m + 1) 1 := by
              rcases eq_or_lt_of_le (show 1 ≤ m + 1 by omega) with h | h
              · rw [← h]
              · exact (stagePt_y_strictMono C.hF (A := C.A) (σ := C.σ) C.u_pos h).le
            linarith
          have hS1_val : C.S 1 1 = C.A 1 + C.u := by
            simp only [stagePt, pt2_one, Nat.cast_one]; ring
          have hu'_val : u' = Fr.scale * (g.pos rm 1 - C.A 1) := by
            have h1' : (1 : ℝ) + ((1 : ℝ) ^ 2 - 1) / (F.card : ℝ) ^ 2 = 1 := by ring
            rw [h1', mul_one] at h1
            linarith
          nlinarith [Fr.scale_pos]
        obtain ⟨t1, ht1, hS1_eq⟩ := hspec.2.2.2 _ hS1_mem
        rw [Finset.mem_Icc] at ht1
        have h1 := congrArg (fun z : P => z 1) hS1_eq
        have hA1 : (leaderPos w) 1 = (Fr.toLocal C.A) 1 := congrArg (fun z : P => z 1) hA
        have hlo := (stagePt_y_bounds C.hF (A := leaderPos w) (σ := σ') hspec.2.1 ht1.1 (by omega : t1 < F.card)).1
        have hS1_val : (Fr.toLocal (C.S 1)) 1 = (Fr.toLocal C.A) 1 + Fr.scale * C.u := by
          rw [loc1 hax, loc1 hax]; simp only [stagePt, pt2_one, Nat.cast_one]; ring
        linarith
  · exact stay_noop Fr g i
  · exact stay_noop Fr g i
  · exact stay_noop Fr g i

open Classical in
/-- `staging m true`: if an `off` robot `i` (`m + 2 ≤ idx i`) sees the leader and satisfies
`isLocalLexMin`, then it sees the moving robot `r_{m+1}` in `colPos w terminal`. -/
private theorem staging_true_off_sees_mover {F : Multiset P} (C : FormCtx F)
    {Fr : Frame} (hax : AxF Fr) {m : ℕ} (hm : m < F.card - 1)
    {g : GS F.card (Fin 6)} (hG : StageGeom C (.staging m hm true) g)
    (i : Fin F.card) (hi_gt_m : m + 1 < (C.idx i).val)
    (hA : leaderPos (r0 (oview .unlimited (opaqueSight F.card) Fr (cur g) i)) = Fr.toLocal C.A)
    (hlex_loc : isLocalLexMin (r0 (oview .unlimited (opaqueSight F.card) Fr (cur g) i))
      (leaderPos (r0 (oview .unlimited (opaqueSight F.card) Fr (cur g) i)))) :
    Fr.toLocal (g.pos (C.r (m + 1) (by omega))) ∈
      colPos (r0 (oview .unlimited (opaqueSight F.card) Fr (cur g) i)) terminal := by
  set w := r0 (oview .unlimited (opaqueSight F.card) Fr (cur g) i)
  have ha := hG C.a; simp only [↓reduceIte] at ha
  have hi_a : i ≠ C.a := fun h => by rw [h, C.hidx_a] at hi_gt_m; omega
  have hS_pos : ∀ j, j ≠ C.a → (C.idx j).val ≤ m → g.pos j = C.S (C.idx j).val ∧ g.lt j = terminal := by
    intro j hj hle; have := hG j; simp only [hj, hle, ↓reduceIte] at this; exact this
  have hO_pos : ∀ j, m + 1 < (C.idx j).val → g.pos j = C.p₀ j ∧ g.lt j = off := by
    intro j hgt
    have hj : j ≠ C.a := fun h => by rw [h, C.hidx_a] at hgt; omega
    have hle : ¬ (C.idx j).val ≤ m := by omega
    have hne : ¬ (C.idx j).val = m + 1 := by omega
    have := hG j; simp only [hj, hle, ↓reduceIte] at this; simp only [hne, ↓reduceIte] at this; exact this
  have hi_gt := hO_pos i hi_gt_m
  let rm := C.r (m + 1) (by omega)
  have hrm_ne_a : rm ≠ C.a := C.r_ne_a (by omega) (by omega)
  have hrm_idx : (C.idx rm).val = m + 1 := C.idx_r (m + 1) _
  have hrm_lt : g.lt rm = terminal := by
    have := hG rm
    have hle : ¬ (C.idx rm).val ≤ m := by omega
    simp only [hrm_ne_a, hle, ↓reduceIte] at this; simp only [hrm_idx, ↓reduceIte] at this
    exact this.2.2.1
  have ⟨hq_y_gt, _, _, βq, hβq0, _, hqco⟩ := staging_true_mover_bounds C hm hG
  have hlt_rm : (C.idx rm).val < (C.idx i).val := by rw [hrm_idx]; omega
  have hlex_rm : lexLt C.A (C.p₀ rm) (C.p₀ i) := (C.hidx_lt rm i hrm_ne_a hi_a).mp hlt_rm
  have hne_qi : g.pos rm ≠ g.pos i := by
    intro heq
    rw [hi_gt.1] at heq
    rcases eq_or_lt_of_le hβq0 with h0 | hpos
    · have hq0 : g.pos rm = C.p₀ rm := by ext d; have := hqco d; rw [← h0] at this; simpa using this
      rw [hq0] at heq; exact (by omega : (C.idx rm).val ≠ (C.idx i).val) (congrArg (fun x => (C.idx x).val) (C.hp₀ heq))
    · have h1 := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos (k := m + 1) (by omega) (by omega)).2
      have h2 := C.p0_y_ge_four_u hrm_ne_a
      have hle_y : C.p₀ rm 1 ≤ C.p₀ i 1 := by rcases hlex_rm with h | ⟨h, -⟩ <;> linarith
      have hq1 := hqco 1; rw [heq] at hq1; nlinarith [C.u_pos]
  obtain ⟨l, hli, hcl_ne, hsee, hseg⟩ := near_visible_ne g.pos i rm hne_qi
  have hl_y_gt : C.S (m + 1) 1 < g.pos l 1 := by
    obtain ⟨β, hβ0, hβ1, hco⟩ := seg_coord hseg
    rw [hi_gt.1] at hco
    have h1 := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos (k := m + 1) (by omega) (by omega)).2
    have h2 := C.p0_y_ge_four_u hi_a
    have h3 : C.S (m + 1) 1 < C.p₀ i 1 := by linarith [C.u_pos]
    have hq_y' : C.S (m + 1) 1 < g.pos rm 1 := hq_y_gt
    have hco1 := hco 1
    rcases eq_or_lt_of_le hβ0 with rfl | hpos <;> nlinarith
  have hla : l ≠ C.a := fun h => by
    rw [h, ha.1] at hl_y_gt
    have := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos (k := m + 1) (by omega) (by omega)).1
    linarith [C.u_pos]
  have hl_ge : m + 1 ≤ (C.idx l).val := by
    by_contra hlt
    rw [(hS_pos l hla (by omega)).1] at hl_y_gt
    have := stagePt_y_strictMono C.hF (A := C.A) (σ := C.σ) C.u_pos (i := (C.idx l).val) (j := m + 1) (by omega)
    linarith
  by_cases hlr : (C.idx l).val = m + 1
  · have hl_eq : l = rm := C.idx.injective (Fin.ext (hlr.trans hrm_idx.symm))
    exact (mem_colPos Fr (cur g) i terminal _).mpr
      (Or.inr ⟨l, hli, hsee, by simp only [cur]; rw [hl_eq], by rw [hl_eq]; exact hrm_lt⟩)
  · exfalso
    have hl_off := hO_pos l (by omega)
    have hqp : g.pos rm 1 < C.p₀ i 1 ∨
        (g.pos rm 1 = C.p₀ i 1 ∧ 0 < C.σ * (g.pos rm 0 - C.A 0) ∧ |g.pos rm 0 - C.A 0| < |C.p₀ i 0 - C.A 0|) := by
      rcases eq_or_lt_of_le hβq0 with h0 | hpos
      · have hq0 : g.pos rm = C.p₀ rm := by ext d; have := hqco d; rw [← h0] at this; simpa using this
        rw [hq0]
        rcases hlex_rm with h | ⟨he, hx⟩
        · exact Or.inl h
        · exact Or.inr ⟨he, C.ha_x rm hrm_ne_a, hx⟩
      · left
        have h1 := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos (k := m + 1) (by omega) (by omega)).2
        have h2 := C.p0_y_ge_four_u hrm_ne_a
        have hle_y : C.p₀ rm 1 ≤ C.p₀ i 1 := by rcases hlex_rm with h | ⟨h, -⟩ <;> linarith
        have hq1 := hqco 1; nlinarith [C.u_pos]
    have hlex_li := lexLt_of_seg_ne C.hσ (C.ha_x i hi_a)
      (by rwa [hi_gt.1] at hseg) (by rwa [hi_gt.1] at hcl_ne) hqp
    have hmem : Fr.toLocal (g.pos l) ∈ colPos w off :=
      (mem_colPos Fr (cur g) i off _).mpr (Or.inr ⟨l, hli, hsee, rfl, hl_off.2⟩)
    have hloc_il := hlex_loc _ hmem (fun h => hcl_ne (toLocal_inj Fr h))
    rw [hA] at hloc_il
    have hglob_il := (local_lexLt_iff hax C.A (C.p₀ i) (g.pos l)).mp
      (by simpa [w, r0, oview, cur, hi_gt.1, lexLt] using hloc_il)
    exact lexLt_irrefl C.A (C.p₀ i) (lexLt_trans hglob_il hlex_li)

open Classical in
/-- `staging m true`: any remaining `off` robot `i` (`m + 2 ≤ idx i`) stays. -/
private theorem eval_staging_true_off {F : Multiset P} (C : FormCtx F) (phaseTwo : PatternRule)
    {Fr : Frame} (hax : AxF Fr) {m : ℕ} (hm : m < F.card - 1)
    {g : GS F.card (Fin 6)} (hG : StageGeom C (.staging m hm true) g)
    (i : Fin F.card) (hi_gt_m : m + 1 < (C.idx i).val) :
    let out := runRule phaseTwo formRule_Formation F (oview .unlimited (opaqueSight F.card) Fr (cur g) i)
    out.1 = g.lt i ∧ Fr.toGlobal out.2 = g.pos i := by
  dsimp only
  have ha := hG C.a; simp only [↓reduceIte] at ha
  have hi_a : i ≠ C.a := fun h => by rw [h, C.hidx_a] at hi_gt_m; omega
  have hother : ∀ j ≠ C.a, g.lt j ≠ leader := fun j hj => by
    have := hG j; simp only [hj, ↓reduceIte] at this
    split_ifs at this
    · rw [this.2]; decide
    · rw [this.2.2.1]; decide
    · rw [this.2]; decide
  have hS_pos : ∀ j, j ≠ C.a → (C.idx j).val ≤ m → g.pos j = C.S (C.idx j).val ∧ g.lt j = terminal := by
    intro j hj hle; have := hG j; simp only [hj, hle, ↓reduceIte] at this; exact this
  have hO_pos : ∀ j, m + 1 < (C.idx j).val → g.pos j = C.p₀ j ∧ g.lt j = off := by
    intro j hgt
    have hj : j ≠ C.a := fun h => by rw [h, C.hidx_a] at hgt; omega
    have hle : ¬ (C.idx j).val ≤ m := by omega
    have hne : ¬ (C.idx j).val = m + 1 := by omega
    have := hG j; simp only [hj, hle, ↓reduceIte] at this; simp only [hne, ↓reduceIte] at this; exact this
  have hi_gt := hO_pos i hi_gt_m
  let rm := C.r (m + 1) (by omega)
  have hrm_ne_a : rm ≠ C.a := C.r_ne_a (by omega) (by omega)
  have hrm_idx : (C.idx rm).val = m + 1 := C.idx_r (m + 1) _
  have ⟨_, _, hq_ne_S, βq, _, hβq_lt1, hqco⟩ := staging_true_mover_bounds C hm hG
  have hσl := axF_mul_sign hax C.hσ
  have hul : 0 < Fr.scale * C.u := mul_pos Fr.scale_pos C.u_pos
  by_cases hsee_l : hasColour (r0 (oview .unlimited (opaqueSight F.card) Fr (cur g) i)) leader
  · have hsee_a : SeesOpaque g.pos i C.a := by
      obtain ⟨q, hq, hqc⟩ := hsee_l
      rcases (mem_othersLights .unlimited (opaqueSight F.card) Fr (cur g) i q).mp hq with rfl | ⟨j, hj, rfl⟩
      · simp only [cur, hi_gt.2] at hqc; exact absurd hqc (by decide)
      · have ⟨_, hsee⟩ := (mem_inSight_unlimited (cur g) i j).mp hj
        have hja : j = C.a := by by_contra h; exact hother j h hqc
        rwa [← hja]
    have hl := colPos_leader_singleton C Fr g i ha.1 ha.2 hother (Or.inr hsee_a)
    have ⟨_, hA⟩ := leaderPos_eq_of_singleton hl
    rw [runRule_hasLeader phaseTwo formRule_Formation F C.hF Fr (cur g) i (by simp [cur, hi_gt.2]; decide) hsee_l]
    set w := r0 (oview .unlimited (opaqueSight F.card) Fr (cur g) i)
    have hown : w.ownLight = some off := by simp [w, r0, oview, cur, hi_gt.2]
    change (formRule_Formation F w).1 = g.lt i ∧ Fr.toGlobal (formRule_Formation F w).2 = g.pos i
    rw [formRule_off hown]; unfold formRuleOff; dsimp only
    by_cases hg : leaderPos w 1 < w.own 1 ∧ w.own 0 ≠ leaderPos w 0 ∧
        colPos w done = ∅ ∧ isLocalLexMin w (leaderPos w)
    swap
    · rw [ite_eq_right_iff.mpr fun h => absurd h hg]; exact stay_noop Fr g i
    rw [ite_eq_left_iff.mpr fun hn => absurd hg hn]
    have hq_mem_M : Fr.toLocal (g.pos rm) ∈ colPos w terminal :=
      staging_true_off_sees_mover C hax hm hG i hi_gt_m hA hg.2.2.2
    have hm_ne : colPos w terminal ≠ ∅ := fun hemp => by rw [hemp] at hq_mem_M; exact Finset.notMem_empty _ hq_mem_M
    rw [ite_eq_right_iff.mpr fun h => absurd h hm_ne]
    have hσ_eq' : (if leaderPos w 0 < w.own 0 then (1 : ℝ) else -1) = Fr.R 0 0 * C.σ := by
      rw [hA]
      have hown_pos : w.own = Fr.toLocal (C.p₀ i) := by change Fr.toLocal (g.pos i) = _; rw [hi_gt.1]
      rw [hown_pos]; exact (local_sign_eq hax C.hσ (C.ha_x i hi_a)).2
    by_cases h2' : ∃ u' : ℝ, 0 < u' ∧ 1 ≤ (colPos w terminal).card ∧
        (colPos w terminal).card < F.card - 1 ∧
        colPos w terminal = (Finset.Icc 1 (colPos w terminal).card).image
          (stagePt F.card (leaderPos w) (if leaderPos w 0 < w.own 0 then 1 else -1) u')
    swap
    · rw [dite_eq_right_iff.mpr fun h => absurd h h2']
      exact stay_noop Fr g i
    · exfalso
      obtain ⟨u', hu', _, hMlt, hMeq⟩ := h2'
      rw [hσ_eq', hA] at hMeq
      have hq_func_le : stageFunc C.A C.σ (g.pos rm) ≤ 0 := by
        have hqm := hq_mem_M
        rw [hMeq] at hqm
        obtain ⟨tq, htq, hq_eq⟩ := Finset.mem_image.mp hqm
        rw [Finset.mem_Icc] at htq
        have hle_loc := stageFunc_stagePt_le_zero C.hF (A := Fr.toLocal C.A) hσl hu' htq.1 (by omega : tq < F.card)
        rw [hq_eq, stageFunc_toLocal hax] at hle_loc
        nlinarith [Fr.scale_pos]
      by_cases hm0 : m = 0
      · subst hm0
        have hsf_p0 : 0 < stageFunc C.A C.σ (C.p₀ rm) := by
          unfold stageFunc; linarith [C.ha_y rm hrm_ne_a, C.ha_x rm hrm_ne_a]
        have hsf_S1 : stageFunc C.A C.σ (C.S 1) = 0 := stageFunc_stagePt_one C.hσ
        have hsf_q : stageFunc C.A C.σ (g.pos rm) =
            (1 - βq) * stageFunc C.A C.σ (C.p₀ rm) + βq * stageFunc C.A C.σ (C.S 1) := by
          unfold stageFunc; linear_combination (hqco 1) + C.σ * (hqco 0)
        nlinarith
      · let r1 := C.r 1 (by have := C.hF; omega)
        have hr1_ne_a : r1 ≠ C.a := C.r_ne_a le_rfl _
        have hr1_pos := hS_pos r1 hr1_ne_a (by rw [C.idx_r]; omega)
        have hr1_S1 : g.pos r1 = C.S 1 := by rw [hr1_pos.1, C.idx_r]
        have hne_1i : g.pos r1 ≠ g.pos i := by
          rw [hr1_S1, hi_gt.1]
          intro h
          have h1 := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos (k := 1) le_rfl (by have := C.hF; omega)).2
          have h2 := C.p0_y_ge_four_u hi_a
          have := congrArg (fun z : P => z 1) h; linarith [C.u_pos]
        obtain ⟨l', hl'i, hcl'_ne, hsee', hseg'⟩ := near_visible_ne g.pos i r1 hne_1i
        obtain ⟨β', hβ'0, hβ'1, hco'⟩ := seg_coord hseg'
        have hβ'pos : 0 < β' := by
          rcases eq_or_lt_of_le hβ'0 with rfl | hpos
          · exfalso; apply hcl'_ne; ext d; have := hco' d; simp at this; exact this
          · exact hpos
        rw [hi_gt.1, hr1_S1] at hco'
        have hS1_lt_i : C.S 1 1 < C.p₀ i 1 := by
          have h1 := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos (k := 1) le_rfl (by have := C.hF; omega)).2
          have h2 := C.p0_y_ge_four_u hi_a; linarith [C.u_pos]
        have hl'_a : l' ≠ C.a := fun h => by
          rw [h, ha.1] at hco'
          have h1 := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos (k := 1) le_rfl (by have := C.hF; omega)).1
          have hco1 := hco' 1; nlinarith [C.u_pos]
        by_cases hl'_r1 : l' = r1
        · have hS1_mem_M : Fr.toLocal (C.S 1) ∈ colPos w terminal := by
            rw [mem_colPos]
            exact Or.inr ⟨l', hl'i, hsee', by simp [cur, hl'_r1, hr1_S1], by rw [hl'_r1]; exact hr1_pos.2⟩
          rw [hMeq] at hS1_mem_M
          obtain ⟨t1, ht1, heq1⟩ := Finset.mem_image.mp hS1_mem_M
          rw [Finset.mem_Icc] at ht1
          rw [stagePt_toLocal hax] at heq1
          have hu'_eq := (stagePt_one_unique C.hF hσl hσl hu' hul ht1.1 (by omega : t1 < F.card) heq1.symm).2.2
          have hqm := hq_mem_M
          rw [hMeq, ← hu'_eq] at hqm
          obtain ⟨tq, htq, hq_eq⟩ := Finset.mem_image.mp hqm
          rw [Finset.mem_Icc] at htq
          rw [← stagePt_toLocal hax] at hq_eq
          exact hq_ne_S tq htq.1 (by omega) (toLocal_inj Fr hq_eq.symm)
        · by_cases hl'_rm : (C.idx l').val = m + 1
          · have hl'_eq : l' = rm := C.idx.injective (Fin.ext (hl'_rm.trans hrm_idx.symm))
            have hβ'_lt1 : β' < 1 := by
              rcases eq_or_lt_of_le hβ'1 with rfl | hlt
              · exfalso; apply hq_ne_S 1 le_rfl (by have := C.hF; omega)
                ext d; have := hco' d; rw [hl'_eq] at this; simpa using this
              · exact hlt
            have hsf_i : 0 < stageFunc C.A C.σ (C.p₀ i) := by
              unfold stageFunc; linarith [C.ha_y i hi_a, C.ha_x i hi_a]
            have hsf_S1 : stageFunc C.A C.σ (C.S 1) = 0 := stageFunc_stagePt_one C.hσ
            have hsf_q : stageFunc C.A C.σ (g.pos rm) =
                (1 - β') * stageFunc C.A C.σ (C.p₀ i) + β' * stageFunc C.A C.σ (C.S 1) := by
              unfold stageFunc; have h0' := hco' 0; have h1' := hco' 1; rw [hl'_eq] at h0' h1'
              linear_combination h1' + C.σ * h0'
            nlinarith
          · by_cases hl'_le : (C.idx l').val ≤ m
            · have hl'_2 : 2 ≤ (C.idx l').val := by
                have h1 := C.idx_pos_of_ne_a hl'_a
                have hne1 : (C.idx l').val ≠ 1 := fun h => hl'_r1 (C.idx.injective (Fin.ext (by rw [C.idx_r]; exact h)))
                omega
              have hσ2 : C.σ ^ 2 = 1 := by rcases C.hσ with hσ | hσ <;> rw [hσ] <;> norm_num
              have hS01 : C.σ * (C.S 1 0 - C.A 0) = -C.u := by
                simp only [stagePt, pt2_zero, Nat.cast_one]; linear_combination -C.u * hσ2
              have hS0l : C.σ * (C.S (C.idx l').val 0 - C.A 0) = -C.u * ((C.idx l').val : ℝ) := by
                simp only [stagePt, pt2_zero]; linear_combination -C.u * ((C.idx l').val : ℝ) * hσ2
              rw [(hS_pos l' hl'_a hl'_le).1] at hco'
              have hmul : C.σ * (C.S (C.idx l').val 0 - C.A 0) =
                  (1 - β') * (C.σ * (C.p₀ i 0 - C.A 0)) + β' * (C.σ * (C.S 1 0 - C.A 0)) := by
                linear_combination C.σ * (hco' 0)
              have h2r : (2 : ℝ) ≤ ((C.idx l').val : ℝ) := by exact_mod_cast hl'_2
              have hx_i := C.ha_x i hi_a
              have hp1 : 0 ≤ (1 - β') * (C.σ * (C.p₀ i 0 - C.A 0)) := mul_nonneg (by linarith) hx_i.le
              have hp2 : 0 ≤ (1 - β') * C.u := mul_nonneg (by linarith) C.u_pos.le
              have h2u : 2 * C.u ≤ C.u * ((C.idx l').val : ℝ) := by
                have := mul_le_mul_of_nonneg_left h2r C.u_pos.le; linarith
              rw [hS01, hS0l] at hmul
              linarith [C.u_pos]
            · have hl'_off := hO_pos l' (by omega)
              have hlt_y : g.pos l' 1 < C.p₀ i 1 := by have := hco' 1; nlinarith
              have hmem : Fr.toLocal (g.pos l') ∈ colPos w off :=
                (mem_colPos Fr (cur g) i off _).mpr (Or.inr ⟨l', hl'i, hsee', rfl, hl'_off.2⟩)
              have hloc_il := hg.2.2.2 _ hmem (fun h => hcl'_ne (toLocal_inj Fr h))
              rw [hA] at hloc_il
              have hglob_il := (local_lexLt_iff hax C.A (C.p₀ i) (g.pos l')).mp
                (by simpa [w, r0, oview, cur, hi_gt.1, lexLt] using hloc_il)
              rcases hglob_il with h | ⟨h, -⟩ <;> linarith
  · rw [runRule_off_hidden_stay phaseTwo formRule_Formation F C.hF hax (cur g) i hi_gt.2
      (C.stageGeom_no_cand_sym hG) ⟨C.a, by simp only [cur, ha.1, hi_gt.1]; exact C.ha_y i hi_a⟩ hsee_l]
    exact ⟨hi_gt.2.symm, Fr.toGlobal_toLocal _⟩

open Classical in
/-- Rule evaluation for `staging m true` on any robot `i` other than the moving robot `r_{m+1}`. -/
private theorem eval_staging_true {F : Multiset P} (C : FormCtx F) (phaseTwo : PatternRule)
    {Fr : Frame} (hax : AxF Fr) {m : ℕ} (hm : m < F.card - 1)
    {g : GS F.card (Fin 6)} (hG : StageGeom C (.staging m hm true) g)
    (i : Fin F.card) (hnm : ¬ isMovingRobot C (.staging m hm true) i) :
    let out := runRule phaseTwo formRule_Formation F (oview .unlimited (opaqueSight F.card) Fr (cur g) i)
    out.1 = g.lt i ∧ Fr.toGlobal out.2 = g.pos i := by
  simp only [isMovingRobot] at hnm
  by_cases hi_a : i = C.a
  · subst hi_a; exact eval_staging_true_leader C phaseTwo hm hG
  · by_cases hi_le : (C.idx i).val ≤ m
    · exact eval_staging_true_term C phaseTwo hax hm hG i hi_a hi_le
    · exact eval_staging_true_off C phaseTwo hax hm hG i (by omega)

open Classical in
/-- Unified single-snapshot rule evaluation for EVERY stage `st`. -/
private theorem rule_eval_of_stageInv {F : Multiset P} (C : FormCtx F) (phaseTwo : PatternRule)
    {Fr : Frame} (hax : AxF Fr) {st : Stage F.card} {g : GS F.card (Fin 6)}
    (hG : StageGeom C st g) (i : Fin F.card) (hnm : ¬ isMovingRobot C st i) :
    let out := runRule phaseTwo formRule_Formation F (oview .unlimited (opaqueSight F.card) Fr (cur g) i)
    match authMove C st i with
    | some (newLt, dest) => out.1 = newLt ∧ Fr.toGlobal out.2 = dest
    | none => out.1 = g.lt i ∧ Fr.toGlobal out.2 = g.pos i := by
  cases st with
  | staging m hm mv =>
    cases mv with
    | false =>
      have h := eval_staging_false C phaseTwo hax hm hG i
      dsimp only [authMove]
      split_ifs at h ⊢ <;> exact h
    | true =>
      exact eval_staging_true C phaseTwo hax hm hG i hnm
  | placing k hk1 hkn mv =>
    cases mv with
    | false =>
      have h := eval_placing_false C phaseTwo hax hk1 hkn hG i
      dsimp only [authMove]
      split_ifs at h ⊢ <;> exact h
    | true =>
      exact eval_placing_true C phaseTwo hax hk1 hkn hG i hnm
  | leaderMove mv =>
    cases mv with
    | false =>
      have h := eval_leaderMove_false C phaseTwo hax hG i
      dsimp only [authMove]
      split_ifs at h ⊢ <;> exact h
    | true =>
      have hd : g.lt i = done := by
        have := hG i; split_ifs at this
        · exact this.2.2.1
        · exact this.2
      dsimp only [authMove]
      rw [runRule_done phaseTwo formRule_Formation F Fr (cur g) i hd]
      exact ⟨hd.symm, Fr.toGlobal_toLocal _⟩
  | finished =>
    have hd : g.lt i = done := (hG i).2
    dsimp only [authMove]
    rw [runRule_done phaseTwo formRule_Formation F Fr (cur g) i hd]
    exact ⟨hd.symm, Fr.toGlobal_toLocal _⟩

open Classical in
/-- Helper: start and destination are always distinct for every authorized move. -/
private theorem FormCtx.start_ne_dest {F : Multiset P} (C : FormCtx F) :
    (∀ m (_hm : m < F.card - 1) i, (C.idx i).val = m + 1 → C.p₀ i ≠ C.S (m + 1)) ∧
    (∀ k (_hk1 : 1 ≤ k) (_hkn : k < F.card) i, (C.idx i).val = k → C.S k ≠ C.T (C.idx i)) ∧
    (C.A ≠ C.T ⟨0, by have := C.hF; omega⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m hm i hi heq
    have hia : i ≠ C.a := fun h => by rw [h, C.hidx_a] at hi; omega
    have h1 := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos (k := m + 1) (by omega) (by omega)).2
    have h2 := C.p0_y_ge_four_u hia
    have := congrArg (fun z : P => z 1) heq; linarith [C.u_pos]
  · intro k hk1 hkn i hi heq
    have h1 := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos hk1 hkn).2
    have h2 := targetPt_y_gt_six C.hnd (A := C.A) (σ := C.σ) C.u_pos (C.idx i)
    have := congrArg (fun z : P => z 1) heq; linarith [C.u_pos]
  · intro heq
    have h2 := targetPt_y_gt_six C.hnd (A := C.A) (σ := C.σ) C.u_pos ⟨0, by have := C.hF; omega⟩
    have := congrArg (fun z : P => z 1) heq; linarith [C.u_pos]

open Classical in
/-- **Master preservation theorem**: every `gstep` preserves `StageInv`, keeping `st` unchanged or
advancing it to `toMoving st` or `nextStage C.hF st`. -/
private theorem stageInv_step {F : Multiset P} (C : FormCtx F) (phaseTwo : PatternRule)
    {st : Stage F.card} {g : GS F.card (Fin 6)}
    {fr : Fin F.card → Frame} {tr : Fin F.card → ℝ} {e : Ev F.card P}
    (hax : ∀ i, AxF (fr i))
    (hI : StageInv C (runRule phaseTwo formRule_Formation F) st g) :
    ∃ st' : Stage F.card,
      (st' = st ∨ (stageRank st < stageRank st')) ∧
      StageInv C (runRule phaseTwo formRule_Formation F) st'
        (gstep .unlimited (opaqueSight F.card) .rigid (runRule phaseTwo formRule_Formation F) g fr tr e) := by
  rcases hI with ⟨hG, hPh⟩
  rcases e with _ | j | j | ⟨j, q⟩ | j
  · -- .idle
    exact ⟨st, Or.inl rfl, hG, hPh⟩
  · -- .look j
    cases hphj : g.ph j with
    | looked _ _ _ => exact ⟨st, Or.inl rfl, by simpa [gstep, hphj] using hG, by simpa [gstep, hphj] using hPh⟩
    | moving _ => exact ⟨st, Or.inl rfl, by simpa [gstep, hphj] using hG, by simpa [gstep, hphj] using hPh⟩
    | idle =>
      have hj_nm : ¬ isMovingRobot C st j := by
        intro hm
        cases st with
        | staging m hm' mv =>
          cases mv with
          | false => exact hm
          | true =>
            simp only [isMovingRobot] at hm
            have hja : j ≠ C.a := fun h => by rw [h, C.hidx_a] at hm; omega
            have hle : ¬ (C.idx j).val ≤ m := by omega
            have := hG j; simp only [hja, hle, ↓reduceIte] at this; simp only [hm, ↓reduceIte] at this
            rw [this.2.2.2] at hphj; cases hphj
        | placing k hk1 hkn mv =>
          cases mv with
          | false => exact hm
          | true =>
            simp only [isMovingRobot] at hm
            have hja : j ≠ C.a := fun h => by rw [h, C.hidx_a] at hm; omega
            have hlt : ¬ (C.idx j).val < k := by omega
            have := hG j; simp only [hja, hlt, ↓reduceIte] at this; simp only [hm, ↓reduceIte] at this
            rw [this.2.2.2] at hphj; cases hphj
        | leaderMove mv =>
          cases mv with
          | false => exact hm
          | true =>
            simp only [isMovingRobot] at hm
            subst hm
            have := hG C.a; simp only [↓reduceIte] at this
            rw [this.2.2.2] at hphj; cases hphj
        | finished => exact hm
      refine ⟨st, Or.inl rfl, ?_, ?_⟩
      · -- StageGeom preserved (only non-moving j changes ph)
        have hpos_eq : (gstep .unlimited (opaqueSight F.card) .rigid (runRule phaseTwo formRule_Formation F) g fr tr (.look j)).pos = g.pos := by
          simp [gstep, hphj]
        have hlt_eq : (gstep .unlimited (opaqueSight F.card) .rigid (runRule phaseTwo formRule_Formation F) g fr tr (.look j)).lt = g.lt := by
          simp [gstep, hphj]
        cases st with
        | staging m hm' mv =>
          cases mv with
          | false => simpa [StageGeom, hpos_eq, hlt_eq] using hG
          | true =>
            intro i; have hi := hG i
            simp only [hpos_eq, hlt_eq]
            split_ifs with h1 h2 h3
            · simpa [h1] using hi
            · simpa [h1, h2] using hi
            · have hij : i ≠ j := fun h => by subst h; exact hj_nm h3
              simpa [h1, h2, h3, gstep, hphj, Function.update_of_ne hij] using hi
            · simpa [h1, h2, h3] using hi
        | placing k hk1 hkn mv =>
          cases mv with
          | false => simpa [StageGeom, hpos_eq, hlt_eq] using hG
          | true =>
            intro i; have hi := hG i
            simp only [hpos_eq, hlt_eq]
            split_ifs with h1 h2 h3
            · simpa [h1] using hi
            · simpa [h1, h2] using hi
            · have hij : i ≠ j := fun h => by subst h; exact hj_nm h3
              simpa [h1, h2, h3, gstep, hphj, Function.update_of_ne hij] using hi
            · simpa [h1, h2, h3] using hi
        | leaderMove mv =>
          cases mv with
          | false => simpa [StageGeom, hpos_eq, hlt_eq] using hG
          | true =>
            intro i; have hi := hG i
            simp only [hpos_eq, hlt_eq]
            split_ifs with h1
            · subst h1
              have hij : C.a ≠ j := fun h => by subst h; exact hj_nm rfl
              simp only [↓reduceIte] at hi
              simpa [gstep, hphj, Function.update_of_ne hij] using hi
            · simp only [h1, ↓reduceIte] at hi; exact hi
        | finished => simpa [StageGeom, hpos_eq, hlt_eq] using hG
      · -- Phase invariant preserved
        intro i hi_nm
        by_cases hij : i = j
        · subst hij
          simp only [gstep, hphj, Function.update_self]
          have hev := rule_eval_of_stageInv C phaseTwo (hax i) hG i hj_nm
          cases hauth : authMove C st i with
          | none =>
            rw [hauth] at hev; exact Or.inl hev
          | some p =>
            rw [hauth] at hev
            refine Or.inr ?_
            congr 1; exact Prod.ext hev.1.symm hev.2.symm
        · have hi := hPh i hi_nm
          simpa [gstep, hphj, Function.update_of_ne hij] using hi
  · -- .compute j
    cases hphj : g.ph j with
    | idle => exact ⟨st, Or.inl rfl, by simpa [gstep, hphj] using hG, by simpa [gstep, hphj] using hPh⟩
    | moving _ => exact ⟨st, Or.inl rfl, by simpa [gstep, hphj] using hG, by simpa [gstep, hphj] using hPh⟩
    | looked Fr τ cf =>
      have hj_nm : ¬ isMovingRobot C st j := by
        intro hm
        cases st with
        | staging m hm' mv =>
          cases mv with
          | false => exact hm
          | true =>
            simp only [isMovingRobot] at hm
            have hja : j ≠ C.a := fun h => by rw [h, C.hidx_a] at hm; omega
            have hle : ¬ (C.idx j).val ≤ m := by omega
            have := hG j; simp only [hja, hle, ↓reduceIte] at this; simp only [hm, ↓reduceIte] at this
            rw [this.2.2.2] at hphj; cases hphj
        | placing k hk1 hkn mv =>
          cases mv with
          | false => exact hm
          | true =>
            simp only [isMovingRobot] at hm
            have hja : j ≠ C.a := fun h => by rw [h, C.hidx_a] at hm; omega
            have hlt : ¬ (C.idx j).val < k := by omega
            have := hG j; simp only [hja, hlt, ↓reduceIte] at this; simp only [hm, ↓reduceIte] at this
            rw [this.2.2.2] at hphj; cases hphj
        | leaderMove mv =>
          cases mv with
          | false => exact hm
          | true =>
            simp only [isMovingRobot] at hm
            subst hm
            have := hG C.a; simp only [↓reduceIte] at this
            rw [this.2.2.2] at hphj; cases hphj
        | finished => exact hm
      have hj_ph := hPh j hj_nm
      rw [hphj] at hj_ph
      set out := runRule phaseTwo formRule_Formation F (oview .unlimited (opaqueSight F.card) Fr cf j)
      rcases hj_ph with ⟨hlt_eq, hpos_eq⟩ | hauth
      · -- Noop compute! State stays st
        have hlt_upd : Function.update g.lt j (runRule phaseTwo formRule_Formation F (oview .unlimited (opaqueSight F.card) Fr cf j)).1 = g.lt := by
          funext i; by_cases hij : i = j
          · rw [hij, Function.update_self]; exact hlt_eq
          · simp [Function.update_of_ne hij]
        refine ⟨st, Or.inl rfl, ?_, ?_⟩
        · cases st with
          | staging m hm' mv =>
            cases mv with
            | false => simpa [StageGeom, gstep, hphj, hlt_upd] using hG
            | true =>
              intro i; have hi := hG i
              simp only [gstep, hphj, hlt_upd]
              split_ifs with h1 h2 h3
              · simpa [h1] using hi
              · simpa [h1, h2] using hi
              · have hij : i ≠ j := fun h => by subst h; exact hj_nm h3
                simpa [h1, h2, h3, Function.update_of_ne hij] using hi
              · simpa [h1, h2, h3] using hi
          | placing k hk1 hkn mv =>
            cases mv with
            | false => simpa [StageGeom, gstep, hphj, hlt_upd] using hG
            | true =>
              intro i; have hi := hG i
              simp only [gstep, hphj, hlt_upd]
              split_ifs with h1 h2 h3
              · simpa [h1] using hi
              · simpa [h1, h2] using hi
              · have hij : i ≠ j := fun h => by subst h; exact hj_nm h3
                simpa [h1, h2, h3, Function.update_of_ne hij] using hi
              · simpa [h1, h2, h3] using hi
          | leaderMove mv =>
            cases mv with
            | false => simpa [StageGeom, gstep, hphj, hlt_upd] using hG
            | true =>
              intro i; have hi := hG i
              simp only [gstep, hphj, hlt_upd]
              split_ifs with h1
              · subst h1
                have hij : C.a ≠ j := fun h => by subst h; exact hj_nm rfl
                simp only [↓reduceIte] at hi
                simpa [Function.update_of_ne hij] using hi
              · simp only [h1, ↓reduceIte] at hi; exact hi
          | finished => simpa [StageGeom, gstep, hphj, hlt_upd] using hG
        · intro i hi_nm
          by_cases hij : i = j
          · subst hij
            simp only [gstep, hphj, Function.update_self, moveTo]
            exact hpos_eq
          · have hi := hPh i hi_nm
            simpa [gstep, hphj, hlt_upd, Function.update_of_ne hij] using hi
      · -- Authorized activation! Transition st -> toMoving st
        cases st with
        | staging m hm' mv =>
          cases mv with
          | true => simp [authMove] at hauth
          | false =>
            simp only [authMove] at hauth
            by_cases hj_eq : (C.idx j).val = m + 1
            swap; · simp only [hj_eq, ↓reduceIte] at hauth; cases hauth
            simp only [hj_eq, ↓reduceIte] at hauth
            · have hpair := Option.some.inj hauth
              have hlt1 : (runRule phaseTwo formRule_Formation F (oview .unlimited (opaqueSight F.card) Fr cf j)).1 = terminal :=
                (congrArg Prod.fst hpair).symm
              have hdest : Fr.toGlobal (runRule phaseTwo formRule_Formation F (oview .unlimited (opaqueSight F.card) Fr cf j)).2 = C.S (m + 1) :=
                (congrArg Prod.snd hpair).symm
              refine ⟨.staging m hm' true, Or.inr (stageRank_toMoving_gt.1 m hm' rfl), ?_, ?_⟩
              · intro i
                have hi := hG i
                by_cases hij : i = j
                · subst hij
                  have hia : i ≠ C.a := fun h => by rw [h, C.hidx_a] at hj_eq; omega
                  have hle : ¬ (C.idx i).val ≤ m := by omega
                  simp only [hia, hle, ↓reduceIte] at hi
                  simp only [hia, hle, ↓reduceIte]
                  simp only [hj_eq, ↓reduceIte, gstep, hphj, Function.update_self, moveTo, hlt1, hdest]
                  exact ⟨by rw [hi.1]; exact left_mem_segment _ _ _,
                    by rw [hi.1]; exact C.start_ne_dest.1 m hm' i hj_eq, trivial, trivial⟩
                · have hne_m : (C.idx i).val ≠ m + 1 := fun h =>
                    hij (C.idx.injective (Fin.ext (h.trans hj_eq.symm)))
                  simp only [gstep, hphj, Function.update_of_ne hij]
                  by_cases h1 : i = C.a
                  · simp only [h1, ↓reduceIte] at hi ⊢; exact hi
                  · by_cases h2 : (C.idx i).val ≤ m
                    · simp only [h1, h2, ↓reduceIte] at hi ⊢; exact hi
                    · simp only [h1, h2, hne_m, ↓reduceIte] at hi ⊢; exact hi
              · intro i hi_nm
                simp only [isMovingRobot] at hi_nm
                have hij : i ≠ j := fun h => by subst h; exact hi_nm hj_eq
                have hi := hPh i (by simp [isMovingRobot])
                simp only [gstep, hphj, Function.update_of_ne hij]
                cases hphi : g.ph i with
                | idle => trivial
                | moving y => rw [hphi] at hi; exact hi
                | looked Fr' τ' cf' =>
                  rw [hphi] at hi
                  rcases hi with hnoop | ha'
                  · exact Or.inl hnoop
                  · simp only [authMove, hi_nm, ↓reduceIte] at ha'; cases ha'
        | placing k hk1 hkn mv =>
          cases mv with
          | true => simp [authMove] at hauth
          | false =>
            simp only [authMove] at hauth
            by_cases hj_eq : (C.idx j).val = k
            swap; · simp only [hj_eq, ↓reduceIte] at hauth; cases hauth
            simp only [hj_eq, ↓reduceIte] at hauth
            · have hpair := Option.some.inj hauth
              have hlt1 : (runRule phaseTwo formRule_Formation F (oview .unlimited (opaqueSight F.card) Fr cf j)).1 = done :=
                (congrArg Prod.fst hpair).symm
              have hdest : Fr.toGlobal (runRule phaseTwo formRule_Formation F (oview .unlimited (opaqueSight F.card) Fr cf j)).2 = C.T (C.idx j) :=
                (congrArg Prod.snd hpair).symm
              refine ⟨.placing k hk1 hkn true, Or.inr (stageRank_toMoving_gt.2.1 k hk1 hkn rfl), ?_, ?_⟩
              · intro i
                have hi := hG i
                by_cases hij : i = j
                · subst hij
                  have hia : i ≠ C.a := fun h => by rw [h, C.hidx_a] at hj_eq; omega
                  have hle : (C.idx i).val ≤ k := by omega
                  have hlt : ¬ (C.idx i).val < k := by omega
                  simp only [hia, hle, ↓reduceIte] at hi
                  simp only [hia, hlt, ↓reduceIte]
                  simp only [hj_eq, ↓reduceIte, gstep, hphj, Function.update_self, moveTo, hlt1, hdest]
                  exact ⟨by rw [hi.1, hj_eq]; exact left_mem_segment _ _ _,
                    by rw [hi.1, hj_eq]; exact C.start_ne_dest.2.1 k hk1 hkn i hj_eq, trivial, trivial⟩
                · have hne_k : (C.idx i).val ≠ k := fun h =>
                    hij (C.idx.injective (Fin.ext (h.trans hj_eq.symm)))
                  simp only [gstep, hphj, Function.update_of_ne hij]
                  by_cases h1 : i = C.a
                  · simp only [h1, ↓reduceIte] at hi ⊢; exact hi
                  · by_cases h2 : (C.idx i).val < k
                    · have hle : (C.idx i).val ≤ k := by omega
                      simp only [h1, h2, hle, ↓reduceIte] at hi ⊢; exact hi
                    · have hle : ¬ (C.idx i).val ≤ k := by omega
                      simp only [h1, h2, hle, hne_k, ↓reduceIte] at hi ⊢; exact hi
              · intro i hi_nm
                simp only [isMovingRobot] at hi_nm
                have hij : i ≠ j := fun h => by subst h; exact hi_nm hj_eq
                have hi := hPh i (by simp [isMovingRobot])
                simp only [gstep, hphj, Function.update_of_ne hij]
                cases hphi : g.ph i with
                | idle => trivial
                | moving y => rw [hphi] at hi; exact hi
                | looked Fr' τ' cf' =>
                  rw [hphi] at hi
                  rcases hi with hnoop | ha'
                  · exact Or.inl hnoop
                  · simp only [authMove, hi_nm, ↓reduceIte] at ha'; cases ha'
        | leaderMove mv =>
          cases mv with
          | true => simp [authMove] at hauth
          | false =>
            simp only [authMove] at hauth
            by_cases hj_eq : j = C.a
            swap; · simp only [hj_eq, ↓reduceIte] at hauth; cases hauth
            simp only [hj_eq, ↓reduceIte] at hauth
            · subst hj_eq
              have hpair := Option.some.inj hauth
              have hlt1 : (runRule phaseTwo formRule_Formation F (oview .unlimited (opaqueSight F.card) Fr cf C.a)).1 = done :=
                (congrArg Prod.fst hpair).symm
              have hdest : Fr.toGlobal (runRule phaseTwo formRule_Formation F (oview .unlimited (opaqueSight F.card) Fr cf C.a)).2 =
                  C.T ⟨0, by have := C.hF; omega⟩ :=
                (congrArg Prod.snd hpair).symm
              refine ⟨.leaderMove true, Or.inr (stageRank_toMoving_gt.2.2 rfl), ?_, ?_⟩
              · intro i
                have hi := hG i
                by_cases hia : i = C.a
                · subst hia
                  simp only [↓reduceIte] at hi ⊢
                  simp only [gstep, hphj, Function.update_self, moveTo, hlt1, hdest]
                  exact ⟨by rw [hi.1]; exact left_mem_segment _ _ _,
                    by rw [hi.1]; exact C.start_ne_dest.2.2, trivial, trivial⟩
                · simp only [hia, ↓reduceIte, gstep, hphj, Function.update_of_ne hia] at hi ⊢
                  exact hi
              · intro i hi_nm
                simp only [isMovingRobot] at hi_nm
                have hi := hPh i (by simp [isMovingRobot])
                simp only [gstep, hphj, Function.update_of_ne hi_nm]
                cases hphi : g.ph i with
                | idle => trivial
                | moving y => rw [hphi] at hi; exact hi
                | looked Fr' τ' cf' =>
                  rw [hphi] at hi
                  rcases hi with hnoop | ha'
                  · exact Or.inl hnoop
                  · simp only [authMove, hi_nm, ↓reduceIte] at ha'; cases ha'
        | finished => simp [authMove] at hauth
  · -- .progress j q
    cases hphj : g.ph j with
    | idle => exact ⟨st, Or.inl rfl, by simpa [gstep, hphj] using hG, by simpa [gstep, hphj] using hPh⟩
    | looked _ _ _ => exact ⟨st, Or.inl rfl, by simpa [gstep, hphj] using hG, by simpa [gstep, hphj] using hPh⟩
    | moving y =>
      by_cases hseg : q ∈ segment ℝ (g.pos j) y
      · by_cases hjm : isMovingRobot C st j
        · -- Active moving robot progresses along segment!
          cases st with
          | staging m hm' mv =>
            cases mv with
            | false => exact absurd hjm id
            | true =>
              simp only [isMovingRobot] at hjm
              have hja : j ≠ C.a := fun h => by rw [h, C.hidx_a] at hjm; omega
              have hle : ¬ (C.idx j).val ≤ m := by omega
              have hj := hG j; simp only [hja, hle, ↓reduceIte] at hj; simp only [hjm, ↓reduceIte] at hj
              rw [hj.2.2.2] at hphj; cases hphj
              have hq_seg : q ∈ segment ℝ (C.p₀ j) (C.S (m + 1)) :=
                (convex_segment _ _).segment_subset hj.1 (right_mem_segment _ _ _) hseg
              by_cases hq_end : q = C.S (m + 1)
              · -- Reached destination! Advance to nextStage!
                refine ⟨nextStage C.hF (.staging m hm' true),
                  Or.inr (stageRank_nextStage_gt C.hF |>.1 m hm' rfl), ?_, ?_⟩
                · by_cases hnext : m + 1 < F.card - 1
                  · simp only [nextStage, hnext, ↓reduceDIte]
                    intro i
                    have hi := hG i
                    by_cases hij : i = j
                    · subst hij
                      simp only [hja, hjm, le_rfl, ↓reduceIte, gstep, hj.2.2.2, hseg, Function.update_self]
                      exact ⟨hq_end, hj.2.2.1⟩
                    · have hne_m : (C.idx i).val ≠ m + 1 := fun h =>
                        hij (C.idx.injective (Fin.ext (h.trans hjm.symm)))
                      simp only [gstep, hj.2.2.2, hseg, ↓reduceIte, Function.update_of_ne hij]
                      split_ifs with h1 h2
                      · simpa [h1] using hi
                      · have h2' : (C.idx i).val ≤ m := by omega
                        simpa [h1, h2'] using hi
                      · have h2' : ¬ (C.idx i).val ≤ m := by omega
                        simpa [h1, h2', hne_m] using hi
                  · simp only [nextStage, hnext, ↓reduceDIte]
                    intro i
                    have hi := hG i
                    by_cases hij : i = j
                    · subst hij
                      have hle' : (C.idx i).val ≤ F.card - 1 := by omega
                      simp only [hja, hle', ↓reduceIte, gstep, hj.2.2.2, hseg, Function.update_self]
                      rw [hjm]; exact ⟨hq_end, hj.2.2.1⟩
                    · have hne_m : (C.idx i).val ≠ m + 1 := fun h =>
                        hij (C.idx.injective (Fin.ext (h.trans hjm.symm)))
                      simp only [gstep, hj.2.2.2, hseg, ↓reduceIte, Function.update_of_ne hij]
                      by_cases h1 : i = C.a
                      · simp only [h1, ↓reduceIte] at hi ⊢; exact hi
                      · have h2 : (C.idx i).val ≤ F.card - 1 := by have := (C.idx i).isLt; omega
                        have h2' : (C.idx i).val ≤ m := by omega
                        simp only [h1, h2, h2', ↓reduceIte] at hi ⊢; exact hi
                · intro i _
                  by_cases hij : i = j
                  · subst hij
                    simp only [gstep, hj.2.2.2, hseg, ↓reduceIte, Function.update_self]
                    exact hq_end.symm
                  · have hi := hPh i (fun h => hij (C.idx.injective (Fin.ext (h.trans hjm.symm))))
                    simp only [gstep, hj.2.2.2, hseg, ↓reduceIte, Function.update_of_ne hij]
                    cases hphi : g.ph i with
                    | idle => trivial
                    | moving y' => rw [hphi] at hi; exact hi
                    | looked Fr' τ' cf' =>
                      rw [hphi] at hi
                      rcases hi with hnoop | ha'
                      · exact Or.inl hnoop
                      · simp [authMove] at ha'
              · -- Still strictly mid-flight: stay in staging m true
                refine ⟨.staging m hm' true, Or.inl rfl, ?_, ?_⟩
                · intro i
                  by_cases hij : i = j
                  · subst hij
                    simp only [hja, hle, ↓reduceIte]
                    simp only [hjm, ↓reduceIte, gstep, hj.2.2.2, hseg, Function.update_self]
                    exact ⟨hq_seg, hq_end, hj.2.2.1, trivial⟩
                  · have hi := hG i
                    simp only [gstep, hj.2.2.2, hseg, ↓reduceIte, Function.update_of_ne hij]
                    exact hi
                · intro i hi_nm
                  have hij : i ≠ j := fun h => by subst h; exact hi_nm hjm
                  have hi := hPh i hi_nm
                  simpa [gstep, hj.2.2.2, hseg, Function.update_of_ne hij] using hi
          | placing k hk1 hkn mv =>
            cases mv with
            | false => exact absurd hjm id
            | true =>
              simp only [isMovingRobot] at hjm
              have hja : j ≠ C.a := fun h => by rw [h, C.hidx_a] at hjm; omega
              have hlt : ¬ (C.idx j).val < k := by omega
              have hj := hG j; simp only [hja, hlt, ↓reduceIte] at hj; simp only [hjm, ↓reduceIte] at hj
              rw [hj.2.2.2] at hphj; cases hphj
              have hq_seg : q ∈ segment ℝ (C.S k) (C.T (C.idx j)) :=
                (convex_segment _ _).segment_subset hj.1 (right_mem_segment _ _ _) hseg
              by_cases hq_end : q = C.T (C.idx j)
              · refine ⟨nextStage C.hF (.placing k hk1 hkn true),
                  Or.inr (stageRank_nextStage_gt C.hF |>.2.1 k hk1 hkn rfl), ?_, ?_⟩
                · by_cases hnext : 1 < k
                  · simp only [nextStage, hnext, ↓reduceDIte]
                    intro i
                    have hi := hG i
                    by_cases hij : i = j
                    · subst hij
                      have hle' : ¬ (C.idx i).val ≤ k - 1 := by omega
                      simp only [hja, hle', ↓reduceIte, gstep, hj.2.2.2, hseg, Function.update_self]
                      exact ⟨hq_end, hj.2.2.1⟩
                    · have hne_k : (C.idx i).val ≠ k := fun h =>
                        hij (C.idx.injective (Fin.ext (h.trans hjm.symm)))
                      simp only [gstep, hj.2.2.2, hseg, ↓reduceIte, Function.update_of_ne hij]
                      split_ifs with h1 h2
                      · simpa [h1] using hi
                      · have h2' : (C.idx i).val < k := by omega
                        simpa [h1, h2'] using hi
                      · have h2' : ¬ (C.idx i).val < k := by omega
                        simpa [h1, h2', hne_k] using hi
                  · simp only [nextStage, hnext, ↓reduceDIte]
                    intro i
                    have hi := hG i
                    by_cases hij : i = j
                    · subst hij
                      simp only [hja, ↓reduceIte, gstep, hj.2.2.2, hseg, Function.update_self]
                      exact ⟨hq_end, hj.2.2.1⟩
                    · have hne_k : (C.idx i).val ≠ k := fun h =>
                        hij (C.idx.injective (Fin.ext (h.trans hjm.symm)))
                      simp only [gstep, hj.2.2.2, hseg, ↓reduceIte, Function.update_of_ne hij]
                      split_ifs with h1
                      · simpa [h1] using hi
                      · have hlt' : ¬ (C.idx i).val < k := by have := C.idx_pos_of_ne_a h1; omega
                        simpa [h1, hlt', hne_k] using hi
                · intro i _
                  by_cases hij : i = j
                  · subst hij
                    simp only [gstep, hj.2.2.2, hseg, ↓reduceIte, Function.update_self]
                    exact hq_end.symm
                  · have hi := hPh i (fun h => hij (C.idx.injective (Fin.ext (h.trans hjm.symm))))
                    simp only [gstep, hj.2.2.2, hseg, ↓reduceIte, Function.update_of_ne hij]
                    cases hphi : g.ph i with
                    | idle => trivial
                    | moving y' => rw [hphi] at hi; exact hi
                    | looked Fr' τ' cf' =>
                      rw [hphi] at hi
                      rcases hi with hnoop | ha'
                      · exact Or.inl hnoop
                      · simp [authMove] at ha'
              · refine ⟨.placing k hk1 hkn true, Or.inl rfl, ?_, ?_⟩
                · intro i
                  by_cases hij : i = j
                  · subst hij
                    simp only [hja, hlt, ↓reduceIte]
                    simp only [hjm, ↓reduceIte, gstep, hj.2.2.2, hseg, Function.update_self]
                    exact ⟨hq_seg, hq_end, hj.2.2.1, trivial⟩
                  · have hi := hG i
                    simp only [gstep, hj.2.2.2, hseg, ↓reduceIte, Function.update_of_ne hij]
                    exact hi
                · intro i hi_nm
                  have hij : i ≠ j := fun h => by subst h; exact hi_nm hjm
                  have hi := hPh i hi_nm
                  simpa [gstep, hj.2.2.2, hseg, Function.update_of_ne hij] using hi
          | leaderMove mv =>
            cases mv with
            | false => exact absurd hjm id
            | true =>
              simp only [isMovingRobot] at hjm
              subst hjm
              have hj := hG C.a; simp only [↓reduceIte] at hj
              rw [hj.2.2.2] at hphj; cases hphj
              have hq_seg : q ∈ segment ℝ C.A (C.T ⟨0, by have := C.hF; omega⟩) :=
                (convex_segment _ _).segment_subset hj.1 (right_mem_segment _ _ _) hseg
              by_cases hq_end : q = C.T ⟨0, by have := C.hF; omega⟩
              · refine ⟨.finished, Or.inr (stageRank_nextStage_gt C.hF |>.2.2 rfl), ?_, ?_⟩
                · intro i
                  by_cases hia : i = C.a
                  · subst hia
                    have h0 : C.idx C.a = ⟨0, by have := C.hF; omega⟩ := Fin.ext C.hidx_a
                    simp only [gstep, hj.2.2.2, hseg, ↓reduceIte, Function.update_self, h0]
                    exact ⟨hq_end, hj.2.2.1⟩
                  · have hi := hG i; simp only [hia, ↓reduceIte] at hi
                    simp only [gstep, hj.2.2.2, hseg, ↓reduceIte, Function.update_of_ne hia]
                    exact hi
                · intro i _
                  by_cases hia : i = C.a
                  · subst hia
                    simp only [gstep, hj.2.2.2, hseg, ↓reduceIte, Function.update_self]
                    exact hq_end.symm
                  · have hi := hPh i hia
                    simp only [gstep, hj.2.2.2, hseg, ↓reduceIte, Function.update_of_ne hia]
                    cases hphi : g.ph i with
                    | idle => trivial
                    | moving y' => rw [hphi] at hi; exact hi
                    | looked Fr' τ' cf' =>
                      rw [hphi] at hi
                      rcases hi with hnoop | ha'
                      · exact Or.inl hnoop
                      · simp [authMove] at ha'
              · refine ⟨.leaderMove true, Or.inl rfl, ?_, ?_⟩
                · intro i
                  by_cases hia : i = C.a
                  · subst hia
                    simp only [↓reduceIte, gstep, hj.2.2.2, hseg, Function.update_self]
                    exact ⟨hq_seg, hq_end, hj.2.2.1, trivial⟩
                  · have hi := hG i
                    simp only [gstep, hj.2.2.2, hseg, ↓reduceIte, Function.update_of_ne hia]
                    exact hi
                · intro i hi_nm
                  have hi := hPh i hi_nm
                  simpa [gstep, hj.2.2.2, hseg, Function.update_of_ne hi_nm] using hi
          | finished => exact absurd hjm id
        · -- Non-moving robot has y = g.pos j, so q = g.pos j!
          have hj_ph := hPh j hjm; rw [hphj] at hj_ph
          subst hj_ph
          rw [segment_same] at hseg
          have hq_eq : q = g.pos j := Set.mem_singleton_iff.mp hseg
          have hupd : Function.update g.pos j q = g.pos := by rw [hq_eq, Function.update_eq_self]
          exact ⟨st, Or.inl rfl, by simpa [gstep, hphj, hseg, hupd] using hG,
            by simpa [gstep, hphj, hseg, hupd] using hPh⟩
      · exact ⟨st, Or.inl rfl, by simpa [gstep, hphj, hseg] using hG, by simpa [gstep, hphj, hseg] using hPh⟩
  · -- .arrive j
    cases hphj : g.ph j with
    | idle => exact ⟨st, Or.inl rfl, by simpa [gstep, hphj] using hG, by simpa [gstep, hphj] using hPh⟩
    | looked _ _ _ => exact ⟨st, Or.inl rfl, by simpa [gstep, hphj] using hG, by simpa [gstep, hphj] using hPh⟩
    | moving y =>
      by_cases hjm : isMovingRobot C st j
      · -- Active moving robot arrives at dest -> advance to nextStage!
        cases st with
        | staging m hm' mv =>
          cases mv with
          | false => exact absurd hjm id
          | true =>
            simp only [isMovingRobot] at hjm
            have hja : j ≠ C.a := fun h => by rw [h, C.hidx_a] at hjm; omega
            have hle : ¬ (C.idx j).val ≤ m := by omega
            have hj := hG j; simp only [hja, hle, ↓reduceIte] at hj; simp only [hjm, ↓reduceIte] at hj
            rw [hj.2.2.2] at hphj; cases hphj
            refine ⟨nextStage C.hF (.staging m hm' true),
              Or.inr (stageRank_nextStage_gt C.hF |>.1 m hm' rfl), ?_, ?_⟩
            · by_cases hnext : m + 1 < F.card - 1
              · simp only [nextStage, hnext, ↓reduceDIte]
                intro i
                have hi := hG i
                by_cases hij : i = j
                · subst hij
                  simp only [hja, hjm, le_rfl, ↓reduceIte, gstep, hj.2.2.2, Function.update_self]
                  exact ⟨trivial, hj.2.2.1⟩
                · have hne_m : (C.idx i).val ≠ m + 1 := fun h =>
                    hij (C.idx.injective (Fin.ext (h.trans hjm.symm)))
                  simp only [gstep, hj.2.2.2, Function.update_of_ne hij]
                  split_ifs with h1 h2
                  · simpa [h1] using hi
                  · have h2' : (C.idx i).val ≤ m := by omega
                    simpa [h1, h2'] using hi
                  · have h2' : ¬ (C.idx i).val ≤ m := by omega
                    simpa [h1, h2', hne_m] using hi
              · simp only [nextStage, hnext, ↓reduceDIte]
                intro i
                have hi := hG i
                by_cases hij : i = j
                · subst hij
                  have hle' : (C.idx i).val ≤ F.card - 1 := by omega
                  simp only [hja, hle', ↓reduceIte, gstep, hj.2.2.2, Function.update_self]
                  rw [hjm]; exact ⟨rfl, hj.2.2.1⟩
                · have hne_m : (C.idx i).val ≠ m + 1 := fun h =>
                    hij (C.idx.injective (Fin.ext (h.trans hjm.symm)))
                  simp only [gstep, hj.2.2.2, Function.update_of_ne hij]
                  by_cases h1 : i = C.a
                  · simp only [h1, ↓reduceIte] at hi ⊢; exact hi
                  · have h2 : (C.idx i).val ≤ F.card - 1 := by have := (C.idx i).isLt; omega
                    have h2' : (C.idx i).val ≤ m := by omega
                    simp only [h1, h2, h2', ↓reduceIte] at hi ⊢; exact hi
            · intro i _
              by_cases hij : i = j
              · subst hij; simp [gstep, hj.2.2.2]
              · have hi := hPh i (fun h => hij (C.idx.injective (Fin.ext (h.trans hjm.symm))))
                simp only [gstep, hj.2.2.2, Function.update_of_ne hij]
                cases hphi : g.ph i with
                | idle => trivial
                | moving y' => rw [hphi] at hi; exact hi
                | looked Fr' τ' cf' =>
                  rw [hphi] at hi
                  rcases hi with hnoop | ha'
                  · exact Or.inl hnoop
                  · simp [authMove] at ha'
        | placing k hk1 hkn mv =>
          cases mv with
          | false => exact absurd hjm id
          | true =>
            simp only [isMovingRobot] at hjm
            have hja : j ≠ C.a := fun h => by rw [h, C.hidx_a] at hjm; omega
            have hlt : ¬ (C.idx j).val < k := by omega
            have hj := hG j; simp only [hja, hlt, ↓reduceIte] at hj; simp only [hjm, ↓reduceIte] at hj
            rw [hj.2.2.2] at hphj; cases hphj
            refine ⟨nextStage C.hF (.placing k hk1 hkn true),
              Or.inr (stageRank_nextStage_gt C.hF |>.2.1 k hk1 hkn rfl), ?_, ?_⟩
            · by_cases hnext : 1 < k
              · simp only [nextStage, hnext, ↓reduceDIte]
                intro i
                have hi := hG i
                by_cases hij : i = j
                · subst hij
                  have hle' : ¬ (C.idx i).val ≤ k - 1 := by omega
                  simp only [hja, hle', ↓reduceIte, gstep, hj.2.2.2, Function.update_self]
                  exact ⟨trivial, hj.2.2.1⟩
                · have hne_k : (C.idx i).val ≠ k := fun h =>
                    hij (C.idx.injective (Fin.ext (h.trans hjm.symm)))
                  simp only [gstep, hj.2.2.2, Function.update_of_ne hij]
                  split_ifs with h1 h2
                  · simpa [h1] using hi
                  · have h2' : (C.idx i).val < k := by omega
                    simpa [h1, h2'] using hi
                  · have h2' : ¬ (C.idx i).val < k := by omega
                    simpa [h1, h2', hne_k] using hi
              · simp only [nextStage, hnext, ↓reduceDIte]
                intro i
                have hi := hG i
                by_cases hij : i = j
                · subst hij
                  simp only [hja, ↓reduceIte, gstep, hj.2.2.2, Function.update_self]
                  exact ⟨trivial, hj.2.2.1⟩
                · have hne_k : (C.idx i).val ≠ k := fun h =>
                    hij (C.idx.injective (Fin.ext (h.trans hjm.symm)))
                  simp only [gstep, hj.2.2.2, Function.update_of_ne hij]
                  split_ifs with h1
                  · simpa [h1] using hi
                  · have hlt' : ¬ (C.idx i).val < k := by have := C.idx_pos_of_ne_a h1; omega
                    simpa [h1, hlt', hne_k] using hi
            · intro i _
              by_cases hij : i = j
              · subst hij; simp [gstep, hj.2.2.2]
              · have hi := hPh i (fun h => hij (C.idx.injective (Fin.ext (h.trans hjm.symm))))
                simp only [gstep, hj.2.2.2, Function.update_of_ne hij]
                cases hphi : g.ph i with
                | idle => trivial
                | moving y' => rw [hphi] at hi; exact hi
                | looked Fr' τ' cf' =>
                  rw [hphi] at hi
                  rcases hi with hnoop | ha'
                  · exact Or.inl hnoop
                  · simp [authMove] at ha'
        | leaderMove mv =>
          cases mv with
          | false => exact absurd hjm id
          | true =>
            simp only [isMovingRobot] at hjm
            subst hjm
            have hj := hG C.a; simp only [↓reduceIte] at hj
            rw [hj.2.2.2] at hphj; cases hphj
            refine ⟨.finished, Or.inr (stageRank_nextStage_gt C.hF |>.2.2 rfl), ?_, ?_⟩
            · intro i
              by_cases hia : i = C.a
              · subst hia
                simp only [gstep, hj.2.2.2, Function.update_self]
                have h0 : C.idx C.a = ⟨0, by have := C.hF; omega⟩ := Fin.ext C.hidx_a
                rw [h0]; exact ⟨rfl, hj.2.2.1⟩
              · have hi := hG i; simp only [hia, ↓reduceIte] at hi
                simp only [gstep, hj.2.2.2, Function.update_of_ne hia]
                exact hi
            · intro i _
              by_cases hia : i = C.a
              · subst hia; simp [gstep, hj.2.2.2]
              · have hi := hPh i hia
                simp only [gstep, hj.2.2.2, Function.update_of_ne hia]
                cases hphi : g.ph i with
                | idle => trivial
                | moving y' => rw [hphi] at hi; exact hi
                | looked Fr' τ' cf' =>
                  rw [hphi] at hi
                  rcases hi with hnoop | ha'
                  · exact Or.inl hnoop
                  · simp [authMove] at ha'
        | finished => exact absurd hjm id
      · -- Non-moving robot arrives at g.pos j -> becomes idle, state stays st!
        have hj_ph := hPh j hjm; rw [hphj] at hj_ph
        subst hj_ph
        have hupd : Function.update g.pos j (g.pos j) = g.pos := Function.update_eq_self _ _
        refine ⟨st, Or.inl rfl, ?_, ?_⟩
        · cases st with
          | staging m hm' mv =>
            cases mv with
            | false => simpa [StageGeom, gstep, hphj, hupd] using hG
            | true =>
              intro i; have hi := hG i
              simp only [gstep, hphj, hupd]
              split_ifs with h1 h2 h3
              · simpa [h1] using hi
              · simpa [h1, h2] using hi
              · have hij : i ≠ j := fun h => by subst h; exact hjm h3
                simpa [h1, h2, h3, Function.update_of_ne hij] using hi
              · simpa [h1, h2, h3] using hi
          | placing k hk1 hkn mv =>
            cases mv with
            | false => simpa [StageGeom, gstep, hphj, hupd] using hG
            | true =>
              intro i; have hi := hG i
              simp only [gstep, hphj, hupd]
              split_ifs with h1 h2 h3
              · simpa [h1] using hi
              · simpa [h1, h2] using hi
              · have hij : i ≠ j := fun h => by subst h; exact hjm h3
                simpa [h1, h2, h3, Function.update_of_ne hij] using hi
              · simpa [h1, h2, h3] using hi
          | leaderMove mv =>
            cases mv with
            | false => simpa [StageGeom, gstep, hphj, hupd] using hG
            | true =>
              intro i; have hi := hG i
              simp only [gstep, hphj, hupd]
              split_ifs with h1
              · subst h1
                have hij : C.a ≠ j := fun h => by subst h; exact hjm rfl
                simp only [↓reduceIte] at hi
                simpa [Function.update_of_ne hij] using hi
              · simp only [h1, ↓reduceIte] at hi; exact hi
          | finished => simpa [StageGeom, gstep, hphj, hupd] using hG
        · intro i hi_nm
          by_cases hij : i = j
          · subst hij; simp [gstep, hphj]
          · have hi := hPh i hi_nm
            simpa [gstep, hphj, hupd, Function.update_of_ne hij] using hi

/-! ### 12. Liveness, termination, and `leader_forms` -/

open Classical in
/-- `stageRank` is bounded above by `4 * (n - 1) + 2`, with equality iff `st = .finished`. -/
private theorem stageRank_le_max {n : ℕ} (st : Stage n) :
    stageRank st ≤ 4 * (n - 1) + 2 ∧ (stageRank st = 4 * (n - 1) + 2 ↔ st = .finished) := by
  cases st with
  | staging m hm mv =>
    cases mv <;> (simp only [stageRank]; constructor <;> [omega; exact ⟨by omega, fun h => by cases h⟩])
  | placing k hk1 hkn mv =>
    cases mv <;> (simp only [stageRank]; constructor <;> [omega; exact ⟨by omega, fun h => by cases h⟩])
  | leaderMove mv =>
    cases mv <;> (simp only [stageRank]; constructor <;> [omega; exact ⟨by omega, fun h => by cases h⟩])
  | finished =>
    simp [stageRank]

open Classical in
/-- Given a trajectory of stages `st : ℕ → Stage F.card` satisfying `StageInv` from `t₀` on,
every non-finished stage strictly advances at some later time. -/
private theorem stage_advances {F : Multiset P} (C : FormCtx F) (phaseTwo : PatternRule)
    {g : ℕ → GS F.card (Fin 6)} {fr : ℕ → Fin F.card → Frame} {tr : ℕ → Fin F.card → ℝ}
    {ev : ℕ → Ev F.card P}
    (hRun : OpaqueRun (runRule phaseTwo formRule_Formation F) g fr tr ev)
    (hAx : OneAxis fr) {t₀ : ℕ}
    {st : ℕ → Stage F.card}
    (hInv : ∀ t ≥ t₀, StageInv C (runRule phaseTwo formRule_Formation F) (st t) (g t))
    (hMono : ∀ t ≥ t₀, st (t + 1) = st t ∨ stageRank (st t) < stageRank (st (t + 1)))
    {t : ℕ} (ht : t₀ ≤ t) (hne : st t ≠ .finished) :
    ∃ t' > t, stageRank (st t) < stageRank (st t') := by
  have hle_mono : ∀ s₁ s₂, t₀ ≤ s₁ → s₁ ≤ s₂ → stageRank (st s₁) ≤ stageRank (st s₂) := by
    intro s₁ s₂ hs₁ h12
    induction h12 with
    | refl => exact le_rfl
    | @step m hm ih =>
      rcases hMono m (le_trans hs₁ hm) with heq | hlt
      · rw [heq]; exact ih
      · exact le_trans ih hlt.le
  have hconst_of_rank : ∀ s₁ s₂, t₀ ≤ s₁ → s₁ ≤ s₂ →
      stageRank (st s₂) ≤ stageRank (st s₁) → st s₂ = st s₁ := by
    intro s₁ s₂ hs₁ h12 hle
    induction h12 with
    | refl => rfl
    | @step m hm ih =>
      have h1 := hle_mono s₁ m hs₁ hm
      simp only [Nat.succ_eq_add_one] at hle ⊢
      rcases hMono m (le_trans hs₁ hm) with heq | hlt
      · rw [heq]; exact ih (by rw [← heq]; exact hle)
      · omega
  by_contra hno
  push Not at hno
  have hstay : ∀ s ≥ t, st s = st t := fun s hs => by
    rcases eq_or_lt_of_le hs with rfl | hgt
    · rfl
    · exact hconst_of_rank t s ht hs (hno s hgt)
  -- Case split on st t: if moving = true, fair gives .arrive; if moving = false, activity gives .look + .compute!
  cases hst : st t with
  | finished => exact hne hst
  | staging m hm mv =>
    let j := C.r (m + 1) (by omega)
    have hj_idx : (C.idx j).val = m + 1 := C.idx_r (m + 1) _
    have hja : j ≠ C.a := C.r_ne_a (by omega) (by omega)
    cases mv with
    | true =>
      obtain ⟨s, hs, hev, y, hy⟩ := hRun.fair j t
      have hIs := hInv s (le_trans ht hs)
      have hIs1 := hInv (s + 1) (by omega)
      rw [hstay s hs, hst] at hIs
      rw [hstay (s + 1) (by omega), hst] at hIs1
      have hle : ¬ (C.idx j).val ≤ m := by omega
      have hj1 := hIs1.1 j; simp only [hja, hle, ↓reduceIte] at hj1; simp only [hj_idx, ↓reduceIte] at hj1
      have hph1 : (g (s + 1)).ph j = .idle := by
        rw [hRun.step s, hev]; exact gstep_arrive_idle hy
      rw [hph1] at hj1; cases hj1.2.2.2
    | false =>
      obtain ⟨l, c, htl, hlc, hlook, hcomp⟩ := activity hRun j t
      have hIl := hInv l (le_trans ht htl)
      have hIc1 := hInv (c + 1) (by omega)
      rw [hstay l htl, hst] at hIl
      rw [hstay (c + 1) (by omega), hst] at hIc1
      have hev := eval_staging_false C phaseTwo (hAx l j) hm hIl.1 j
      simp only [hj_idx, ↓reduceIte] at hev
      have hlt1 := light_after hRun hlook hcomp
      rw [hev.1] at hlt1
      have hle : ¬ (C.idx j).val ≤ m := by omega
      have hj1 := hIc1.1 j
      simp only [hja, hle, ↓reduceIte] at hj1
      rw [hj1.2] at hlt1; exact absurd hlt1 (by decide)
  | placing k hk1 hkn mv =>
    let j := C.r k hkn
    have hj_idx : (C.idx j).val = k := C.idx_r k hkn
    have hja : j ≠ C.a := C.r_ne_a hk1 hkn
    cases mv with
    | true =>
      obtain ⟨s, hs, hev, y, hy⟩ := hRun.fair j t
      have hIs := hInv s (le_trans ht hs)
      have hIs1 := hInv (s + 1) (by omega)
      rw [hstay s hs, hst] at hIs
      rw [hstay (s + 1) (by omega), hst] at hIs1
      have hlt' : ¬ (C.idx j).val < k := by omega
      have hj1 := hIs1.1 j; simp only [hja, hlt', ↓reduceIte] at hj1; simp only [hj_idx, ↓reduceIte] at hj1
      have hph1 : (g (s + 1)).ph j = .idle := by
        rw [hRun.step s, hev]; exact gstep_arrive_idle hy
      rw [hph1] at hj1; cases hj1.2.2.2
    | false =>
      obtain ⟨l, c, htl, hlc, hlook, hcomp⟩ := activity hRun j t
      have hIl := hInv l (le_trans ht htl)
      have hIc1 := hInv (c + 1) (by omega)
      rw [hstay l htl, hst] at hIl
      rw [hstay (c + 1) (by omega), hst] at hIc1
      have hev := eval_placing_false C phaseTwo (hAx l j) hk1 hkn hIl.1 j
      simp only [hj_idx, ↓reduceIte] at hev
      have hlt1 := light_after hRun hlook hcomp
      rw [hev.1] at hlt1
      have hle' : (C.idx j).val ≤ k := by omega
      have hj1 := hIc1.1 j
      simp only [hja, hle', ↓reduceIte] at hj1
      rw [hj1.2] at hlt1; exact absurd hlt1 (by decide)
  | leaderMove mv =>
    cases mv with
    | true =>
      obtain ⟨s, hs, hev, y, hy⟩ := hRun.fair C.a t
      have hIs1 := hInv (s + 1) (by omega)
      rw [hstay (s + 1) (by omega), hst] at hIs1
      have ha1 := hIs1.1 C.a; simp only [↓reduceIte] at ha1
      have hph1 : (g (s + 1)).ph C.a = .idle := by
        rw [hRun.step s, hev]; exact gstep_arrive_idle hy
      rw [hph1] at ha1; cases ha1.2.2.2
    | false =>
      obtain ⟨l, c, htl, hlc, hlook, hcomp⟩ := activity hRun C.a t
      have hIl := hInv l (le_trans ht htl)
      have hIc1 := hInv (c + 1) (by omega)
      rw [hstay l htl, hst] at hIl
      rw [hstay (c + 1) (by omega), hst] at hIc1
      have hev := eval_leaderMove_false C phaseTwo (hAx l C.a) hIl.1 C.a
      simp only [↓reduceIte] at hev
      have hlt1 := light_after hRun hlook hcomp
      rw [hev.1] at hlt1
      have ha1 := hIc1.1 C.a; simp only [↓reduceIte] at ha1
      rw [ha1.2] at hlt1; exact absurd hlt1 (by decide)

theorem leader_forms : ∃ form : PatternRule, ∀ (phaseTwo : PatternRule) {n : ℕ}
    (F : Multiset P), 2 < F.card → F.card = n → F.Nodup →
    ∀ (g : ℕ → GS n (Fin 6)) (fr : ℕ → Fin n → Frame) (tr : ℕ → Fin n → ℝ) (ev : ℕ → Ev n P),
      OpaqueRun (runRule phaseTwo form F) g fr tr ev → OneAxis fr →
      ∀ t₀, Leader (g t₀) → PendingNoops (runRule phaseTwo form F) (g t₀) →
        Survey.PatternFormation.GoalTerminating (fun t => (g t).pos) F := by
  refine ⟨formRule_Formation, ?_⟩
  intro phaseTwo n F hF hcard hnd g fr tr ev hRun hAx t₀ hLead hNoop
  subst hcard
  rcases hLead with ⟨hp₀, a, hlta, hother, hside⟩
  obtain ⟨σ, hσ, ha_x⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ i ≠ a, 0 < σ * ((g t₀).pos i 0 - (g t₀).pos a 0) := by
    rcases hside with hpos | hneg
    · exact ⟨1, Or.inl rfl, fun i hi => by linarith [hpos i hi]⟩
    · exact ⟨-1, Or.inr rfl, fun i hi => by linarith [hneg i hi]⟩
  obtain ⟨idx, hidx_a, hidx_lt⟩ := exists_lexIdx hp₀ hσ ha_x
  let C : FormCtx F := {
    hF := hF
    hnd := hnd
    p₀ := (g t₀).pos
    hp₀ := hp₀
    a := a
    σ := σ
    hσ := hσ
    ha_y := fun i hi => (hother i hi).1
    ha_x := ha_x
    idx := idx
    hidx_a := hidx_a
    hidx_lt := hidx_lt
  }
  -- Build the stage trajectory from t₀ forward by recursion using stageInv_step
  have hInit : StageInv C (runRule phaseTwo formRule_Formation F)
      (.staging 0 (by omega) false) (g t₀) :=
    stageInv_init C (runRule phaseTwo formRule_Formation F) rfl hlta (fun i hi => (hother i hi).2) hNoop
  let stepFn : (k : ℕ) → { st : Stage F.card // StageInv C (runRule phaseTwo formRule_Formation F) st (g (t₀ + k)) } :=
    Nat.rec ⟨.staging 0 (by omega) false, by simpa using hInit⟩ fun k prev =>
      let hex := stageInv_step C phaseTwo (hAx (t₀ + k)) prev.2
      ⟨Classical.choose hex, by
        rw [show t₀ + (k + 1) = (t₀ + k) + 1 by omega, hRun.step (t₀ + k)]
        exact (Classical.choose_spec hex).2⟩
  let st : ℕ → Stage F.card := fun t => if h : t₀ ≤ t then (stepFn (t - t₀)).val else .finished
  have hInv : ∀ t ≥ t₀, StageInv C (runRule phaseTwo formRule_Formation F) (st t) (g t) := by
    intro t ht
    simp only [st, ht, ↓reduceDIte]
    have hprop := (stepFn (t - t₀)).property
    convert hprop using 2; omega
  have hMono : ∀ t ≥ t₀, st (t + 1) = st t ∨ stageRank (st t) < stageRank (st (t + 1)) := by
    intro t ht
    have ht1 : t₀ ≤ t + 1 := by omega
    simp only [st, ht, ht1, ↓reduceDIte]
    have hsub : t + 1 - t₀ = (t - t₀) + 1 := by omega
    rw [hsub]
    exact (Classical.choose_spec (stageInv_step C phaseTwo (hAx (t₀ + (t - t₀))) (stepFn (t - t₀)).2)).1
  -- Reach finished by strong induction on remaining rank
  have hReach : ∀ d t, t₀ ≤ t → 4 * (F.card - 1) + 2 - stageRank (st t) ≤ d →
      ∃ T ≥ t, st T = .finished := by
    intro d
    induction d with
    | zero =>
      intro t ht hle
      have hmax := (stageRank_le_max (st t)).1
      have heq : stageRank (st t) = 4 * (F.card - 1) + 2 := by omega
      exact ⟨t, le_rfl, (stageRank_le_max (st t)).2.mp heq⟩
    | succ d ih =>
      intro t ht hle
      by_cases hfin : st t = .finished
      · exact ⟨t, le_rfl, hfin⟩
      · obtain ⟨t', htt', hgt⟩ := stage_advances C phaseTwo hRun hAx hInv hMono ht hfin
        obtain ⟨T, hT, hfinT⟩ := ih t' (by omega) (by omega)
        exact ⟨T, by omega, hfinT⟩
  obtain ⟨T, hTt₀, hfinT⟩ := hReach (4 * (F.card - 1) + 2) t₀ le_rfl (by omega)
  have hStayFin : ∀ t ≥ T, st t = .finished := by
    intro t ht
    induction ht with
    | refl => exact hfinT
    | @step m hm ih =>
      simp only [Nat.succ_eq_add_one]
      rcases hMono m (le_trans hTt₀ hm) with heq | hlt
      · exact heq.trans ih
      · rw [ih] at hlt
        have hmax := (stageRank_le_max (st (m + 1))).1
        have hf : stageRank (Stage.finished (n := F.card)) = 4 * (F.card - 1) + 2 := rfl
        rw [hf] at hlt
        omega
  refine ⟨T, ?_, ?_⟩
  · intro i t ht
    have hGt := (hInv t (by omega)).1
    have hGT := (hInv T hTt₀).1
    rw [hStayFin t ht] at hGt
    rw [hfinT] at hGT
    dsimp only
    rw [(hGt i).1, (hGT i).1]
  · have hGT := (hInv T hTt₀).1
    rw [hfinT] at hGT
    exact similarTo_of_target_bijection C.hnd C.hσ C.u_pos (π := C.idx) (fun i => (hGT i).1)

end MobilityMatters.Survey.PatternFormation.BoseOpaque
