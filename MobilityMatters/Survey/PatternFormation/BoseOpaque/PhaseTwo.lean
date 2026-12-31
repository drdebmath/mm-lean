module

public import MobilityMatters.Survey.PatternFormation.BoseOpaque.Protocol

@[expose] public section

/-!
Phase 2: two candidates in the leftmost column elect one leader ([Bose2021Opaque] §5.1 Alg 3, Thms 4-5).

Subtask of hub task 932 ([Bose2021Opaque] Thm 7, sufficiency).

| Source | Lean name | Status |
|---|---|---|
| [Bose2021Opaque] §5.1 Alg 3, Thms 4-5 | `candidate_to_leader` | PROVED |
-/

namespace MobilityMatters.Survey.PatternFormation.BoseOpaque

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs


/-! ### 1. Frames and Opaque Geometry -/

open Classical in
noncomputable def PhaseTwo.AxF (Fr : Frame) : Prop := Fr.R 0 1 = 0 ∧ Fr.R 1 1 = 1

open Classical in
theorem PhaseTwo.axF_R10 {Fr : Frame} (h : AxF Fr) : Fr.R 1 0 = 0 := by
  have := congrFun (congrFun Fr.orthogonal 0) 1
  simpa [Matrix.mul_apply, Fin.sum_univ_two, h.1, h.2] using this

open Classical in
theorem PhaseTwo.axF_sign {Fr : Frame} (h : AxF Fr) : Fr.R 0 0 = 1 ∨ Fr.R 0 0 = -1 := by
  have := congrFun (congrFun Fr.orthogonal 0) 0
  have h2 : Fr.R 0 0 * Fr.R 0 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, axF_R10 h] using this
  exact mul_self_eq_one_iff.1 h2

open Classical in
theorem PhaseTwo.loc0 {Fr : Frame} (h : AxF Fr) (x : P) :
    (Fr.toLocal x) 0 = Fr.scale * (Fr.R 0 0 * (x 0 - Fr.origin 0)) := by
  simp [Frame.toLocal, h.1]

open Classical in
theorem PhaseTwo.loc1 {Fr : Frame} (h : AxF Fr) (x : P) :
    (Fr.toLocal x) 1 = Fr.scale * (x 1 - Fr.origin 1) := by
  simp [Frame.toLocal, h.2, axF_R10 h]

open Classical in
theorem PhaseTwo.glob0 {Fr : Frame} (h : AxF Fr) (u : P) :
    (Fr.toGlobal u) 0 = Fr.origin 0 + Fr.scale⁻¹ * (Fr.R 0 0 * u 0) := by
  simp [Frame.toGlobal, axF_R10 h]

open Classical in
theorem PhaseTwo.glob1 {Fr : Frame} (h : AxF Fr) (u : P) :
    (Fr.toGlobal u) 1 = Fr.origin 1 + Fr.scale⁻¹ * u 1 := by
  simp [Frame.toGlobal, h.1, h.2]

open Classical in
theorem PhaseTwo.toLocal_inj (Fr : Frame) {x y : P} (h : Fr.toLocal x = Fr.toLocal y) : x = y := by
  rw [← Fr.toGlobal_toLocal x, h, Fr.toGlobal_toLocal]

open Classical in
theorem PhaseTwo.loc1_lt_iff {Fr : Frame} (h : AxF Fr) {x y : P} :
    (Fr.toLocal x) 1 < (Fr.toLocal y) 1 ↔ x 1 < y 1 := by
  rw [loc1 h, loc1 h]
  constructor <;> intro h1 <;> nlinarith [Fr.scale_pos]

open Classical in
theorem PhaseTwo.loc1_le_iff {Fr : Frame} (h : AxF Fr) {x y : P} :
    (Fr.toLocal x) 1 ≤ (Fr.toLocal y) 1 ↔ x 1 ≤ y 1 := by
  rw [loc1 h, loc1 h]
  constructor <;> intro h1 <;> nlinarith [Fr.scale_pos]

open Classical in
theorem PhaseTwo.loc1_eq_iff {Fr : Frame} (h : AxF Fr) {x y : P} :
    (Fr.toLocal x) 1 = (Fr.toLocal y) 1 ↔ x 1 = y 1 := by
  rw [loc1 h, loc1 h]
  constructor <;> intro h1 <;> nlinarith [Fr.scale_pos]

open Classical in
theorem PhaseTwo.loc0_sub {Fr : Frame} (h : AxF Fr) (x y : P) :
    (Fr.toLocal x) 0 - (Fr.toLocal y) 0 = Fr.scale * (Fr.R 0 0 * (x 0 - y 0)) := by
  rw [loc0 h, loc0 h]; ring

open Classical in
theorem PhaseTwo.loc1_sub {Fr : Frame} (h : AxF Fr) (x y : P) :
    (Fr.toLocal x) 1 - (Fr.toLocal y) 1 = Fr.scale * (x 1 - y 1) := by
  rw [loc1 h, loc1 h]; ring

open Classical in
theorem PhaseTwo.dist_lt_of_openSegment {x y z : P} (hxy : x ≠ y) (hz : z ∈ openSegment ℝ x y) :
    dist x z < dist x y := by
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hz
  have hα' : α = 1 - β := by linarith
  subst hα'
  have e : x - ((1 - β) • x + β • y) = β • (x - y) := by module
  rw [dist_eq_norm, dist_eq_norm, e, norm_smul, Real.norm_of_nonneg hβ.le]
  have : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  nlinarith

open Classical in
theorem PhaseTwo.seg_coord {x y z : P} (hz : z ∈ segment ℝ x y) (hzx : z ≠ x) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ ∀ i : Fin 2, z i = x i + β * (y i - x i) := by
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hz
  have hα' : α = 1 - β := by linarith
  subst hα'
  refine ⟨β, lt_of_le_of_ne hβ ?_, by linarith, fun i => ?_⟩
  · rintro rfl; apply hzx; simp
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

open Classical in
theorem PhaseTwo.openSeg_coord {x y z : P} (hz : z ∈ openSegment ℝ x y) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∀ i : Fin 2, z i = x i + β * (y i - x i) := by
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hz
  have hα' : α = 1 - β := by linarith
  subst hα'
  refine ⟨β, hβ, by linarith, fun i => ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

open Classical in
theorem PhaseTwo.seesOpaque_symm {n : ℕ} {c : Config n} {i j : Fin n}
    (h : SeesOpaque c i j) : SeesOpaque c j i := by
  intro k hkj hki hmem
  exact h k hki hkj (openSegment_symm ℝ (c j) (c i) ▸ hmem)

open Classical in
theorem PhaseTwo.near_visible {n : ℕ} (c : Config n) (hc : Function.Injective c) (j k : Fin n)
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

/-! ### 2. Canonical Lex Comparison on `Finset (ℝ × ℝ)` -/

open Classical in
noncomputable def PhaseTwo.lexPairLe (a b : ℝ × ℝ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

open Classical in
noncomputable def PhaseTwo.lexPairLt (a b : ℝ × ℝ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

open Classical in
theorem PhaseTwo.lexPairLt_irrefl (a : ℝ × ℝ) : ¬ lexPairLt a a := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

open Classical in
theorem PhaseTwo.lexPairLt_trans {a b c : ℝ × ℝ} (h1 : lexPairLt a b) (h2 : lexPairLt b c) :
    lexPairLt a c := by
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, lt_trans h1 h2⟩

open Classical in
theorem PhaseTwo.lexPairLt_trichotomy (a b : ℝ × ℝ) :
    lexPairLt a b ∨ a = b ∨ lexPairLt b a := by
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy a.2 b.2 with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h, h2⟩)
    · exact Or.inr (Or.inl (Prod.ext h h2))
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, h2⟩))
  · exact Or.inr (Or.inr (Or.inl h))

open Classical in
theorem PhaseTwo.exists_lexMin (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, x ≠ m → lexPairLt m x := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨a, Finset.mem_singleton_self a, fun x hx hxa => absurd (Finset.mem_singleton.1 hx) hxa⟩
    · obtain ⟨m, hm, hmin⟩ := ih hs
      rcases lexPairLt_trichotomy a m with h | rfl | h
      · refine ⟨a, Finset.mem_insert_self a s, fun x hx hxa => ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hxs
        · exact absurd rfl hxa
        · rcases eq_or_ne x m with rfl | hxm
          · exact h
          · exact lexPairLt_trans h (hmin x hxs hxm)
      · exact ⟨a, Finset.mem_insert_self a s, fun x hx hxa =>
          hmin x ((Finset.mem_insert.1 hx).resolve_left hxa) hxa⟩
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx hxm => ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hxs
        · exact h
        · exact hmin x hxs hxm

open Classical in
theorem PhaseTwo.lexMin_unique {S : Finset (ℝ × ℝ)} {m₁ m₂ : ℝ × ℝ}
    (h1 : m₁ ∈ S) (hm1 : ∀ x ∈ S, x ≠ m₁ → lexPairLt m₁ x)
    (h2 : m₂ ∈ S) (hm2 : ∀ x ∈ S, x ≠ m₂ → lexPairLt m₂ x) : m₁ = m₂ := by
  by_contra hne
  exact lexPairLt_irrefl m₁ (lexPairLt_trans (hm1 m₂ h2 (Ne.symm hne)) (hm2 m₁ h1 hne))

open Classical in
noncomputable def PhaseTwo.finsetLexLt (A B : Finset (ℝ × ℝ)) : Prop :=
  ∃ m ∈ (A \ B) ∪ (B \ A), (∀ x ∈ (A \ B) ∪ (B \ A), x ≠ m → lexPairLt m x) ∧ m ∈ A

open Classical in
theorem PhaseTwo.finsetLexLt_asymm {A B : Finset (ℝ × ℝ)} (h : finsetLexLt A B) : ¬ finsetLexLt B A := by
  obtain ⟨m₁, hm1, hmin1, hm1A⟩ := h
  rintro ⟨m₂, hm2, hmin2, hm2B⟩
  have hcomm : (B \ A) ∪ (A \ B) = (A \ B) ∪ (B \ A) := Finset.union_comm _ _
  rw [hcomm] at hm2 hmin2
  have heq : m₁ = m₂ := lexMin_unique hm1 hmin1 hm2 hmin2
  subst heq
  rcases Finset.mem_union.1 hm1 with h1 | h1
  · exact (Finset.mem_sdiff.1 h1).2 hm2B
  · exact (Finset.mem_sdiff.1 h1).2 hm1A

open Classical in
theorem PhaseTwo.finsetLexLt_trichotomy (A B : Finset (ℝ × ℝ)) :
    finsetLexLt A B ∨ A = B ∨ finsetLexLt B A := by
  by_cases hAB : A = B
  · exact Or.inr (Or.inl hAB)
  · have hne : ((A \ B) ∪ (B \ A)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty,
          Finset.sdiff_eq_empty_iff_subset, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hAB (Finset.Subset.antisymm hempty.1 hempty.2)
    obtain ⟨m, hm, hmin⟩ := exists_lexMin _ hne
    rcases Finset.mem_union.1 hm with h1 | h1
    · exact Or.inl ⟨m, hm, hmin, (Finset.mem_sdiff.1 h1).1⟩
    · refine Or.inr (Or.inr ⟨m, ?_, ?_, (Finset.mem_sdiff.1 h1).1⟩)
      · rwa [Finset.union_comm]
      · intro x hx hxm; exact hmin x (by rwa [Finset.union_comm] at hx) hxm

/-! ### 3. The Phase-2 Rule (`phaseTwoRule`) -/

open Classical in
noncomputable def PhaseTwo.strictExtremeView {n : ℕ} (v : OView n) : Prop :=
  (∀ p ∈ otherPositions v, v.own 0 < p 0) ∨ (∀ p ∈ otherPositions v, p 0 < v.own 0)

open Classical in
noncomputable def PhaseTwo.computeDest2Delta {n : ℕ} (v : OView n) (r0 : P) (L' : Finset P)
    (hL' : L'.Nonempty) : ℝ :=
  let x' := L'.inf' hL' (fun p => p 1)
  let dLL' := x' - v.own 1
  let H := L'.filter fun p =>
    (v.own 0 < r0 0 ∧ r0 0 < p 0) ∨ (p 0 < r0 0 ∧ r0 0 < v.own 0)
  if hH : H.Nonempty then
    let ymax := H.sup' hH (fun p => |p 0 - r0 0|)
    (1 / 2 : ℝ) * dLL' * |r0 0 - v.own 0| / ymax
  else dLL'

open Classical in
noncomputable def PhaseTwo.halfNormSet (C0 : Finset P) (x x' K0 dir : ℝ) : Finset (ℝ × ℝ) :=
  (C0.filter fun p => 0 < (p 0 - K0) * dir).image fun p =>
    ((p 1 - x) / (x' - x), (p 0 - K0) * dir / (x' - x))

open Classical in
noncomputable def PhaseTwo.phaseTwoRule : PatternRule := fun F v =>
  let n := F.card
  let c := v.ownLight.getD off
  if c = symmetry then
    if ∃ q ∈ (show Finset (P × Fin 6) from v.othersLights), q.2 = off ∧ q.1 1 < v.own 1 then
      (off, v.own)
    else stay v
  else if c = off then
    if h : ∃ p ∈ (show Finset (P × Fin 6) from v.othersLights),
        ∃ q ∈ (show Finset (P × Fin 6) from v.othersLights),
          p.2 = symmetry ∧ q.2 = symmetry ∧ p.1 ≠ q.1 ∧ p.1 1 = q.1 1 ∧ p.1 1 < v.own 1 then
      let p := Classical.choose h
      let hp := Classical.choose_spec h
      let q := Classical.choose hp.2
      let xL := p.1 1
      let m := (p.1 0 + q.1 0) / 2
      if v.own 0 = m ∧ (∀ r ∈ otherPositions v, r 0 = m → v.own 1 ≤ r 1) ∧
          (∀ r ∈ otherPositions v, xL ≤ r 1) then
        (off, !₂[v.own 0, 2 * xL - v.own 1])
      else stay v
    else stay v
  else if c = candidate then
    if h : ∃ q ∈ (show Finset (P × Fin 6) from v.othersLights),
        q.1 ≠ v.own ∧ q.1 1 = v.own 1 ∧ (q.2 = candidate ∨ q.2 = symmetry) then
      let r' := Classical.choose h
      let L' := nearestRight v
      if hL' : L'.Nonempty then
        let x' := L'.inf' hL' (fun p => p 1)
        let K0 := (∑ p ∈ L', p 0) / (L'.card : ℝ)
        let dr := |v.own 0 - K0|
        let dr' := |r'.1 0 - K0|
        let dir : ℝ := if v.own 0 < r'.1 0 then -1 else 1
        if r'.2 = symmetry then
          if dr < dr' then (candidate, !₂[2 * K0 - r'.1 0, v.own 1])
          else if dr = dr' then (symmetry, v.own)
          else stay v
        else
          -- r'.2 = candidate
          if 0 ≤ (v.own 0 - K0) * (r'.1 0 - K0) then
            -- Same closed half-plane of K0
            if dr' < dr then
              if strictExtremeView v then
                (candidate, !₂[v.own 0, (v.own 1 + x') / 2])
              else
                (candidate, !₂[v.own 0 + dir * dr, v.own 1])
            else stay v
          else
            -- Opposite open half-planes of K0
            if dr < dr' then stay v
            else if (show Finset P from v.seen).card = n ∧ strictExtremeView v then
              let C0 := (otherPositions v).erase r'.1
              let Hr := halfNormSet C0 (v.own 1) x' K0 dir
              let Hr' := halfNormSet C0 (v.own 1) x' K0 (-dir)
              if Hr = Hr' then
                if ∃ p ∈ C0, p 0 = K0 then (symmetry, v.own)
                else (candidate, !₂[v.own 0, (v.own 1 + x') / 2])
              else if finsetLexLt Hr Hr' then
                (candidate, !₂[v.own 0, v.own 1 - computeDest2Delta v r'.1 L' hL'])
              else
                (candidate, !₂[v.own 0, (v.own 1 + x') / 2])
            else
              (candidate, !₂[v.own 0 + dir * dr, v.own 1])
      else stay v
    else stay v
  else stay v

open Classical in
theorem PhaseTwo.phaseTwoRule_symmetry (F : Multiset P) (v : OView 0) (h : v.ownLight = some symmetry) :
    phaseTwoRule F v =
      if ∃ q ∈ (show Finset (P × Fin 6) from v.othersLights), q.2 = off ∧ q.1 1 < v.own 1 then
        (off, v.own)
      else (symmetry, v.own) := by
  unfold phaseTwoRule stay
  simp only [h, Option.getD_some, ↓reduceIte]

open Classical in
theorem PhaseTwo.phaseTwoRule_off_no_two (F : Multiset P) (v : OView 0) (h : v.ownLight = some off)
    (hno : ¬ ∃ p ∈ (show Finset (P × Fin 6) from v.othersLights),
      ∃ q ∈ (show Finset (P × Fin 6) from v.othersLights),
        p.2 = symmetry ∧ q.2 = symmetry ∧ p.1 ≠ q.1 ∧ p.1 1 = q.1 1 ∧ p.1 1 < v.own 1) :
    phaseTwoRule F v = (off, v.own) := by
  unfold phaseTwoRule stay
  have hc : off ≠ symmetry := by decide
  simp only [h, Option.getD_some, hc, ↓reduceIte]
  rw [dif_neg hno]

open Classical in
theorem PhaseTwo.phaseTwoRule_off_two (F : Multiset P) (v : OView 0) (h : v.ownLight = some off)
    (hex : ∃ p ∈ (show Finset (P × Fin 6) from v.othersLights),
      ∃ q ∈ (show Finset (P × Fin 6) from v.othersLights),
        p.2 = symmetry ∧ q.2 = symmetry ∧ p.1 ≠ q.1 ∧ p.1 1 = q.1 1 ∧ p.1 1 < v.own 1)
    {xL m : ℝ}
    (huniq : ∀ p ∈ (show Finset (P × Fin 6) from v.othersLights),
      ∀ q ∈ (show Finset (P × Fin 6) from v.othersLights),
        p.2 = symmetry → q.2 = symmetry → p.1 ≠ q.1 → p.1 1 = q.1 1 →
        p.1 1 = xL ∧ (p.1 0 + q.1 0) / 2 = m) :
    phaseTwoRule F v =
      if v.own 0 = m ∧ (∀ r ∈ otherPositions v, r 0 = m → v.own 1 ≤ r 1) ∧
          (∀ r ∈ otherPositions v, xL ≤ r 1) then
        (off, !₂[v.own 0, 2 * xL - v.own 1])
      else (off, v.own) := by
  unfold phaseTwoRule stay
  have hc : off ≠ symmetry := by decide
  simp only [h, Option.getD_some, hc, ↓reduceIte]
  rw [dif_pos hex]
  set p := Classical.choose hex
  have hp := Classical.choose_spec hex
  set q := Classical.choose hp.2
  have hq := Classical.choose_spec hp.2
  have ⟨hxL, hm⟩ := huniq p hp.1 q hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2.1
  rw [hxL, hm]

open Classical in
theorem PhaseTwo.phaseTwoRule_candidate_sym (F : Multiset P) (v : OView 0) (h : v.ownLight = some candidate)
    (hr' : ∃ q ∈ (show Finset (P × Fin 6) from v.othersLights),
      q.1 ≠ v.own ∧ q.1 1 = v.own 1 ∧ (q.2 = candidate ∨ q.2 = symmetry))
    {q0 : P × Fin 6}
    (huniq : ∀ q ∈ (show Finset (P × Fin 6) from v.othersLights),
      q.1 ≠ v.own → q.1 1 = v.own 1 → (q.2 = candidate ∨ q.2 = symmetry) → q = q0)
    (hq0_sym : q0.2 = symmetry)
    (hL' : (nearestRight v).Nonempty) :
    let L' := nearestRight v
    let K0 := (∑ p ∈ L', p 0) / (L'.card : ℝ)
    phaseTwoRule F v =
      if |v.own 0 - K0| < |q0.1 0 - K0| then (candidate, !₂[2 * K0 - q0.1 0, v.own 1])
      else if |v.own 0 - K0| = |q0.1 0 - K0| then (symmetry, v.own)
      else (candidate, v.own) := by
  unfold phaseTwoRule stay
  have hc1 : candidate ≠ symmetry := by decide
  have hc2 : candidate ≠ off := by decide
  simp only [h, Option.getD_some, hc1, hc2, ↓reduceIte]
  rw [dif_pos hr', dif_pos hL']
  have hch : Classical.choose hr' = q0 := by
    have hsp := Classical.choose_spec hr'
    exact huniq _ hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2
  rw [hch, if_pos hq0_sym]


/-! ### 4. Stage B: Unique Leftmost Off Robot to Leader with PendingNoops -/


open Classical in
noncomputable def PhaseTwo.r0 {m : ℕ} (v : OView m) : OView 0 :=
  ⟨v.own, v.seen, v.ownLight, v.othersLights⟩

open Classical in
theorem PhaseTwo.runRule_r0 {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P) (v : OView n) :
    runRule phaseTwo form F v = dispatch phaseTwo form F (r0 v) := rfl

open Classical in
theorem PhaseTwo.dispatch_phaseOne {m : ℕ} (phaseTwo form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    (v : OView m) (hd : v.ownLight ≠ some done) (hl : ¬ hasColour v leader)
    (hp2 : ¬ usePhaseTwo v) :
    dispatch phaseTwo form F (r0 v) = phaseOne (r0 v) := by
  have h1 : ¬ (F.card ≤ 2 ∨ (r0 v).ownLight = some done) := by
    rintro (h | h)
    · omega
    · exact hd h
  have h2 : ¬ hasColour (r0 v) leader := hl
  have h3 : ¬ usePhaseTwo (r0 v) := hp2
  unfold dispatch
  rw [if_neg h1, if_neg h2, if_neg h3]

open Classical in
theorem PhaseTwo.dispatch_phaseTwo {m : ℕ} (phaseTwo form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    (v : OView m) (hd : v.ownLight ≠ some done) (hl : ¬ hasColour v leader)
    (hp2 : usePhaseTwo v) :
    dispatch phaseTwo form F (r0 v) = phaseTwo F (r0 v) := by
  have h1 : ¬ (F.card ≤ 2 ∨ (r0 v).ownLight = some done) := by
    rintro (h | h)
    · omega
    · exact hd h
  have h2 : ¬ hasColour (r0 v) leader := hl
  have h3 : usePhaseTwo (r0 v) := hp2
  unfold dispatch
  rw [if_neg h1, if_neg h2, if_pos h3]

open Classical in
theorem PhaseTwo.phaseOne_stay_of_left_off {m : ℕ} (w : OView m) (hown : w.ownLight = some off)
    (q : P × Fin 6) (hq : q ∈ (show Finset (P × Fin 6) from w.othersLights))
    (hqseen : q.1 ∈ otherPositions w)
    (hql : q.1 1 < w.own 1) (hqo : q.2 = off) :
    phaseOne w = (off, w.own) := by
  have hnotLeft : ¬ ∀ p ∈ otherPositions w, w.own 1 < p 1 :=
    fun h => (not_lt_of_gt hql) (h q.1 hqseen)
  have hmemLeft : q ∈ (show Finset (P × Fin 6) from w.othersLights).filter (fun p => p.1 1 < w.own 1) :=
    Finset.mem_filter.2 ⟨hq, hql⟩
  have hnotTerm : ¬ leftmostTerminal w := by
    unfold leftmostTerminal
    rintro (⟨hemp, _, _⟩ | ⟨q', _, hsing, hqc, _⟩)
    · rw [hemp] at hmemLeft; exact Finset.notMem_empty _ hmemLeft
    · rw [hsing, Finset.mem_singleton] at hmemLeft
      rw [hmemLeft] at hqo
      exact (by decide : off ≠ candidate) (hqo.symm.trans hqc)
  have hnl' : ¬ ((∀ p ∈ otherPositions w, w.own 1 < p 1) ∧
      ∀ q ∈ (show Finset (P × Fin 6) from w.othersLights), q.2 = off) := fun h => hnotLeft h.1
  unfold phaseOne
  simp only [hown, Option.getD_some, ↓reduceIte, hnl', hnotTerm, stay]

open Classical in
theorem PhaseTwo.phaseOne_stay_of_two_left {m : ℕ} (w : OView m) (hown : w.ownLight = some off)
    (q₁ q₂ : P × Fin 6) (hq₁ : q₁ ∈ (show Finset (P × Fin 6) from w.othersLights))
    (hq₂ : q₂ ∈ (show Finset (P × Fin 6) from w.othersLights))
    (hq₁seen : q₁.1 ∈ otherPositions w)
    (hql₁ : q₁.1 1 < w.own 1) (hql₂ : q₂.1 1 < w.own 1) (hne : q₁ ≠ q₂) :
    phaseOne w = (off, w.own) := by
  have hnotLeft : ¬ ∀ p ∈ otherPositions w, w.own 1 < p 1 :=
    fun h => (not_lt_of_gt hql₁) (h q₁.1 hq₁seen)
  have hm1 : q₁ ∈ (show Finset (P × Fin 6) from w.othersLights).filter (fun p => p.1 1 < w.own 1) :=
    Finset.mem_filter.2 ⟨hq₁, hql₁⟩
  have hm2 : q₂ ∈ (show Finset (P × Fin 6) from w.othersLights).filter (fun p => p.1 1 < w.own 1) :=
    Finset.mem_filter.2 ⟨hq₂, hql₂⟩
  have hnotTerm : ¬ leftmostTerminal w := by
    unfold leftmostTerminal
    rintro (⟨hemp, _, _⟩ | ⟨q', _, hsing, _, _⟩)
    · rw [hemp] at hm1; exact Finset.notMem_empty _ hm1
    · rw [hsing, Finset.mem_singleton] at hm1 hm2
      exact hne (hm1.trans hm2.symm)
  have hnl' : ¬ ((∀ p ∈ otherPositions w, w.own 1 < p 1) ∧
      ∀ q ∈ (show Finset (P × Fin 6) from w.othersLights), q.2 = off) := fun h => hnotLeft h.1
  unfold phaseOne
  simp only [hown, Option.getD_some, ↓reduceIte, hnl', hnotTerm, stay]

open Classical in
theorem PhaseTwo.arith_bl (σ s G X M O : ℝ) (hσ : σ = 1 ∨ σ = -1) (hs : 0 < s) (hG : 0 < G) :
    |O + s⁻¹ * (σ * (if s * (σ * (X - O)) ≤ s * (σ * (M - O)) then s * (σ * (X - O)) - s * G
      else s * (σ * (X - O)) + s * G)) - M| = |X - M| + G := by
  have hs' : s ≠ 0 := hs.ne'
  rcases hσ with rfl | rfl
  · split_ifs with h
    · have h1 : X ≤ M := by nlinarith
      have e : O + s⁻¹ * (1 * (s * (1 * (X - O)) - s * G)) - M = X - G - M := by
        rw [show (1:ℝ) * (s * (1 * (X - O)) - s * G) = s * (X - O - G) by ring,
          inv_mul_cancel_left₀ hs']; ring
      rw [e, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
    · have h1 : M < X := by nlinarith
      have e : O + s⁻¹ * (1 * (s * (1 * (X - O)) + s * G)) - M = X + G - M := by
        rw [show (1:ℝ) * (s * (1 * (X - O)) + s * G) = s * (X - O + G) by ring,
          inv_mul_cancel_left₀ hs']; ring
      rw [e, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
  · split_ifs with h
    · have h1 : M ≤ X := by nlinarith
      have e : O + s⁻¹ * (-1 * (s * (-1 * (X - O)) - s * G)) - M = X + G - M := by
        rw [show (-1:ℝ) * (s * (-1 * (X - O)) - s * G) = s * (X - O + G) by ring,
          inv_mul_cancel_left₀ hs']; ring
      rw [e, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
    · have h1 : X < M := by nlinarith
      have e : O + s⁻¹ * (-1 * (s * (-1 * (X - O)) + s * G)) - M = X - G - M := by
        rw [show (-1:ℝ) * (s * (-1 * (X - O)) + s * G) = s * (X - O - G) by ring,
          inv_mul_cancel_left₀ hs']; ring
      rw [e, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring

open Classical in
/-- If robot `a` is strictly extreme in coord 0 among the robots it sees (in an injective config),
then `a` is strictly extreme in coord 0 among ALL robots. -/
theorem PhaseTwo.extreme_of_view_extreme {n : ℕ} (c : Config n) (hc : Function.Injective c) (a : Fin n)
    (Fr : Frame) (hFr : AxF Fr) (lt : Fin n → Fin 6)
    (hext : strictExtremeView (oview .unlimited (opaqueSight n) Fr (fun j => (c j, lt j)) a)) :
    (∀ j, j ≠ a → c a 0 < c j 0) ∨ (∀ j, j ≠ a → c j 0 < c a 0) := by
  have hvis_lt : ∀ (s : ℝ), (s = 1 ∨ s = -1) →
      (∀ l, l ≠ a → SeesOpaque c a l → s * (c a 0 - c l 0) < 0) →
      ∀ j, j ≠ a → s * (c a 0 - c j 0) < 0 := by
    intro s _ hvis j hja
    obtain ⟨l, hla, hsee, hseg⟩ := near_visible c hc a j hja
    have hlne : c l ≠ c a := fun h => hla (hc h)
    obtain ⟨β, hβ, _, hcoord⟩ := seg_coord hseg hlne
    have h0 := hcoord 0
    have hv := hvis l hla hsee
    have : s * (c a 0 - c l 0) = β * (s * (c a 0 - c j 0)) := by rw [h0]; ring
    rw [this] at hv
    nlinarith
  have hmem_op : ∀ l, l ≠ a → SeesOpaque c a l →
      Fr.toLocal (c l) ∈ otherPositions (oview .unlimited (opaqueSight n) Fr (fun j => (c j, lt j)) a) := by
    intro l hla hsee
    refine Finset.mem_erase.2 ⟨fun h => hla (hc (toLocal_inj Fr h)), ?_⟩
    rw [mem_seen]
    exact Or.inr ⟨l, (mem_inSight_unlimited _ a l).2 ⟨hla, hsee⟩, rfl⟩
  rcases hext with h1 | h2
  · have hvis : ∀ l, l ≠ a → SeesOpaque c a l → Fr.R 0 0 * (c a 0 - c l 0) < 0 := by
      intro l hla hsee
      have := h1 (Fr.toLocal (c l)) (hmem_op l hla hsee)
      change (Fr.toLocal (c a)) 0 < (Fr.toLocal (c l)) 0 at this
      rw [loc0 hFr, loc0 hFr] at this
      nlinarith [Fr.scale_pos]
    have hall := hvis_lt (Fr.R 0 0) (axF_sign hFr) hvis
    rcases axF_sign hFr with hs | hs
    · exact Or.inl fun j hja => by have := hall j hja; rw [hs] at this; linarith
    · exact Or.inr fun j hja => by have := hall j hja; rw [hs] at this; linarith
  · have hvis : ∀ l, l ≠ a → SeesOpaque c a l → (-Fr.R 0 0) * (c a 0 - c l 0) < 0 := by
      intro l hla hsee
      have := h2 (Fr.toLocal (c l)) (hmem_op l hla hsee)
      change (Fr.toLocal (c l)) 0 < (Fr.toLocal (c a)) 0 at this
      rw [loc0 hFr, loc0 hFr] at this
      nlinarith [Fr.scale_pos]
    have hsgn : -Fr.R 0 0 = 1 ∨ -Fr.R 0 0 = -1 := by
      rcases axF_sign hFr with hs | hs <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
    have hall := hvis_lt (-Fr.R 0 0) hsgn hvis
    rcases axF_sign hFr with hs | hs
    · exact Or.inr fun j hja => by have := hall j hja; rw [hs] at this; linarith
    · exact Or.inl fun j hja => by have := hall j hja; rw [hs] at this; linarith

open Classical in
noncomputable def PhaseTwo.NoopPh {n : ℕ} (rule : Rule n) (g : GS n (Fin 6)) (i : Fin n) : Prop :=
  match g.ph i with
  | .idle => True
  | .moving y => y = g.pos i
  | .looked Fr _ cf =>
      let out := rule (oview .unlimited (opaqueSight n) Fr cf i)
      out.1 = g.lt i ∧ Fr.toGlobal out.2 = g.pos i

open Classical in
theorem PhaseTwo.pendingNoops_iff {n : ℕ} (rule : Rule n) (g : GS n (Fin 6)) :
    PendingNoops rule g ↔ ∀ i, NoopPh rule g i := Iff.rfl

open Classical in
/-- While a robot is `.moving y`, its phase stays `.moving y` until `.arrive i`. -/
theorem PhaseTwo.moving_until_arrive {n : ℕ} {rule : Rule n}
    {g : ℕ → GS n (Fin 6)} {fr : ℕ → Fin n → Frame} {tr : ℕ → Fin n → ℝ} {ev : ℕ → Ev n P}
    (hrun : OpaqueRun rule g fr tr ev) {i : Fin n} {y : P} {s : ℕ}
    (hph : (g s).ph i = .moving y) :
    ∃ t ≥ s, (g t).ph i = .moving y ∧ ev t = .arrive i ∧
      (g (t + 1)).pos i = y ∧ (g (t + 1)).ph i = .idle := by
  have hex : ∃ d, ev (s + d) = .arrive i := by
    obtain ⟨t', ht', hev, _⟩ := hrun.fair i s
    exact ⟨t' - s, by rwa [Nat.add_sub_cancel' ht']⟩
  set d := Nat.find hex
  have hd : ev (s + d) = .arrive i := Nat.find_spec hex
  have hmin : ∀ m < d, ev (s + m) ≠ .arrive i := fun m hm => Nat.find_min hex hm
  have hstay : ∀ m ≤ d, (g (s + m)).ph i = .moving y := by
    intro m hm
    induction m with
    | zero => simpa using hph
    | succ m ih =>
      have hne : ev (s + m) ≠ .arrive i := hmin m (by omega)
      have hpm := ih (by omega)
      rw [show s + (m + 1) = s + m + 1 by omega, hrun.step (s + m)]
      cases he : ev (s + m) with
      | idle => exact hpm
      | look j =>
        dsimp [gstep]
        cases hjp : (g (s + m)).ph j with
        | idle =>
          by_cases hji : j = i
          · subst hji; rw [hpm] at hjp; cases hjp
          · simp [Function.update_of_ne (Ne.symm hji), hpm]
        | _ => exact hpm
      | compute j =>
        dsimp [gstep]
        cases hjp : (g (s + m)).ph j with
        | looked _ _ _ =>
          by_cases hji : j = i
          · subst hji; rw [hpm] at hjp; cases hjp
          · simp [Function.update_of_ne (Ne.symm hji), hpm]
        | _ => exact hpm
      | progress j q =>
        dsimp [gstep]
        cases hjp : (g (s + m)).ph j with
        | moving _ => dsimp only; split_ifs <;> exact hpm
        | _ => exact hpm
      | arrive j =>
        dsimp [gstep]
        cases hjp : (g (s + m)).ph j with
        | moving _ =>
          by_cases hji : j = i
          · subst hji; exact absurd he hne
          · simp [Function.update_of_ne (Ne.symm hji), hpm]
        | _ => exact hpm
  have hpd := hstay d le_rfl
  refine ⟨s + d, Nat.le_add_right s d, hpd, hd, ?_, ?_⟩
  · rw [hrun.step (s + d), hd]; dsimp [gstep]; rw [hpd]; simp
  · rw [hrun.step (s + d), hd]; exact gstep_arrive_idle hpd

open Classical in
/-- From any time `T`, robot `i` eventually reaches `.idle`, then executes a fresh `.look i`
at some `l ≥ T` (with `(g l).ph i = .idle`) followed by `.compute i` at `c > l` on `cur (g l)`. -/
theorem PhaseTwo.fresh_look_compute {n : ℕ} {rule : Rule n}
    {g : ℕ → GS n (Fin 6)} {fr : ℕ → Fin n → Frame} {tr : ℕ → Fin n → ℝ} {ev : ℕ → Ev n P}
    (hrun : OpaqueRun rule g fr tr ev) (i : Fin n) (T : ℕ) :
    ∃ l c, T ≤ l ∧ l < c ∧ (g l).ph i = .idle ∧
      (g c).ph i = .looked (fr l i) (tr l i) (cur (g l)) ∧ ev c = .compute i := by
  obtain ⟨t₀, ht₀, hev₀, y₀, hph₀⟩ := hrun.fair i T
  have hidle : (g (t₀ + 1)).ph i = .idle := by rw [hrun.step t₀, hev₀]; exact gstep_arrive_idle hph₀
  have hex_look : ∃ d, ev (t₀ + 1 + d) = .look i := by
    obtain ⟨t₁, ht₁, _, y₁, hph₁⟩ := hrun.fair i (t₀ + 1)
    obtain ⟨d₁, hd₁⟩ := Nat.exists_eq_add_of_le ht₁
    obtain ⟨l, c, hge, _, hphc, _⟩ := look_then_compute hrun d₁ (t₀ + 1) hidle (hd₁ ▸ hph₁)
    -- Actually `look_then_compute` doesn't expose `ev l = .look i`, so let's find first d where ph ≠ idle!
    have hex_ne : ∃ d, (g (t₀ + 1 + d)).ph i ≠ .idle :=
      ⟨d₁, by rw [← hd₁, hph₁]; intro h; cases h⟩
    set d := Nat.find hex_ne
    have hd_pos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | hp
      · exfalso; apply Nat.find_spec hex_ne
        change (g (t₀ + 1 + d)).ph i = .idle
        rw [h0, Nat.add_zero]; exact hidle
      · exact hp
    have hprev : (g (t₀ + 1 + (d - 1))).ph i = .idle :=
      Classical.not_not.1 (Nat.find_min hex_ne (by omega))
    have hstep := gstep_ph_idle (vis := .unlimited) (sight := opaqueSight n) (mv := .rigid)
      (rule := rule) (fr := fr (t₀ + 1 + (d - 1))) (tr := tr (t₀ + 1 + (d - 1)))
      (e := ev (t₀ + 1 + (d - 1))) hprev
    rw [← hrun.step (t₀ + 1 + (d - 1)), show t₀ + 1 + (d - 1) + 1 = t₀ + 1 + d by omega] at hstep
    rcases hstep with h1 | ⟨h1, _⟩
    · exact absurd h1 (Nat.find_spec hex_ne)
    · exact ⟨d - 1, h1⟩
  set d := Nat.find hex_look
  have hdl : ev (t₀ + 1 + d) = .look i := Nat.find_spec hex_look
  have hstay_idle : ∀ m ≤ d, (g (t₀ + 1 + m)).ph i = .idle := by
    intro m hm
    induction m with
    | zero => simpa using hidle
    | succ m ih =>
      have hprev := ih (by omega)
      have hne : ev (t₀ + 1 + m) ≠ .look i := Nat.find_min hex_look (by omega)
      have hstep := gstep_ph_idle (vis := .unlimited) (sight := opaqueSight n) (mv := .rigid)
        (rule := rule) (fr := fr (t₀ + 1 + m)) (tr := tr (t₀ + 1 + m))
        (e := ev (t₀ + 1 + m)) hprev
      rw [← hrun.step (t₀ + 1 + m), show t₀ + 1 + m + 1 = t₀ + 1 + (m + 1) by omega] at hstep
      exact hstep.resolve_right fun h => hne h.1
  set l := t₀ + 1 + d
  have hph_l : (g l).ph i = .idle := hstay_idle d le_rfl
  have hph_l1 : (g (l + 1)).ph i = .looked (fr l i) (tr l i) (cur (g l)) := by
    rw [hrun.step l, hdl]; dsimp [gstep]; rw [hph_l]; simp
  obtain ⟨t₂, ht₂, _, y₂, hph₂⟩ := hrun.fair i (l + 1)
  obtain ⟨k₂, hk₂⟩ := Nat.exists_eq_add_of_le ht₂
  obtain ⟨c, hlc, _, hphc, hevc⟩ := compute_after hrun k₂ (l + 1) hph_l1 (hk₂ ▸ hph₂)
  exact ⟨l, c, by omega, by omega, hph_l, hphc, hevc⟩

open Classical in
/-- If robot `i` is `.idle` at `l` and `.looked Fr τ cf` at `c ≥ l`, then `Fr, cf` came from a `.look i` at some `l₁ ∈ [l, c)`. -/
theorem PhaseTwo.look_between_idle_looked {n : ℕ} {rule : Rule n}
    {g : ℕ → GS n (Fin 6)} {fr : ℕ → Fin n → Frame} {tr : ℕ → Fin n → ℝ} {ev : ℕ → Ev n P}
    (hrun : OpaqueRun rule g fr tr ev) {i : Fin n} {l : ℕ} (hidle : (g l).ph i = .idle) :
    ∀ m Fr τ cf, (g (l + m)).ph i = .looked Fr τ cf →
      ∃ l₁, l ≤ l₁ ∧ l₁ < l + m ∧ Fr = fr l₁ i ∧ cf = cur (g l₁) := by
  intro m
  induction m with
  | zero => intro Fr τ cf h; rw [Nat.add_zero, hidle] at h; cases h
  | succ m ih =>
    intro Fr τ cf h
    rw [show l + (m + 1) = l + m + 1 by omega, hrun.step (l + m)] at h
    cases he : ev (l + m) with
    | idle => rw [he] at h; obtain ⟨l₁, h1, h2, h3, h4⟩ := ih Fr τ cf h; exact ⟨l₁, h1, by omega, h3, h4⟩
    | look j =>
      rw [he] at h; dsimp [gstep] at h
      cases hjp : (g (l + m)).ph j with
      | idle =>
        rw [hjp] at h
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self] at h
          obtain ⟨rfl, rfl, rfl⟩ := GPh.looked.inj h
          exact ⟨l + m, by omega, by omega, rfl, rfl⟩
        · dsimp only at h; rw [Function.update_of_ne (Ne.symm hji)] at h
          obtain ⟨l₁, h1, h2, h3, h4⟩ := ih Fr τ cf h; exact ⟨l₁, h1, by omega, h3, h4⟩
      | _ => rw [hjp] at h; obtain ⟨l₁, h1, h2, h3, h4⟩ := ih Fr τ cf h; exact ⟨l₁, h1, by omega, h3, h4⟩
    | compute j =>
      rw [he] at h; dsimp [gstep] at h
      cases hjp : (g (l + m)).ph j with
      | looked _ _ _ =>
        rw [hjp] at h
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self] at h; cases h
        · dsimp only at h; rw [Function.update_of_ne (Ne.symm hji)] at h
          obtain ⟨l₁, h1, h2, h3, h4⟩ := ih Fr τ cf h; exact ⟨l₁, h1, by omega, h3, h4⟩
      | _ => rw [hjp] at h; obtain ⟨l₁, h1, h2, h3, h4⟩ := ih Fr τ cf h; exact ⟨l₁, h1, by omega, h3, h4⟩
    | progress j q =>
      rw [he] at h; dsimp [gstep] at h
      cases hjp : (g (l + m)).ph j with
      | moving _ =>
        rw [hjp] at h; dsimp only at h; split_ifs at h
        · obtain ⟨l₁, h1, h2, h3, h4⟩ := ih Fr τ cf h; exact ⟨l₁, h1, by omega, h3, h4⟩
        · obtain ⟨l₁, h1, h2, h3, h4⟩ := ih Fr τ cf h; exact ⟨l₁, h1, by omega, h3, h4⟩
      | _ => rw [hjp] at h; obtain ⟨l₁, h1, h2, h3, h4⟩ := ih Fr τ cf h; exact ⟨l₁, h1, by omega, h3, h4⟩
    | arrive j =>
      rw [he] at h; dsimp [gstep] at h
      cases hjp : (g (l + m)).ph j with
      | moving _ =>
        rw [hjp] at h
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self] at h; cases h
        · dsimp only at h; rw [Function.update_of_ne (Ne.symm hji)] at h
          obtain ⟨l₁, h1, h2, h3, h4⟩ := ih Fr τ cf h; exact ⟨l₁, h1, by omega, h3, h4⟩
      | _ => rw [hjp] at h; obtain ⟨l₁, h1, h2, h3, h4⟩ := ih Fr τ cf h; exact ⟨l₁, h1, by omega, h3, h4⟩

/-! Stage B: from a unique leftmost `off` robot with all lights `off` and `PendingNoops`,
every fair opaque run reaches `Leader` with `PendingNoops`. -/

open Classical in
noncomputable def PhaseTwo.paB {n : ℕ} (p : Config n) (w : Fin n) (x : P) : Config n :=
  Function.update p w x

open Classical in
noncomputable def PhaseTwo.snapB {n : ℕ} (p : Config n) (w : Fin n) (x : P) : OSnap n (Fin 6) :=
  fun j => (paB p w x j, off)

open Classical in
noncomputable def PhaseTwo.colB {n : ℕ} (p : Config n) (w b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => j ≠ w ∧ p j 1 = p b 1

open Classical in
noncomputable def PhaseTwo.gapB {n : ℕ} (p : Config n) (w b : Fin n) : ℝ := p b 1 - p w 1

open Classical in
noncomputable def PhaseTwo.midB {n : ℕ} (p : Config n) (w b : Fin n) : ℝ :=
  (∑ j ∈ colB p w b, p j 0) / ((colB p w b).card : ℝ)

open Classical in
noncomputable def PhaseTwo.DB {n : ℕ} (p : Config n) (w b : Fin n) (x : P) : ℝ := |x 0 - midB p w b|

open Classical in
noncomputable def PhaseTwo.ExtB {n : ℕ} (p : Config n) (w : Fin n) (x : P) : Prop :=
  (∀ j, j ≠ w → x 0 < p j 0) ∨ (∀ j, j ≠ w → p j 0 < x 0)

open Classical in
noncomputable def PhaseTwo.GoodB {n : ℕ} (rule : Rule n) (p : Config n) (w b : Fin n) (g : GS n (Fin 6)) : Prop :=
  (∀ j, j ≠ w → g.pos j = p j ∧ g.lt j = off ∧ NoopPh rule g j) ∧
  g.pos w 1 = p w 1 ∧
  g.lt w = off ∧
  match g.ph w with
  | .idle => True
  | .moving y => y 1 = p w 1 ∧ DB p w b (g.pos w) ≤ DB p w b y
  | .looked Fr _ cf => NoopPh rule g w ∨ (AxF Fr ∧ cf = snapB p w (g.pos w))

open Classical in
noncomputable def PhaseTwo.PhiB {n : ℕ} (p : Config n) (w b : Fin n) (g : GS n (Fin 6)) : ℝ :=
  match g.ph w with
  | .moving y => DB p w b y
  | _ => DB p w b (g.pos w)

open Classical in
theorem PhaseTwo.paB_inj {n : ℕ} (p : Config n) (w : Fin n) (hp : Function.Injective p)
    (hw : ∀ j, j ≠ w → p w 1 < p j 1) {x : P} (hx : x 1 = p w 1) :
    Function.Injective (paB p w x) := by
  intro i j hij
  by_cases hi : i = w <;> by_cases hj : j = w
  · exact hi.trans hj.symm
  · subst hi; simp only [paB, Function.update_self, Function.update_of_ne hj] at hij
    have := congrArg (fun q : P => q 1) hij; linarith [hw j hj]
  · subst hj; simp only [paB, Function.update_self, Function.update_of_ne hi] at hij
    have := congrArg (fun q : P => q 1) hij; linarith [hw i hi]
  · simp only [paB, Function.update_of_ne hi, Function.update_of_ne hj] at hij
    exact hp hij

open Classical in
theorem PhaseTwo.view_j_B {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    (p : Config n) (w : Fin n) (hp : Function.Injective p) (hw : ∀ j, j ≠ w → p w 1 < p j 1)
    {x : P} (hx : x 1 = p w 1) {Fr : Frame} (hFr : AxF Fr) {j : Fin n} (hj : j ≠ w) :
    runRule phaseTwo form F (oview .unlimited (opaqueSight n) Fr (snapB p w x) j) =
      (off, Fr.toLocal (p j)) := by
  set v := oview .unlimited (opaqueSight n) Fr (snapB p w x) j
  have hown : v.own = Fr.toLocal (p j) := by
    simp [v, oview, snapB, paB, Function.update_of_ne hj]
  have hlt : v.ownLight = some off := rfl
  have hall_off : ∀ q ∈ (show Finset (P × Fin 6) from v.othersLights), q.2 = off := by
    intro q hq
    rw [mem_othersLights] at hq
    rcases hq with rfl | ⟨k, _, rfl⟩ <;> rfl
  have hnl : ¬ hasColour v leader := by
    rintro ⟨q, hq, hc⟩; exact (by decide : off ≠ leader) ((hall_off q hq).symm.trans hc)
  have hnp2 : ¬ usePhaseTwo v := by
    rintro (⟨q, hq, hc⟩ | ⟨q₁, hq₁, _, _, hc, _, _, _⟩)
    · exact (by decide : off ≠ symmetry) ((hall_off q hq).symm.trans hc)
    · exact (by decide : off ≠ candidate) ((hall_off q₁ hq₁).symm.trans hc)
  have hinj := paB_inj p w hp hw hx
  obtain ⟨l, hlj, hsee, hseg⟩ := near_visible (paB p w x) hinj j w (Ne.symm hj)
  have hlne : paB p w x l ≠ paB p w x j := fun h => hlj (hinj h)
  obtain ⟨β, hβ, _, hcoord⟩ := seg_coord hseg hlne
  have h1 : paB p w x l 1 < p j 1 := by
    have hc1 := hcoord 1
    simp only [paB, Function.update_self, Function.update_of_ne hj] at hc1
    rw [hx] at hc1
    have hlt := hw j hj
    have hneg : β * (p w 1 - p j 1) < 0 := mul_neg_of_pos_of_neg hβ (sub_neg.2 hlt)
    change Function.update p w x l 1 < p j 1
    linarith
  have hql : (Fr.toLocal (paB p w x l), off) ∈ (show Finset (P × Fin 6) from v.othersLights) := by
    rw [mem_othersLights]
    exact Or.inr ⟨l, (mem_inSight_unlimited _ j l).2 ⟨hlj, hsee⟩, rfl⟩
  have hqseen : Fr.toLocal (paB p w x l) ∈ otherPositions v := by
    refine Finset.mem_erase.2 ⟨?_, ?_⟩
    · rw [hown]; intro heq
      exact hlne (by rw [paB, Function.update_of_ne hj]; exact toLocal_inj Fr heq)
    · rw [mem_seen]; exact Or.inr ⟨l, (mem_inSight_unlimited _ j l).2 ⟨hlj, hsee⟩, rfl⟩
  have hqlt : (Fr.toLocal (paB p w x l)) 1 < v.own 1 := by
    rw [hown, loc1_lt_iff hFr]; exact h1
  have hnd : v.ownLight ≠ some done := by rw [hlt]; decide
  rw [runRule_r0, dispatch_phaseOne phaseTwo form F hF v hnd hnl hnp2]
  have := phaseOne_stay_of_left_off (r0 v) hlt (Fr.toLocal (paB p w x l), off) hql hqseen hqlt rfl
  simpa [r0, hown] using this

open Classical in
theorem PhaseTwo.colB_vis {n : ℕ} (p : Config n) (w b : Fin n) (hw : ∀ j, j ≠ w → p w 1 < p j 1)
    (hb : b ≠ w) (hbm : ∀ k, k ≠ w → p b 1 ≤ p k 1) {x : P} (hx : x 1 = p w 1) {k : Fin n}
    (hk : k ∈ colB p w b) : SeesOpaque (paB p w x) w k := by
  intro l hlw hlk hmem
  obtain ⟨β, hβ0, hβ1, hcoord⟩ := openSeg_coord hmem
  have h1 := hcoord 1
  simp only [colB, Finset.mem_filter, Finset.mem_univ, true_and] at hk
  simp only [paB, Function.update_self, Function.update_of_ne hk.1, Function.update_of_ne hlw] at h1
  have hle := hbm l hlw
  have hlt := hw b hb
  nlinarith

open Classical in
theorem PhaseTwo.nrB_eq {n : ℕ} (p : Config n) (w b : Fin n) (hp : Function.Injective p)
    (hw : ∀ j, j ≠ w → p w 1 < p j 1) (hb : b ≠ w) (hbm : ∀ k, k ≠ w → p b 1 ≤ p k 1)
    {x : P} (hx : x 1 = p w 1) {Fr : Frame} (hFr : AxF Fr) :
    nearestRight (oview .unlimited (opaqueSight n) Fr (snapB p w x) w) =
      (colB p w b).image (fun k => Fr.toLocal (p k)) := by
  set v := oview .unlimited (opaqueSight n) Fr (snapB p w x) w
  have hown : v.own = Fr.toLocal x := by simp [v, oview, snapB, paB]
  ext q
  simp only [nearestRight, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨hqop, hqgt⟩, hqmin⟩
    have hqseen : q ∈ (show Finset P from v.seen) := (Finset.mem_erase.1 hqop).2
    have hqne : q ≠ v.own := (Finset.mem_erase.1 hqop).1
    rw [mem_seen] at hqseen
    rcases hqseen with rfl | ⟨k, hkin, rfl⟩
    · exact absurd rfl hqne
    · have hkw : k ≠ w := ((mem_inSight_unlimited _ w k).1 hkin).1
      have hbmem : Fr.toLocal (p b) ∈ otherPositions v ∧ v.own 1 < (Fr.toLocal (p b)) 1 := by
        refine ⟨Finset.mem_erase.2 ⟨?_, ?_⟩, ?_⟩
        · rw [hown]; intro heq
          have := congrArg (fun r : P => r 1) (toLocal_inj Fr heq)
          linarith [hw b hb]
        · rw [mem_seen]
          have hbc : b ∈ colB p w b := by simp [colB, hb]
          exact Or.inr ⟨b, (mem_inSight_unlimited _ w b).2 ⟨hb, colB_vis p w b hw hb hbm hx hbc⟩,
            by simp [snapB, paB, Function.update_of_ne hb]⟩
        · rw [hown, loc1_lt_iff hFr]; linarith [hw b hb]
      have hkle : (Fr.toLocal (paB p w x k)) 1 ≤ (Fr.toLocal (p b)) 1 := hqmin _ hbmem
      rw [loc1_le_iff hFr, paB, Function.update_of_ne hkw] at hkle
      have hkeq : p k 1 = p b 1 := le_antisymm hkle (hbm k hkw)
      exact ⟨k, by simp [colB, hkw, hkeq], by simp [snapB, paB, Function.update_of_ne hkw]⟩
  · rintro ⟨k, hk, rfl⟩
    have hk' := (Finset.mem_filter.1 hk).2
    have hkop : Fr.toLocal (p k) ∈ otherPositions v := by
      refine Finset.mem_erase.2 ⟨?_, ?_⟩
      · rw [hown]; intro heq
        have := congrArg (fun r : P => r 1) (toLocal_inj Fr heq)
        linarith [hw k hk'.1]
      · rw [mem_seen]
        exact Or.inr ⟨k, (mem_inSight_unlimited _ w k).2 ⟨hk'.1, colB_vis p w b hw hb hbm hx hk⟩,
          by simp [snapB, paB, Function.update_of_ne hk'.1]⟩
    refine ⟨⟨hkop, ?_⟩, ?_⟩
    · rw [hown, loc1_lt_iff hFr]; linarith [hw k hk'.1]
    · intro r hr
      have hrop := hr.1
      have hrseen := (Finset.mem_erase.1 hrop).2
      have hrne := (Finset.mem_erase.1 hrop).1
      rw [mem_seen] at hrseen
      rcases hrseen with rfl | ⟨m, hmin, rfl⟩
      · exact absurd rfl hrne
      · have hmw : m ≠ w := ((mem_inSight_unlimited _ w m).1 hmin).1
        simp only [snapB, paB, Function.update_of_ne hmw]
        rw [loc1_le_iff hFr, hk'.2]
        exact hbm m hmw

open Classical in
theorem PhaseTwo.view_w_B {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    (p : Config n) (w b : Fin n) (hp : Function.Injective p)
    (hw : ∀ j, j ≠ w → p w 1 < p j 1) (hb : b ≠ w) (hbm : ∀ k, k ≠ w → p b 1 ≤ p k 1)
    {x : P} (hx : x 1 = p w 1) {Fr : Frame} (hFr : AxF Fr) :
    let out := runRule phaseTwo form F (oview .unlimited (opaqueSight n) Fr (snapB p w x) w)
    (ExtB p w x → out = (leader, Fr.toLocal x)) ∧
    (¬ ExtB p w x → out.1 = off ∧ (Fr.toGlobal out.2) 1 = p w 1 ∧
      DB p w b (Fr.toGlobal out.2) = DB p w b x + gapB p w b) := by
  set v := oview .unlimited (opaqueSight n) Fr (snapB p w x) w
  have hown : v.own = Fr.toLocal x := by simp [v, oview, snapB, paB]
  have hlt : v.ownLight = some off := rfl
  have hall_off : ∀ q ∈ (show Finset (P × Fin 6) from v.othersLights), q.2 = off := by
    intro q hq
    rw [mem_othersLights] at hq
    rcases hq with rfl | ⟨k, _, rfl⟩ <;> rfl
  have hnl : ¬ hasColour v leader := by
    rintro ⟨q, hq, hc⟩; exact (by decide : off ≠ leader) ((hall_off q hq).symm.trans hc)
  have hnp2 : ¬ usePhaseTwo v := by
    rintro (⟨q, hq, hc⟩ | ⟨q₁, hq₁, _, _, hc, _, _, _⟩)
    · exact (by decide : off ≠ symmetry) ((hall_off q hq).symm.trans hc)
    · exact (by decide : off ≠ candidate) ((hall_off q₁ hq₁).symm.trans hc)
  have hall_right : ∀ q ∈ otherPositions v, v.own 1 < q 1 := by
    intro q hq
    have hqseen := (Finset.mem_erase.1 hq).2
    have hqne := (Finset.mem_erase.1 hq).1
    rw [mem_seen] at hqseen
    rcases hqseen with rfl | ⟨k, hkin, rfl⟩
    · exact absurd rfl hqne
    · have hkw : k ≠ w := ((mem_inSight_unlimited _ w k).1 hkin).1
      rw [hown, loc1_lt_iff hFr]
      simp only [snapB, paB, Function.update_of_ne hkw]
      linarith [hw k hkw]
  have hnd : v.ownLight ≠ some done := by rw [hlt]; decide
  have hrule : runRule phaseTwo form F v = becomeLeader (r0 v) := by
    rw [runRule_r0, dispatch_phaseOne phaseTwo form F hF v hnd hnl hnp2]
    unfold phaseOne
    have hc : (∀ p ∈ otherPositions (r0 v), (r0 v).own 1 < p 1) ∧
        ∀ q ∈ (show Finset (P × Fin 6) from (r0 v).othersLights), q.2 = off :=
      ⟨hall_right, hall_off⟩
    simp only [r0, hlt, Option.getD_some, ↓reduceIte]
    exact if_pos hc
  have hext_iff : strictExtremeView (r0 v) ↔ ExtB p w x := by
    constructor
    · intro h
      have := extreme_of_view_extreme (paB p w x) (paB_inj p w hp hw hx) w Fr hFr (fun _ => off) h
      rcases this with h1 | h2
      · exact Or.inl fun j hj => by simpa [paB, Function.update_of_ne hj] using h1 j hj
      · exact Or.inr fun j hj => by simpa [paB, Function.update_of_ne hj] using h2 j hj
    · intro h
      have hmem : ∀ q ∈ otherPositions v, ∃ k, k ≠ w ∧ q = Fr.toLocal (p k) := by
        intro q hq
        have hqseen := (Finset.mem_erase.1 hq).2
        have hqne := (Finset.mem_erase.1 hq).1
        rw [mem_seen] at hqseen
        rcases hqseen with rfl | ⟨k, hkin, rfl⟩
        · exact absurd rfl hqne
        · have hkw : k ≠ w := ((mem_inSight_unlimited _ w k).1 hkin).1
          exact ⟨k, hkw, by simp [snapB, paB, Function.update_of_ne hkw]⟩
      have hown0 : (r0 v).own = Fr.toLocal x := hown
      rcases axF_sign hFr with hs | hs
      · rcases h with h1 | h2
        · left; intro q hq; obtain ⟨k, hkw, rfl⟩ := hmem q hq
          rw [hown0, loc0 hFr, loc0 hFr, hs]; nlinarith [Fr.scale_pos, h1 k hkw]
        · right; intro q hq; obtain ⟨k, hkw, rfl⟩ := hmem q hq
          rw [hown0, loc0 hFr, loc0 hFr, hs]; nlinarith [Fr.scale_pos, h2 k hkw]
      · rcases h with h1 | h2
        · right; intro q hq; obtain ⟨k, hkw, rfl⟩ := hmem q hq
          rw [hown0, loc0 hFr, loc0 hFr, hs]; nlinarith [Fr.scale_pos, h1 k hkw]
        · left; intro q hq; obtain ⟨k, hkw, rfl⟩ := hmem q hq
          rw [hown0, loc0 hFr, loc0 hFr, hs]; nlinarith [Fr.scale_pos, h2 k hkw]
  constructor
  · intro hext
    rw [hrule]; unfold becomeLeader
    have hs : (∀ p ∈ otherPositions (r0 v), (r0 v).own 0 < p 0) ∨
        (∀ p ∈ otherPositions (r0 v), p 0 < (r0 v).own 0) := hext_iff.2 hext
    rw [if_pos hs]; simp [r0, hown]
  · intro hnext
    rw [hrule]; unfold becomeLeader
    have hns : ¬ ((∀ p ∈ otherPositions (r0 v), (r0 v).own 0 < p 0) ∨
        (∀ p ∈ otherPositions (r0 v), p 0 < (r0 v).own 0)) := fun h => hnext (hext_iff.1 h)
    rw [if_neg hns]
    have hnr : nearestRight (r0 v) = (colB p w b).image (fun k => Fr.toLocal (p k)) :=
      nrB_eq p w b hp hw hb hbm hx hFr
    have hcol_ne : (colB p w b).Nonempty := ⟨b, by simp [colB, hb]⟩
    have hnr_ne : (nearestRight (r0 v)).Nonempty := by rw [hnr]; exact hcol_ne.image _
    have hinj_img : Set.InjOn (fun k => Fr.toLocal (p k)) (colB p w b) :=
      fun _ _ _ _ h => hp (toLocal_inj Fr h)
    have hcard : (nearestRight (r0 v)).card = (colB p w b).card := by
      rw [hnr, Finset.card_image_of_injOn hinj_img]
    have hcard_pos : (0 : ℝ) < ((colB p w b).card : ℝ) := Nat.cast_pos.2 hcol_ne.card_pos
    have hcentre : (∑ q ∈ nearestRight (r0 v), q 0) / ((nearestRight (r0 v)).card : ℝ) =
        Fr.scale * (Fr.R 0 0 * (midB p w b - Fr.origin 0)) := by
      rw [hnr, Finset.sum_image hinj_img, Finset.card_image_of_injOn hinj_img]
      have hsum : ∑ k ∈ colB p w b, (Fr.toLocal (p k)) 0 =
          Fr.scale * (Fr.R 0 0 * ((∑ k ∈ colB p w b, p k 0) -
            ((colB p w b).card : ℝ) * Fr.origin 0)) := by
        simp_rw [loc0 hFr]
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [hsum, midB]; field_simp [hcard_pos.ne']
    have hgap : rightGap (r0 v) = Fr.scale * gapB p w b := by
      unfold rightGap
      rw [dif_pos hnr_ne]
      have hinf : (nearestRight (r0 v)).inf' hnr_ne (fun q => q 1) = Fr.toLocal (p b) 1 := by
        apply le_antisymm
        · exact Finset.inf'_le _ (by rw [hnr]; exact Finset.mem_image_of_mem _ (by simp [colB, hb]))
        · rw [Finset.le_inf'_iff]; intro q hq
          rw [hnr, Finset.mem_image] at hq
          obtain ⟨k, hk, rfl⟩ := hq
          rw [loc1 hFr, loc1 hFr, (Finset.mem_filter.1 hk).2.2]
      rw [hinf, show (r0 v).own = Fr.toLocal x from hown, loc1 hFr, loc1 hFr, hx, gapB]
      ring
    refine ⟨rfl, ?_, ?_⟩
    · dsimp only
      rw [glob1 hFr]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show (r0 v).own = Fr.toLocal x from hown, loc1 hFr, inv_mul_cancel_left₀ Fr.scale_pos.ne']
      linarith
    · dsimp only
      rw [DB, glob0 hFr]
      simp only [Matrix.cons_val_zero]
      rw [hcentre, hgap, show (r0 v).own = Fr.toLocal x from hown, loc0 hFr]
      exact arith_bl (Fr.R 0 0) Fr.scale (gapB p w b) (x 0) (midB p w b) (Fr.origin 0)
        (axF_sign hFr) Fr.scale_pos (sub_pos.2 (hw b hb))

open Classical in
theorem PhaseTwo.DB_seg_le {n : ℕ} (p : Config n) (w b : Fin n) {x y q : P}
    (hq : q ∈ segment ℝ x y) (hxy : DB p w b x ≤ DB p w b y) :
    DB p w b q ≤ DB p w b y := by
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hq
  have h0 : ((α • x + β • y) : P) 0 - midB p w b =
      α * (x 0 - midB p w b) + β * (y 0 - midB p w b) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linear_combination (midB p w b) * hab
  rw [DB, h0]
  calc |α * (x 0 - midB p w b) + β * (y 0 - midB p w b)|
      ≤ |α * (x 0 - midB p w b)| + |β * (y 0 - midB p w b)| := abs_add_le _ _
    _ = α * DB p w b x + β * DB p w b y := by
        rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ, DB, DB]
    _ ≤ α * DB p w b y + β * DB p w b y := by nlinarith
    _ = DB p w b y := by linear_combination (DB p w b y) * hab

open Classical in
theorem PhaseTwo.cur_eq_snapB {n : ℕ} {rule : Rule n} {p : Config n} {w b : Fin n} {g : GS n (Fin 6)}
    (hg : GoodB rule p w b g) : cur g = snapB p w (g.pos w) := by
  funext j
  by_cases hj : j = w
  · subst hj; simp [cur, snapB, paB, hg.2.2.1]
  · simp [cur, snapB, paB, Function.update_of_ne hj, (hg.1 j hj).1, (hg.1 j hj).2.1]

open Classical in
theorem PhaseTwo.step_good_B {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    (p : Config n) (w b : Fin n) (hp : Function.Injective p)
    (hw : ∀ j, j ≠ w → p w 1 < p j 1) (hb : b ≠ w) (hbm : ∀ k, k ≠ w → p b 1 ≤ p k 1)
    {g : GS n (Fin 6)} (hg : GoodB (runRule phaseTwo form F) p w b g)
    (fr : Fin n → Frame) (hfr : ∀ j, AxF (fr j)) (tr : Fin n → ℝ) (e : Ev n P)
    (hnl : (gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwo form F) g fr tr e).lt w ≠ leader) :
    GoodB (runRule phaseTwo form F) p w b
      (gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwo form F) g fr tr e) ∧
    PhiB p w b g ≤ PhiB p w b
      (gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwo form F) g fr tr e) ∧
    (∀ Fr τ, e = .compute w → g.ph w = .looked Fr τ (snapB p w (g.pos w)) → AxF Fr →
      PhiB p w b (gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwo form F) g fr tr e) =
        PhiB p w b g + gapB p w b) := by
  cases e with
  | idle =>
    exact ⟨hg, le_rfl, fun _ _ h => by cases h⟩
  | look i =>
    dsimp [gstep]
    cases hpi : g.ph i with
    | idle =>
      by_cases hiw : i = w
      · subst hiw
        refine ⟨⟨fun j hj => ?_, hg.2.1, hg.2.2.1, ?_⟩, ?_, fun _ _ h => by cases h⟩
        · have hjg := hg.1 j hj
          refine ⟨hjg.1, hjg.2.1, ?_⟩
          simpa [NoopPh, Function.update_of_ne hj] using hjg.2.2
        · simp only [Function.update_self]
          exact Or.inr ⟨hfr i, cur_eq_snapB hg⟩
        · simp [PhiB, hpi, Function.update_self]
      · refine ⟨⟨fun j hj => ?_, hg.2.1, hg.2.2.1, ?_⟩, ?_, fun _ _ h => by cases h⟩
        · by_cases hji : j = i
          · subst hji
            refine ⟨(hg.1 j hj).1, (hg.1 j hj).2.1, ?_⟩
            simp only [NoopPh, Function.update_self, cur_eq_snapB hg, (hg.1 j hj).1, (hg.1 j hj).2.1]
            rw [view_j_B phaseTwo form F hF p w hp hw hg.2.1 (hfr j) hj]
            exact ⟨rfl, (fr j).toGlobal_toLocal _⟩
          · have hjg := hg.1 j hj
            refine ⟨hjg.1, hjg.2.1, ?_⟩
            simpa [NoopPh, Function.update_of_ne hji] using hjg.2.2
        · have hwg := hg.2.2.2
          simp only [Function.update_of_ne (Ne.symm hiw)]
          cases hpw : g.ph w with
          | idle => trivial
          | moving y => simpa [hpw] using hwg
          | looked Fr τ cf => simpa [hpw, NoopPh, Function.update_of_ne (Ne.symm hiw)] using hwg
        · simp [PhiB, Function.update_of_ne (Ne.symm hiw)]
    | looked _ _ _ => exact ⟨hg, le_rfl, fun _ _ h => by cases h⟩
    | moving _ => exact ⟨hg, le_rfl, fun _ _ h => by cases h⟩
  | compute i =>
    dsimp [gstep] at hnl ⊢
    cases hpi : g.ph i with
    | idle => exact ⟨hg, le_rfl, fun _ _ he h => by cases he; rw [hpi] at h; cases h⟩
    | moving _ => exact ⟨hg, le_rfl, fun _ _ he h => by cases he; rw [hpi] at h; cases h⟩
    | looked Fr τ cf =>
      by_cases hiw : i = w
      · subst hiw
        have hwg := hg.2.2.2
        rw [hpi] at hwg hnl
        simp only [Function.update_self] at hnl
        rcases hwg with hnoop | ⟨hFr, hcf⟩
        · have hno : (runRule phaseTwo form F (oview .unlimited (opaqueSight n) Fr cf i)).1 = off ∧
              Fr.toGlobal (runRule phaseTwo form F (oview .unlimited (opaqueSight n) Fr cf i)).2 = g.pos i := by
            simpa [NoopPh, hpi, hg.2.2.1] using hnoop
          refine ⟨⟨fun j hj => ?_, hg.2.1, ?_, ?_⟩, ?_, ?_⟩
          · have hjg := hg.1 j hj
            refine ⟨hjg.1, by simp [Function.update_of_ne hj, hjg.2.1], ?_⟩
            simpa [NoopPh, Function.update_of_ne hj] using hjg.2.2
          · simp [Function.update_self, hno.1]
          · simp only [Function.update_self, moveTo, hno.2]
            exact ⟨hg.2.1, le_rfl⟩
          · simp [PhiB, hpi, Function.update_self, moveTo, hno.2]
          · intro Fr' τ' _ hinj hFr'
            rw [hpi] at hinj
            obtain ⟨rfl, rfl, rfl⟩ := GPh.looked.inj hinj
            have hv := view_w_B phaseTwo form F hF p i b hp hw hb hbm hg.2.1 hFr'
            by_cases hext : ExtB p i (g.pos i)
            · have := hv.1 hext; rw [this] at hnl; exact absurd rfl hnl
            · have h2 := hv.2 hext
              simp only [PhiB, hpi, Function.update_self, moveTo]
              exact h2.2.2
        · subst hcf
          have hv := view_w_B phaseTwo form F hF p i b hp hw hb hbm hg.2.1 hFr
          have hnext : ¬ ExtB p i (g.pos i) := by
            intro hext; have := hv.1 hext; rw [this] at hnl; exact absurd rfl hnl
          have h2 := hv.2 hnext
          have hgap_pos : 0 < gapB p i b := sub_pos.2 (hw b hb)
          refine ⟨⟨fun j hj => ?_, hg.2.1, ?_, ?_⟩, ?_, ?_⟩
          · have hjg := hg.1 j hj
            refine ⟨hjg.1, by simp [Function.update_of_ne hj, hjg.2.1], ?_⟩
            simpa [NoopPh, Function.update_of_ne hj] using hjg.2.2
          · simp [Function.update_self, h2.1]
          · simp only [Function.update_self, moveTo]
            exact ⟨h2.2.1, by linarith [h2.2.2]⟩
          · simp only [PhiB, hpi, Function.update_self, moveTo]; linarith [h2.2.2]
          · intro Fr' τ' _ hinj _
            rw [hpi] at hinj
            obtain ⟨rfl, rfl, _⟩ := GPh.looked.inj hinj
            simp only [PhiB, hpi, Function.update_self, moveTo]; exact h2.2.2
      · have hig := hg.1 i hiw
        have hno : (runRule phaseTwo form F (oview .unlimited (opaqueSight n) Fr cf i)).1 = off ∧
            Fr.toGlobal (runRule phaseTwo form F (oview .unlimited (opaqueSight n) Fr cf i)).2 = p i := by
          simpa [NoopPh, hpi, hig.1, hig.2.1] using hig.2.2
        refine ⟨⟨fun j hj => ?_, hg.2.1, by simp [Function.update_of_ne (Ne.symm hiw), hg.2.2.1], ?_⟩,
          by simp [PhiB, Function.update_of_ne (Ne.symm hiw)], fun _ _ h => by cases h; exact absurd rfl hiw⟩
        · by_cases hji : j = i
          · subst hji
            refine ⟨hig.1, by simp [Function.update_self, hno.1], ?_⟩
            simp [NoopPh, Function.update_self, moveTo, hno.2, hig.1]
          · have hjg := hg.1 j hj
            refine ⟨hjg.1, by simp [Function.update_of_ne hji, hjg.2.1], ?_⟩
            simpa [NoopPh, Function.update_of_ne hji] using hjg.2.2
        · have hwg := hg.2.2.2
          simp only [Function.update_of_ne (Ne.symm hiw)]
          cases hpw : g.ph w with
          | idle => trivial
          | moving y => simpa [hpw] using hwg
          | looked Fr' τ' cf' => simpa [hpw, NoopPh, Function.update_of_ne (Ne.symm hiw)] using hwg
  | progress i q =>
    dsimp [gstep]
    cases hpi : g.ph i with
    | idle => exact ⟨hg, le_rfl, fun _ _ h => by cases h⟩
    | looked _ _ _ => exact ⟨hg, le_rfl, fun _ _ h => by cases h⟩
    | moving y =>
      dsimp only
      split_ifs with hq
      · by_cases hiw : i = w
        · subst hiw
          have hwg := hg.2.2.2; rw [hpi] at hwg
          have hq1 : q 1 = p i 1 := by
            obtain ⟨α, β, _, _, hab, rfl⟩ := hq
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hg.2.1, hwg.1]
            linear_combination (p i 1) * hab
          refine ⟨⟨fun j hj => ?_, by simp [Function.update_self, hq1], hg.2.2.1, ?_⟩,
            by simp [PhiB, hpi], fun _ _ h => by cases h⟩
          · have hjg := hg.1 j hj
            refine ⟨by simp [Function.update_of_ne hj, hjg.1], hjg.2.1, ?_⟩
            simpa [NoopPh, Function.update_of_ne hj] using hjg.2.2
          · rw [hpi]; simp only [Function.update_self]
            exact ⟨hwg.1, DB_seg_le p i b hq hwg.2⟩
        · have hig := hg.1 i hiw
          have hy : y = p i := by simpa [NoopPh, hpi, hig.1] using hig.2.2
          subst hy; rw [hig.1, segment_same, Set.mem_singleton_iff] at hq; subst hq
          have hupd : Function.update g.pos i (p i) = g.pos := by
            rw [← hig.1]; exact Function.update_eq_self i g.pos
          simp only [hupd]
          exact ⟨hg, le_rfl, fun _ _ h => by cases h⟩
      · exact ⟨hg, le_rfl, fun _ _ h => by cases h⟩
  | arrive i =>
    dsimp [gstep]
    cases hpi : g.ph i with
    | idle => exact ⟨hg, le_rfl, fun _ _ h => by cases h⟩
    | looked _ _ _ => exact ⟨hg, le_rfl, fun _ _ h => by cases h⟩
    | moving y =>
      by_cases hiw : i = w
      · subst hiw
        have hwg := hg.2.2.2; rw [hpi] at hwg
        refine ⟨⟨fun j hj => ?_, by simp [Function.update_self, hwg.1], hg.2.2.1,
            by simp [Function.update_self]⟩,
          by simp [PhiB, hpi, Function.update_self], fun _ _ h => by cases h⟩
        have hjg := hg.1 j hj
        refine ⟨by simp [Function.update_of_ne hj, hjg.1], hjg.2.1, ?_⟩
        simpa [NoopPh, Function.update_of_ne hj] using hjg.2.2
      · have hig := hg.1 i hiw
        have hy : y = p i := by simpa [NoopPh, hpi, hig.1] using hig.2.2
        subst hy
        have hupd : Function.update g.pos i (p i) = g.pos := by
          rw [← hig.1]; exact Function.update_eq_self i g.pos
        refine ⟨⟨fun j hj => ?_, by simp [hupd, hg.2.1], hg.2.2.1, ?_⟩,
          by simp [PhiB, hupd, Function.update_of_ne (Ne.symm hiw)], fun _ _ h => by cases h⟩
        · by_cases hji : j = i
          · subst hji; exact ⟨by simp [hupd, hig.1], hig.2.1, by simp [NoopPh, Function.update_self]⟩
          · have hjg := hg.1 j hj
            refine ⟨by simp [hupd, hjg.1], hjg.2.1, ?_⟩
            simpa [NoopPh, hupd, Function.update_of_ne hji] using hjg.2.2
        · have hwg := hg.2.2.2
          simp only [hupd, Function.update_of_ne (Ne.symm hiw)]
          cases hpw : g.ph w with
          | idle => trivial
          | moving z => simpa [hpw] using hwg
          | looked Fr' τ' cf' => simpa [hpw, NoopPh, Function.update_of_ne (Ne.symm hiw)] using hwg

open Classical in
theorem PhaseTwo.step_leader_B {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    (p : Config n) (w b : Fin n) (hp : Function.Injective p)
    (hw : ∀ j, j ≠ w → p w 1 < p j 1) (hb : b ≠ w) (hbm : ∀ k, k ≠ w → p b 1 ≤ p k 1)
    {g : GS n (Fin 6)} (hg : GoodB (runRule phaseTwo form F) p w b g)
    (fr : Fin n → Frame) (tr : Fin n → ℝ) (e : Ev n P)
    (hl : (gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwo form F) g fr tr e).lt w = leader) :
    Leader (gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwo form F) g fr tr e) ∧
    PendingNoops (runRule phaseTwo form F)
      (gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwo form F) g fr tr e) := by
  have hne : off ≠ leader := by decide
  cases e with
  | idle => exact absurd (hg.2.2.1.symm.trans hl) hne
  | look i =>
    dsimp [gstep] at hl
    cases hpi : g.ph i <;> rw [hpi] at hl <;> exact absurd (hg.2.2.1.symm.trans hl) hne
  | progress i q =>
    dsimp [gstep] at hl
    cases hpi : g.ph i with
    | moving y => rw [hpi] at hl; dsimp only at hl; split_ifs at hl <;> exact absurd (hg.2.2.1.symm.trans hl) hne
    | _ => rw [hpi] at hl; exact absurd (hg.2.2.1.symm.trans hl) hne
  | arrive i =>
    dsimp [gstep] at hl
    cases hpi : g.ph i <;> rw [hpi] at hl <;> exact absurd (hg.2.2.1.symm.trans hl) hne
  | compute i =>
    dsimp [gstep] at hl ⊢
    cases hpi : g.ph i with
    | idle => rw [hpi] at hl; exact absurd (hg.2.2.1.symm.trans hl) hne
    | moving _ => rw [hpi] at hl; exact absurd (hg.2.2.1.symm.trans hl) hne
    | looked Fr τ cf =>
      rw [hpi] at hl
      by_cases hiw : i = w
      · subst hiw
        have hwg := hg.2.2.2; rw [hpi] at hwg
        simp only [Function.update_self] at hl
        rcases hwg with hnoop | ⟨hFr, hcf⟩
        · have hno : (runRule phaseTwo form F (oview .unlimited (opaqueSight n) Fr cf i)).1 = off ∧
              Fr.toGlobal (runRule phaseTwo form F (oview .unlimited (opaqueSight n) Fr cf i)).2 = g.pos i := by
            simpa [NoopPh, hpi, hg.2.2.1] using hnoop
          exact absurd (hno.1.symm.trans hl) hne
        · subst hcf
          have hv := view_w_B phaseTwo form F hF p i b hp hw hb hbm hg.2.1 hFr
          have hext : ExtB p i (g.pos i) := by
            by_contra hnext
            exact hne ((hv.2 hnext).1.symm.trans hl)
          have hout := hv.1 hext
          have hpos_eq : g.pos = paB p i (g.pos i) := by
            funext j; by_cases hj : j = i
            · subst hj; simp [paB]
            · simp [paB, Function.update_of_ne hj, (hg.1 j hj).1]
          refine ⟨⟨hpos_eq ▸ paB_inj p i hp hw hg.2.1, i, by simp [Function.update_self, hl], ?_, ?_⟩, ?_⟩
          · intro j hj
            refine ⟨by rw [(hg.1 j hj).1, hg.2.1]; exact hw j hj,
              by simp [Function.update_of_ne hj, (hg.1 j hj).2.1]⟩
          · rcases hext with h1 | h2
            · left; intro j hj; rw [(hg.1 j hj).1]; exact h1 j hj
            · right; intro j hj; rw [(hg.1 j hj).1]; exact h2 j hj
          · intro j
            by_cases hji : j = i
            · subst hji; simp [Function.update_self, moveTo, hout, Fr.toGlobal_toLocal]
            · have hjg := hg.1 j hji
              have := hjg.2.2
              cases hpg : g.ph j <;> simp only [Function.update_of_ne hji, hpg] <;>
                simpa [NoopPh, hpg] using this
      · dsimp only at hl
        rw [Function.update_of_ne (Ne.symm hiw)] at hl
        exact absurd (hg.2.2.1.symm.trans hl) hne

open Classical in
theorem PhaseTwo.extreme_of_far_B {n : ℕ} (p : Config n) (w b : Fin n) {x : P}
    (h : ∑ j, |p j 0 - midB p w b| < DB p w b x) : ExtB p w x := by
  rw [DB] at h
  have hle : ∀ j, |p j 0 - midB p w b| < |x 0 - midB p w b| := fun j =>
    lt_of_le_of_lt (Finset.single_le_sum (f := fun k => |p k 0 - midB p w b|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)) h
  rcases le_or_gt (midB p w b) (x 0) with hxm | hxm
  · right; intro j _
    have h1 := lt_of_le_of_lt (le_abs_self (p j 0 - midB p w b)) (hle j)
    rw [abs_of_nonneg (sub_nonneg.2 hxm)] at h1; linarith
  · left; intro j _
    have h1 := lt_of_le_of_lt (neg_le_abs (p j 0 - midB p w b)) (hle j)
    rw [abs_of_neg (sub_neg.2 hxm)] at h1; linarith

open Classical in
theorem PhaseTwo.uniqueLeftmost_to_leader {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P)
    (hF : 2 < F.card) (hcard : F.card = n)
    {g : ℕ → GS n (Fin 6)} {fr : ℕ → Fin n → Frame} {tr : ℕ → Fin n → ℝ} {ev : ℕ → Ev n P}
    (hrun : OpaqueRun (runRule phaseTwo form F) g fr tr ev) (hax : OneAxis fr)
    {t₁ : ℕ} (hinj : Function.Injective (g t₁).pos)
    (w : Fin n) (hw : ∀ j, j ≠ w → (g t₁).pos w 1 < (g t₁).pos j 1)
    (hoff : ∀ j, (g t₁).lt j = off) (hnoop : PendingNoops (runRule phaseTwo form F) (g t₁)) :
    ∃ t ≥ t₁, Leader (g t) ∧ PendingNoops (runRule phaseTwo form F) (g t) := by
  set p := (g t₁).pos
  have hne : (Finset.univ.erase w).Nonempty := by
    apply Finset.card_pos.1
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨b, hbmem, hbmin⟩ := (Finset.univ.erase w).exists_min_image (fun k => p k 1) hne
  have hb : b ≠ w := Finset.ne_of_mem_erase hbmem
  have hbm : ∀ k, k ≠ w → p b 1 ≤ p k 1 := fun k hk =>
    hbmin k (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩)
  have hgap : 0 < gapB p w b := sub_pos.2 (hw b hb)
  have hG0 : GoodB (runRule phaseTwo form F) p w b (g t₁) := by
    refine ⟨fun j hj => ⟨rfl, hoff j, hnoop j⟩, rfl, hoff w, ?_⟩
    have hnw := hnoop w
    cases hpw : (g t₁).ph w with
    | idle => trivial
    | moving y =>
      have hy : y = p w := by simpa [hpw] using hnw
      exact ⟨by rw [hy], by rw [hy]⟩
    | looked Fr τ cf => exact Or.inl (by simpa [NoopPh, hpw] using hnw)
  by_contra hL'
  have hL : ∀ t ≥ t₁, ¬ (Leader (g t) ∧ PendingNoops (runRule phaseTwo form F) (g t)) :=
    fun t ht h => hL' ⟨t, ht, h⟩
  have hnl : ∀ k, GoodB (runRule phaseTwo form F) p w b (g (t₁ + k)) → (g (t₁ + k + 1)).lt w ≠ leader := by
    intro k hk hl
    apply hL (t₁ + k + 1) (by omega)
    rw [hrun.step (t₁ + k)] at hl ⊢
    exact step_leader_B phaseTwo form F hF p w b hinj hw hb hbm hk (fr (t₁ + k)) (tr (t₁ + k)) (ev (t₁ + k)) hl
  have hG : ∀ k, GoodB (runRule phaseTwo form F) p w b (g (t₁ + k)) := by
    intro k
    induction k with
    | zero => simpa using hG0
    | succ k ih =>
      have := hnl k ih
      rw [show t₁ + (k + 1) = t₁ + k + 1 by omega]
      rw [hrun.step (t₁ + k)] at this ⊢
      exact (step_good_B phaseTwo form F hF p w b hinj hw hb hbm ih (fr (t₁ + k)) (hax (t₁ + k))
        (tr (t₁ + k)) (ev (t₁ + k)) this).1
  have hS : ∀ k, PhiB p w b (g (t₁ + k)) ≤ PhiB p w b (g (t₁ + k + 1)) ∧
      ∀ Fr τ, ev (t₁ + k) = .compute w → (g (t₁ + k)).ph w = .looked Fr τ (snapB p w ((g (t₁ + k)).pos w)) →
        AxF Fr → PhiB p w b (g (t₁ + k + 1)) = PhiB p w b (g (t₁ + k)) + gapB p w b := by
    intro k
    have := hnl k (hG k)
    rw [hrun.step (t₁ + k)] at this ⊢
    exact (step_good_B phaseTwo form F hF p w b hinj hw hb hbm (hG k) (fr (t₁ + k)) (hax (t₁ + k))
      (tr (t₁ + k)) (ev (t₁ + k)) this).2
  have hmono : ∀ t s, t₁ ≤ t → t ≤ s → PhiB p w b (g t) ≤ PhiB p w b (g s) := by
    intro t s ht hts
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts
    clear hts
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show t₁ ≤ t + d by omega)
      have := (hS k).1
      rw [← hk] at this
      exact le_trans ih (by simpa [Nat.add_assoc] using this)
  have hnostale_step : ∀ k, (∀ Fr τ cf, (g (t₁ + k)).ph w = .looked Fr τ cf →
      AxF Fr ∧ cf = snapB p w ((g (t₁ + k)).pos w)) →
      ∀ Fr τ cf, (g (t₁ + k + 1)).ph w = .looked Fr τ cf →
      AxF Fr ∧ cf = snapB p w ((g (t₁ + k + 1)).pos w) := by
    intro k hk Fr τ cf hph
    rw [hrun.step (t₁ + k)] at hph ⊢
    cases he : ev (t₁ + k) with
    | idle => rw [he] at hph; exact hk Fr τ cf hph
    | look i =>
      rw [he] at hph; dsimp [gstep] at hph ⊢
      cases hpi : (g (t₁ + k)).ph i with
      | idle =>
        rw [hpi] at hph
        by_cases hiw : i = w
        · subst hiw; simp only [Function.update_self] at hph
          obtain ⟨rfl, rfl, rfl⟩ := GPh.looked.inj hph
          exact ⟨hax (t₁ + k) i, cur_eq_snapB (hG k)⟩
        · dsimp only at hph; rw [Function.update_of_ne (Ne.symm hiw)] at hph
          exact hk Fr τ cf hph
      | looked _ _ _ => rw [hpi] at hph; exact hk Fr τ cf hph
      | moving _ => rw [hpi] at hph; exact hk Fr τ cf hph
    | compute i =>
      rw [he] at hph; dsimp [gstep] at hph ⊢
      cases hpi : (g (t₁ + k)).ph i with
      | looked _ _ _ =>
        rw [hpi] at hph
        by_cases hiw : i = w
        · subst hiw; simp only [Function.update_self] at hph; cases hph
        · dsimp only at hph; rw [Function.update_of_ne (Ne.symm hiw)] at hph
          exact hk Fr τ cf hph
      | idle => rw [hpi] at hph; exact hk Fr τ cf hph
      | moving _ => rw [hpi] at hph; exact hk Fr τ cf hph
    | progress i q =>
      rw [he] at hph; dsimp [gstep] at hph ⊢
      cases hpi : (g (t₁ + k)).ph i with
      | moving y =>
        rw [hpi] at hph; dsimp only at hph ⊢
        split_ifs at hph ⊢ with hq
        · by_cases hiw : i = w
          · subst hiw; rw [hpi] at hph; cases hph
          · simp only [Function.update_of_ne (Ne.symm hiw)]
            exact hk Fr τ cf hph
        · exact hk Fr τ cf hph
      | idle => rw [hpi] at hph; exact hk Fr τ cf hph
      | looked _ _ _ => rw [hpi] at hph; exact hk Fr τ cf hph
    | arrive i =>
      rw [he] at hph; dsimp [gstep] at hph ⊢
      cases hpi : (g (t₁ + k)).ph i with
      | moving y =>
        rw [hpi] at hph
        by_cases hiw : i = w
        · subst hiw; simp only [Function.update_self] at hph; cases hph
        · dsimp only at hph; rw [Function.update_of_ne (Ne.symm hiw)] at hph
          simp only [Function.update_of_ne (Ne.symm hiw)]
          exact hk Fr τ cf hph
      | idle => rw [hpi] at hph; exact hk Fr τ cf hph
      | looked _ _ _ => rw [hpi] at hph; exact hk Fr τ cf hph
  obtain ⟨t₂, ht₂, hev₂, y₂, hph₂⟩ := hrun.fair w t₁
  have hidle₂ : (g (t₂ + 1)).ph w = .idle := by
    rw [hrun.step t₂, hev₂]; exact gstep_arrive_idle hph₂
  have hnostale : ∀ t, t₂ + 1 ≤ t → ∀ Fr τ cf, (g t).ph w = .looked Fr τ cf →
      AxF Fr ∧ cf = snapB p w ((g t).pos w) := by
    intro t ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    clear ht
    induction d with
    | zero => intro Fr τ cf h; rw [Nat.add_zero, hidle₂] at h; cases h
    | succ d ih =>
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show t₁ ≤ t₂ + 1 + d by omega)
      have := hnostale_step k (by rw [← hk]; exact ih)
      simpa [← hk, Nat.add_assoc] using this
  have hjump : ∀ T, t₂ + 1 ≤ T → ∃ t ≥ T, PhiB p w b (g T) + gapB p w b ≤ PhiB p w b (g t) := by
    intro T hT
    obtain ⟨l, c, hTl, hlc, hph, hev⟩ := activity hrun w T
    have ⟨hFr, hcf⟩ := hnostale c (by omega) _ _ _ hph
    obtain ⟨kc, hkc⟩ := Nat.exists_eq_add_of_le (show t₁ ≤ c by omega)
    refine ⟨c + 1, by omega, ?_⟩
    have hstep := (hS kc).2 (fr l w) (tr l w) (hkc ▸ hev) (by rw [← hkc, hph, hcf]) hFr
    rw [← hkc] at hstep
    linarith [hmono T c (by omega) (by omega)]
  have hunb : ∀ K : ℕ, ∃ t ≥ t₂ + 1, PhiB p w b (g (t₂ + 1)) + K * gapB p w b ≤ PhiB p w b (g t) := by
    intro K
    induction K with
    | zero => exact ⟨t₂ + 1, le_rfl, by simp⟩
    | succ K ih =>
      obtain ⟨t, ht, hphi⟩ := ih
      obtain ⟨t', ht', hphi'⟩ := hjump t ht
      exact ⟨t', le_trans ht ht', by push_cast; linarith⟩
  obtain ⟨K, hK⟩ := exists_nat_gt ((∑ j, |p j 0 - midB p w b|) / gapB p w b)
  have hKg : (∑ j, |p j 0 - midB p w b|) < K * gapB p w b := by rwa [div_lt_iff₀ hgap] at hK
  obtain ⟨t, ht, hphi⟩ := hunb K
  have h00 : 0 ≤ PhiB p w b (g (t₂ + 1)) := by
    unfold PhiB; cases (g (t₂ + 1)).ph w <;> exact abs_nonneg _
  obtain ⟨l, c, htl, hlc, hph, hev⟩ := activity hrun w t
  have ⟨hFr, hcf⟩ := hnostale c (by omega) _ _ _ hph
  have hfar : (∑ j, |p j 0 - midB p w b|) < DB p w b ((g c).pos w) := by
    have hphic : PhiB p w b (g c) = DB p w b ((g c).pos w) := by simp [PhiB, hph]
    linarith [hmono t c (by omega) (by omega)]
  have hext := extreme_of_far_B p w b hfar
  obtain ⟨kc, hkc⟩ := Nat.exists_eq_add_of_le (show t₁ ≤ c by omega)
  have hlead : (g (c + 1)).lt w = leader := by
    rw [light_after hrun hph hev, hcf]
    exact congrArg Prod.fst ((view_w_B phaseTwo form F hF p w b hinj hw hb hbm (hkc ▸ (hG kc).2.1) hFr).1 hext)
  exact hnl kc (hG kc) (by rw [← hkc]; exact hlead)


/-! ### 5. Stage A: Candidate Reset (Strict Separation `w.1 < r.1` → Unique Leftmost `off` → Leader) -/


open Classical in
/-- Once `w` and `r` are strictly separated (`g.pos w 1 < g.pos r 1`), with `w` at `≤ x`,
`r` at `≤ (x + x') / 2`, all `j ∈ C₀` fixed at `≥ x'` with light `off`, and `r ∉ openSegment w j`
for all `j ∈ L'`, no robot in `C₀` moves, `w` turns `off`, `r` turns `off`, and `w` becomes Leader. -/
noncomputable def PhaseTwo.SafeSep {n : ℕ} (p₀ : Config n) (w r : Fin n) (x x' : ℝ) (g : GS n (Fin 6)) : Prop :=
  g.pos w 1 < g.pos r 1 ∧
  g.pos w 1 ≤ x ∧
  x ≤ g.pos r 1 ∧
  g.pos r 1 ≤ (x + x') / 2 ∧
  (∀ j, j ≠ w → j ≠ r → g.pos j = p₀ j ∧ g.lt j = off) ∧
  (∀ j, j ≠ w → j ≠ r → p₀ j 1 = x' → g.pos r ∉ openSegment ℝ (g.pos w) (p₀ j)) ∧
  (g.lt w = candidate ∨ g.lt w = off) ∧
  (g.lt r = candidate ∨ g.lt r = off) ∧
  (g.lt r = off → g.lt w = off)

open Classical in
theorem PhaseTwo.safeSep_inj {n : ℕ} {p₀ : Config n} {w r : Fin n} {x x' : ℝ} {g : GS n (Fin 6)}
    (hp₀ : Function.Injective p₀) (hx' : x < x') (hC₀ : ∀ j, j ≠ w → j ≠ r → x' ≤ p₀ j 1)
    (hs : SafeSep p₀ w r x x' g) : Function.Injective g.pos := by
  obtain ⟨hwr, hwx, hxr, hrx', hC, _, _, _, _⟩ := hs
  have h1 : ∀ k, k ≠ w → k ≠ r → g.pos r 1 < g.pos k 1 := fun k hkw hkr => by
    rw [(hC k hkw hkr).1]; linarith [hC₀ k hkw hkr]
  intro i j hij
  have heq1 : g.pos i 1 = g.pos j 1 := congrArg (fun q : P => q 1) hij
  by_cases hiw : i = w
  · subst hiw
    by_cases hjw : j = i
    · exact hjw.symm
    · by_cases hjr : j = r
      · subst hjr; linarith
      · linarith [h1 j hjw hjr]
  · by_cases hir : i = r
    · subst hir
      by_cases hjw : j = w
      · subst hjw; linarith
      · by_cases hjr : j = i
        · exact hjr.symm
        · linarith [h1 j hjw hjr]
    · by_cases hjw : j = w
      · subst hjw; linarith [h1 i hiw hir]
      · by_cases hjr : j = r
        · subst hjr; linarith [h1 i hiw hir]
        · rw [(hC i hiw hir).1, (hC j hjw hjr).1] at hij; exact hp₀ hij

open Classical in
theorem PhaseTwo.safeSep_no_leader_no_p2 {n : ℕ} {p₀ : Config n} {w r : Fin n} {x x' : ℝ}
    {g : GS n (Fin 6)} (hs : SafeSep p₀ w r x x' g) (Fr : Frame) (hFr : AxF Fr) (i : Fin n) :
    ¬ hasColour (oview .unlimited (opaqueSight n) Fr (cur g) i) leader ∧
    ¬ usePhaseTwo (oview .unlimited (opaqueSight n) Fr (cur g) i) := by
  obtain ⟨hwr, _, _, _, hC, _, hlw, hlr, _⟩ := hs
  have hlt_cases : ∀ k, g.lt k = candidate ∨ g.lt k = off := by
    intro k
    by_cases hkw : k = w
    · subst hkw; exact hlw
    · by_cases hkr : k = r
      · subst hkr; exact hlr
      · exact Or.inr (hC k hkw hkr).2
  have hlt_mem : ∀ q ∈ (show Finset (P × Fin 6) from (oview .unlimited (opaqueSight n) Fr (cur g) i).othersLights),
      ∃ k, q = (Fr.toLocal (g.pos k), g.lt k) := by
    intro q hq
    rw [mem_othersLights] at hq
    rcases hq with rfl | ⟨k, _, rfl⟩
    · exact ⟨i, rfl⟩
    · exact ⟨k, rfl⟩
  constructor
  · rintro ⟨q, hq, hql⟩
    obtain ⟨k, rfl⟩ := hlt_mem q hq
    dsimp only at hql
    rcases hlt_cases k with hc | hc <;> rw [hc] at hql <;> exact absurd hql (by decide)
  · rintro (⟨q, hq, hqs⟩ | ⟨q₁, hq₁, q₂, hq₂, hc₁, hc₂, hne, heq1⟩)
    · obtain ⟨k, rfl⟩ := hlt_mem q hq
      dsimp only at hqs
      rcases hlt_cases k with hc | hc <;> rw [hc] at hqs <;> exact absurd hqs (by decide)
    · obtain ⟨k₁, rfl⟩ := hlt_mem q₁ hq₁
      obtain ⟨k₂, rfl⟩ := hlt_mem q₂ hq₂
      have hk1 : k₁ = w ∨ k₁ = r := by
        by_contra h
        have h1 : k₁ ≠ w := fun e => h (Or.inl e)
        have h2 : k₁ ≠ r := fun e => h (Or.inr e)
        exact (by decide : off ≠ candidate) ((hC k₁ h1 h2).2.symm.trans hc₁)
      have hk2 : k₂ = w ∨ k₂ = r := by
        by_contra h
        have h1 : k₂ ≠ w := fun e => h (Or.inl e)
        have h2 : k₂ ≠ r := fun e => h (Or.inr e)
        exact (by decide : off ≠ candidate) ((hC k₂ h1 h2).2.symm.trans hc₂)
      have h1 : g.pos k₁ 1 = g.pos k₂ 1 := (loc1_eq_iff hFr).1 heq1
      rcases hk1 with rfl | rfl <;> rcases hk2 with rfl | rfl
      · exact hne rfl
      · linarith
      · linarith
      · exact hne rfl

open Classical in
theorem PhaseTwo.safeSep_sees_wr {n : ℕ} {p₀ : Config n} {w r : Fin n} {x x' : ℝ} {g : GS n (Fin 6)}
    (hx' : x < x') (hC₀ : ∀ j, j ≠ w → j ≠ r → x' ≤ p₀ j 1)
    (hs : SafeSep p₀ w r x x' g) :
    SeesOpaque g.pos w r ∧ SeesOpaque g.pos r w := by
  obtain ⟨hwr, hwx, hxr, hrx', hC, _, _, _, _⟩ := hs
  have h1 : SeesOpaque g.pos w r := by
    intro l hlw hlr hmem
    obtain ⟨β, hβ0, hβ1, hcoord⟩ := openSeg_coord hmem
    have hc1 := hcoord 1
    rw [(hC l hlw hlr).1] at hc1
    have := hC₀ l hlw hlr
    nlinarith
  exact ⟨h1, seesOpaque_symm h1⟩

open Classical in
theorem PhaseTwo.safeSep_view_C0 {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    {p₀ : Config n} {w r : Fin n} {x x' : ℝ} {g : GS n (Fin 6)}
    (hp₀ : Function.Injective p₀) (hx' : x < x') (hC₀ : ∀ j, j ≠ w → j ≠ r → x' ≤ p₀ j 1)
    (hL'_ne : ∃ u, u ≠ w ∧ u ≠ r ∧ p₀ u 1 = x')
    (hs : SafeSep p₀ w r x x' g) {Fr : Frame} (hFr : AxF Fr)
    {j : Fin n} (hjw : j ≠ w) (hjr : j ≠ r) :
    runRule phaseTwo form F (oview .unlimited (opaqueSight n) Fr (cur g) j) =
      (off, Fr.toLocal (p₀ j)) := by
  set v := oview .unlimited (opaqueSight n) Fr (cur g) j
  have hposj : g.pos j = p₀ j := (hs.2.2.2.2.1 j hjw hjr).1
  have hltj : g.lt j = off := (hs.2.2.2.2.1 j hjw hjr).2
  have hown : v.own = Fr.toLocal (p₀ j) := by simp [v, oview, cur, hposj]
  have hownlt : v.ownLight = some off := by simp [v, oview, cur, hltj]
  have ⟨hnl, hnp2⟩ := safeSep_no_leader_no_p2 hs Fr hFr j
  have hnd : v.ownLight ≠ some done := by rw [hownlt]; decide
  rw [runRule_r0, dispatch_phaseOne phaseTwo form F hF v hnd hnl hnp2]
  have hinj := safeSep_inj hp₀ hx' hC₀ hs
  obtain ⟨hwr, hwx, hxr, hrx', hC, hnoseg, _, _, _⟩ := hs
  rcases eq_or_lt_of_le (hC₀ j hjw hjr) with hjeq | hjgt
  · -- j ∈ L' (p₀ j 1 = x'): j sees BOTH w and r strictly to its left!
    have hsee_w : SeesOpaque g.pos j w := by
      intro l hlj hlw hmem
      by_cases hlr : l = r
      · subst hlr; exact hnoseg j hjw hjr hjeq.symm (by rwa [← hposj, openSegment_symm])
      · obtain ⟨β, hβ0, hβ1, hcoord⟩ := openSeg_coord hmem
        have hc1 := hcoord 1
        rw [(hC l hlw hlr).1, hposj] at hc1
        have := hC₀ l hlw hlr
        nlinarith
    have hsee_r : SeesOpaque g.pos j r := by
      intro l hlj hlr hmem
      obtain ⟨β, hβ0, hβ1, hcoord⟩ := openSeg_coord hmem
      have hc1 := hcoord 1
      rw [hposj] at hc1
      by_cases hlw : l = w
      · subst hlw; nlinarith
      · rw [(hC l hlw hlr).1] at hc1
        have := hC₀ l hlw hlr
        nlinarith
    have hmem_w : (Fr.toLocal (g.pos w), g.lt w) ∈ (show Finset (P × Fin 6) from v.othersLights) := by
      rw [mem_othersLights]; exact Or.inr ⟨w, (mem_inSight_unlimited _ j w).2 ⟨Ne.symm hjw, hsee_w⟩, rfl⟩
    have hmem_r : (Fr.toLocal (g.pos r), g.lt r) ∈ (show Finset (P × Fin 6) from v.othersLights) := by
      rw [mem_othersLights]; exact Or.inr ⟨r, (mem_inSight_unlimited _ j r).2 ⟨Ne.symm hjr, hsee_r⟩, rfl⟩
    have hseen_w : Fr.toLocal (g.pos w) ∈ otherPositions v := by
      refine Finset.mem_erase.2 ⟨?_, ?_⟩
      · rw [hown]; intro heq; exact hjw (hinj (by rw [hposj]; exact (toLocal_inj Fr heq).symm))
      · rw [mem_seen]; exact Or.inr ⟨w, (mem_inSight_unlimited _ j w).2 ⟨Ne.symm hjw, hsee_w⟩, rfl⟩
    have hlt_w : (Fr.toLocal (g.pos w)) 1 < v.own 1 := by
      rw [hown, loc1_lt_iff hFr]; linarith
    have hlt_r : (Fr.toLocal (g.pos r)) 1 < v.own 1 := by
      rw [hown, loc1_lt_iff hFr]; linarith
    have hne_wr : (Fr.toLocal (g.pos w), g.lt w) ≠ (Fr.toLocal (g.pos r), g.lt r) := by
      intro h; have := congrArg (fun p : P => p 1) (toLocal_inj Fr (Prod.mk.inj h).1); linarith
    have := phaseOne_stay_of_two_left (r0 v) hownlt _ _ hmem_w hmem_r hseen_w hlt_w hlt_r hne_wr
    simpa [r0, hown] using this
  · -- p₀ j 1 > x': j sees an off robot strictly to its left on the segment to u ∈ L'!
    obtain ⟨u, huw, hur, hu1⟩ := hL'_ne
    have huj : u ≠ j := fun h => by subst h; linarith
    obtain ⟨l, hlj, hsee, hseg⟩ := near_visible g.pos hinj j u huj
    have hlne : g.pos l ≠ g.pos j := fun h => hlj (hinj h)
    obtain ⟨β, hβ, hβ1, hcoord⟩ := seg_coord hseg hlne
    have hc1 := hcoord 1
    rw [hposj, (hC u huw hur).1, hu1] at hc1
    have hgl1 : x' ≤ g.pos l 1 := by nlinarith
    have hgl_lt : g.pos l 1 < p₀ j 1 := by nlinarith
    have hlw : l ≠ w := fun h => by subst h; linarith
    have hlr : l ≠ r := fun h => by subst h; linarith
    have hmem_l : (Fr.toLocal (g.pos l), off) ∈ (show Finset (P × Fin 6) from v.othersLights) := by
      rw [mem_othersLights]
      exact Or.inr ⟨l, (mem_inSight_unlimited _ j l).2 ⟨hlj, hsee⟩, by simp [cur, (hC l hlw hlr).2]⟩
    have hseen_l : Fr.toLocal (g.pos l) ∈ otherPositions v := by
      refine Finset.mem_erase.2 ⟨?_, ?_⟩
      · rw [hown]; intro heq; exact hlne (by rw [hposj]; exact toLocal_inj Fr heq)
      · rw [mem_seen]; exact Or.inr ⟨l, (mem_inSight_unlimited _ j l).2 ⟨hlj, hsee⟩, rfl⟩
    have hlt_l : (Fr.toLocal (g.pos l)) 1 < v.own 1 := by
      rw [hown, loc1_lt_iff hFr]; exact hgl_lt
    have := phaseOne_stay_of_left_off (r0 v) hownlt _ hmem_l hseen_l hlt_l rfl
    simpa [r0, hown] using this

open Classical in
theorem PhaseTwo.safeSep_view_w {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    {p₀ : Config n} {w r : Fin n} {x x' : ℝ} {g : GS n (Fin 6)}
    (hp₀ : Function.Injective p₀) (hx' : x < x') (hC₀ : ∀ j, j ≠ w → j ≠ r → x' ≤ p₀ j 1)
    (hs : SafeSep p₀ w r x x' g) {Fr : Frame} (hFr : AxF Fr) (hr_cand : g.lt r = candidate) :
    runRule phaseTwo form F (oview .unlimited (opaqueSight n) Fr (cur g) w) =
      (off, Fr.toLocal (g.pos w)) := by
  set v := oview .unlimited (opaqueSight n) Fr (cur g) w
  have hown : v.own = Fr.toLocal (g.pos w) := by simp [v, oview, cur]
  have ⟨hnl, hnp2⟩ := safeSep_no_leader_no_p2 hs Fr hFr w
  have hsee_r : SeesOpaque g.pos w r := (safeSep_sees_wr hx' hC₀ hs).1
  obtain ⟨hwr, hwx, hxr, hrx', hC, _, hlw, _, _⟩ := hs
  have hwr_ne : w ≠ r := fun h => by subst h; linarith
  have hmem_r : (Fr.toLocal (g.pos r), candidate) ∈ (show Finset (P × Fin 6) from v.othersLights) := by
    rw [mem_othersLights]
    exact Or.inr ⟨r, (mem_inSight_unlimited _ w r).2 ⟨Ne.symm hwr_ne, hsee_r⟩, by simp [cur, hr_cand]⟩
  have hnd : v.ownLight ≠ some done := by
    simp only [v, oview, cur]; rcases hlw with hc | hc <;> rw [hc] <;> decide
  rw [runRule_r0, dispatch_phaseOne phaseTwo form F hF v hnd hnl hnp2]
  rcases hlw with hwc | hwo
  · -- w has light candidate: sees r with candidate and w.1 < r.1, so turns off!
    unfold phaseOne
    have hltw : (r0 v).ownLight = some candidate := by simp [r0, v, oview, cur, hwc]
    have hex : ∃ q ∈ (show Finset (P × Fin 6) from (r0 v).othersLights),
        (q.2 = candidate ∧ (r0 v).own 1 < q.1 1) ∨ (q.2 = off ∧ q.1 1 < (r0 v).own 1) :=
      ⟨(Fr.toLocal (g.pos r), candidate), hmem_r, Or.inl ⟨rfl, by rw [show (r0 v).own = Fr.toLocal (g.pos w) from hown, loc1_lt_iff hFr]; exact hwr⟩⟩
    have hc1 : candidate ≠ off := by decide
    have hc2 : candidate ≠ terminal := by decide
    simp only [hltw, Option.getD_some, hc1, hc2, ↓reduceIte, hex]
    exact Prod.ext rfl hown
  · -- w has light off: unique leftmost, sees candidate r, so phaseOne_waitForReset!
    have hltw : (r0 v).ownLight = some off := by simp [r0, v, oview, cur, hwo]
    have hright : ∀ q ∈ otherPositions (r0 v), (r0 v).own 1 < q 1 := by
      intro q hq
      have hqseen : q ∈ (show Finset P from v.seen) := (Finset.mem_erase.1 hq).2
      have hqne := (Finset.mem_erase.1 hq).1
      rw [mem_seen] at hqseen
      rcases hqseen with rfl | ⟨k, hkin, rfl⟩
      · exact absurd rfl hqne
      · have hkw : k ≠ w := ((mem_inSight_unlimited _ w k).1 hkin).1
        rw [show (r0 v).own = Fr.toLocal (g.pos w) from hown, loc1_lt_iff hFr]
        by_cases hkr : k = r
        · subst hkr; exact hwr
        · dsimp only [cur]; rw [(hC k hkw hkr).1]; linarith [hC₀ k hkw hkr]
    have hnoLeft : ∀ q ∈ (show Finset (P × Fin 6) from (r0 v).othersLights), (r0 v).own 1 ≤ q.1 1 := by
      intro q hq
      change q ∈ (show Finset (P × Fin 6) from v.othersLights) at hq
      rw [mem_othersLights] at hq
      rcases hq with rfl | ⟨k, hkin, rfl⟩
      · exact le_rfl
      · have hkw : k ≠ w := ((mem_inSight_unlimited _ w k).1 hkin).1
        rw [show (r0 v).own = Fr.toLocal (g.pos w) from hown, loc1_le_iff hFr]
        by_cases hkr : k = r
        · subst hkr; exact hwr.le
        · dsimp only [cur]; rw [(hC k hkw hkr).1]; linarith [hC₀ k hkw hkr]
    have hcand : hasColour (r0 v) candidate := ⟨_, hmem_r, rfl⟩
    rw [phaseOne_waitForReset (r0 v) hltw hright hnoLeft hcand]
    exact Prod.ext rfl hown

open Classical in
theorem PhaseTwo.safeSep_view_r {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    {p₀ : Config n} {w r : Fin n} {x x' : ℝ} {g : GS n (Fin 6)}
    (hx' : x < x') (hC₀ : ∀ j, j ≠ w → j ≠ r → x' ≤ p₀ j 1)
    (hs : SafeSep p₀ w r x x' g) {Fr : Frame} (hFr : AxF Fr) (hr_cand : g.lt r = candidate) :
    runRule phaseTwo form F (oview .unlimited (opaqueSight n) Fr (cur g) r) =
      (if g.lt w = off then off else candidate, Fr.toLocal (g.pos r)) := by
  set v := oview .unlimited (opaqueSight n) Fr (cur g) r
  have hown : v.own = Fr.toLocal (g.pos r) := by simp [v, oview, cur]
  have ⟨hnl, hnp2⟩ := safeSep_no_leader_no_p2 hs Fr hFr r
  have hsee_w : SeesOpaque g.pos r w := (safeSep_sees_wr hx' hC₀ hs).2
  obtain ⟨hwr, hwx, hxr, hrx', hC, _, hlw, _, _⟩ := hs
  have hwr_ne : w ≠ r := fun h => by subst h; linarith
  have hnd : v.ownLight ≠ some done := by
    have : v.ownLight = some candidate := by simp [v, oview, cur, hr_cand]
    rw [this]; decide
  rw [runRule_r0, dispatch_phaseOne phaseTwo form F hF v hnd hnl hnp2]
  unfold phaseOne
  have hltr : (r0 v).ownLight = some candidate := by simp [r0, v, oview, cur, hr_cand]
  have hc1 : candidate ≠ off := by decide
  have hc2 : candidate ≠ terminal := by decide
  simp only [hltr, Option.getD_some, hc1, hc2, ↓reduceIte]
  by_cases hwo : g.lt w = off
  · rw [if_pos hwo]
    have hex : ∃ q ∈ (show Finset (P × Fin 6) from (r0 v).othersLights),
        (q.2 = candidate ∧ (r0 v).own 1 < q.1 1) ∨ (q.2 = off ∧ q.1 1 < (r0 v).own 1) := by
      refine ⟨(Fr.toLocal (g.pos w), off), ?_, Or.inr ⟨rfl, ?_⟩⟩
      · change _ ∈ (show Finset (P × Fin 6) from v.othersLights)
        rw [mem_othersLights]
        exact Or.inr ⟨w, (mem_inSight_unlimited _ r w).2 ⟨hwr_ne, hsee_w⟩, by simp [cur, hwo]⟩
      · rw [show (r0 v).own = Fr.toLocal (g.pos r) from hown, loc1_lt_iff hFr]; exact hwr
    rw [if_pos hex]
    exact Prod.ext rfl hown
  · rw [if_neg hwo]
    have hwc : g.lt w = candidate := hlw.resolve_right hwo
    have hnex : ¬ ∃ q ∈ (show Finset (P × Fin 6) from (r0 v).othersLights),
        (q.2 = candidate ∧ (r0 v).own 1 < q.1 1) ∨ (q.2 = off ∧ q.1 1 < (r0 v).own 1) := by
      rintro ⟨q, hq, ⟨hqc, hqgt⟩ | ⟨hqo, hqlt⟩⟩
      · change q ∈ (show Finset (P × Fin 6) from v.othersLights) at hq
        rw [mem_othersLights] at hq
        rcases hq with rfl | ⟨k, hkin, rfl⟩
        · exact lt_irrefl _ hqgt
        · have hkr : k ≠ r := ((mem_inSight_unlimited _ r k).1 hkin).1
          by_cases hkw : k = w
          · subst hkw; dsimp only [cur] at hqgt
            rw [show (r0 v).own = Fr.toLocal (g.pos r) from hown, loc1_lt_iff hFr] at hqgt
            linarith
          · exact (by decide : off ≠ candidate) ((hC k hkw hkr).2.symm.trans hqc)
      · change q ∈ (show Finset (P × Fin 6) from v.othersLights) at hq
        rw [mem_othersLights] at hq
        rcases hq with rfl | ⟨k, hkin, rfl⟩
        · exact lt_irrefl _ hqlt
        · have hkr : k ≠ r := ((mem_inSight_unlimited _ r k).1 hkin).1
          by_cases hkw : k = w
          · subst hkw; exact (by decide : candidate ≠ off) (hwc.symm.trans hqo)
          · dsimp only [cur] at hqlt
            rw [show (r0 v).own = Fr.toLocal (g.pos r) from hown, loc1_lt_iff hFr, (hC k hkw hkr).1] at hqlt
            linarith [hC₀ k hkw hkr]
    rw [if_neg hnex]; unfold stay
    simp only [hltr, Option.getD_some]
    exact Prod.ext rfl hown

open Classical in
noncomputable def PhaseTwo.AwayFrom (u v v' : ℝ) : Prop :=
  (u < v ∧ v ≤ v') ∨ (v < u ∧ v' ≤ v) ∨ v' = v

open Classical in
noncomputable def PhaseTwo.ExtremeR {n : ℕ} (p₀ : Config n) (w r : Fin n) (pw pr : P) : Prop :=
  ((∀ j, j ≠ w → j ≠ r → pr 0 < p₀ j 0) ∧ pr 0 < pw 0) ∨
  ((∀ j, j ≠ w → j ≠ r → p₀ j 0 < pr 0) ∧ pw 0 < pr 0)

open Classical in
noncomputable def PhaseTwo.LeftSafe {n : ℕ} (p₀ : Config n) (w r : Fin n) (x x' : ℝ) (pw pr : P) : Prop :=
  pr 1 = x ∧ pw 1 < x ∧ pw 0 ≠ pr 0 ∧
  ∀ j, j ≠ w → j ≠ r → p₀ j 1 = x' →
    ((pw 0 < pr 0 ∧ pr 0 < p₀ j 0) ∨ (p₀ j 0 < pr 0 ∧ pr 0 < pw 0)) →
    (x - pw 1) * |p₀ j 0 - pr 0| < (x' - x) * |pr 0 - pw 0|

open Classical in
noncomputable def PhaseTwo.SafePair {n : ℕ} (p₀ : Config n) (w r : Fin n) (x x' : ℝ) (pw pr : P) : Prop :=
  pw 1 < pr 1 ∧ pw 1 ≤ x ∧ x ≤ pr 1 ∧ pr 1 ≤ (x + x') / 2 ∧
  (ExtremeR p₀ w r pw pr ∨ LeftSafe p₀ w r x x' pw pr)

open Classical in
theorem PhaseTwo.safePair_not_openSeg {n : ℕ} {p₀ : Config n} {w r : Fin n} {x x' : ℝ} {pw pr : P}
    (hx' : x < x') (hsp : SafePair p₀ w r x x' pw pr)
    {j : Fin n} (hjw : j ≠ w) (hjr : j ≠ r) (hj1 : p₀ j 1 = x') :
    pr ∉ openSegment ℝ pw (p₀ j) := by
  intro hmem
  obtain ⟨β, hβ0, hβ1, hcoord⟩ := openSeg_coord hmem
  have hc0 := hcoord 0
  have hc1 := hcoord 1
  rcases hsp.2.2.2.2 with hext | hls
  · rcases hext with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := h1 j hjw hjr; nlinarith
    · have := h1 j hjw hjr; nlinarith
  · obtain ⟨hr1, hw1, hne0, hbound⟩ := hls
    rw [hr1, hj1] at hc1
    have hβ_eq : β * (x' - pw 1) = x - pw 1 := by linarith
    have h1β_eq : (1 - β) * (x' - pw 1) = x' - x := by linarith
    rcases lt_trichotomy (pw 0) (p₀ j 0) with hlt | heq | hgt
    · have h1 : pw 0 < pr 0 := by nlinarith
      have h2 : pr 0 < p₀ j 0 := by nlinarith
      have hb := hbound j hjw hjr hj1 (Or.inl ⟨h1, h2⟩)
      rw [abs_of_pos (sub_pos.2 h2), abs_of_pos (sub_pos.2 h1)] at hb
      have hcross : (x - pw 1) * (p₀ j 0 - pr 0) = (x' - x) * (pr 0 - pw 0) := by
        have hpr : pr 0 - pw 0 = β * (p₀ j 0 - pw 0) := by linarith
        have hjp : p₀ j 0 - pr 0 = (1 - β) * (p₀ j 0 - pw 0) := by linarith
        rw [hpr, hjp, ← hβ_eq, ← h1β_eq]; ring
      linarith
    · rw [heq] at hc0; exact hne0 (by linarith)
    · have h1 : p₀ j 0 < pr 0 := by nlinarith
      have h2 : pr 0 < pw 0 := by nlinarith
      have hb := hbound j hjw hjr hj1 (Or.inr ⟨h1, h2⟩)
      rw [abs_of_neg (sub_neg.2 h1), abs_of_neg (sub_neg.2 h2)] at hb
      have hcross : (x - pw 1) * (pr 0 - p₀ j 0) = (x' - x) * (pw 0 - pr 0) := by
        have hpr : pw 0 - pr 0 = β * (pw 0 - p₀ j 0) := by linarith
        have hjp : pr 0 - p₀ j 0 = (1 - β) * (pw 0 - p₀ j 0) := by linarith
        rw [hpr, hjp, ← hβ_eq, ← h1β_eq]; ring
      linarith

open Classical in
theorem PhaseTwo.leftSafe_mono_w {n : ℕ} {p₀ : Config n} {w r : Fin n} {x x' : ℝ} {pw yw pr q : P}
    (hls : LeftSafe p₀ w r x x' yw pr) (hy0 : yw 0 = pw 0) (hy1 : yw 1 ≤ pw 1) (hpw1 : pw 1 < x)
    (hq : q ∈ segment ℝ pw yw) : LeftSafe p₀ w r x x' q pr := by
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hq
  have hq0 : ((α • pw + β • yw) : P) 0 = yw 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← hy0]
    rw [← add_mul, hab, one_mul]
  have hq1_ge : yw 1 ≤ ((α • pw + β • yw) : P) 1 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have : α * yw 1 + β * yw 1 = yw 1 := by rw [← add_mul, hab, one_mul]
    nlinarith
  have hq1_lt : ((α • pw + β • yw) : P) 1 < x := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have : α * x + β * x = x := by rw [← add_mul, hab, one_mul]
    nlinarith
  refine ⟨hls.1, hq1_lt, hq0 ▸ hls.2.2.1, fun j hjw hjr hj1 hbet => ?_⟩
  rw [hq0] at hbet ⊢
  have hb := hls.2.2.2 j hjw hjr hj1 hbet
  have hnonneg : 0 ≤ |p₀ j 0 - pr 0| := abs_nonneg _
  nlinarith

open Classical in
theorem PhaseTwo.leftSafe_mono_r {n : ℕ} {p₀ : Config n} {w r : Fin n} {x x' : ℝ} {pw pr q : P}
    (hx' : x < x') (hls : LeftSafe p₀ w r x x' pw pr) (hq1 : q 1 = x)
    (haway : AwayFrom (pw 0) (pr 0) (q 0)) : LeftSafe p₀ w r x x' pw q := by
  obtain ⟨hr1, hw1, hne0, hbound⟩ := hls
  have hne' : pw 0 ≠ q 0 := by
    rcases haway with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h3 <;> [linarith; linarith; exact h3 ▸ hne0]
  refine ⟨hq1, hw1, hne', fun j hjw hjr hj1 hbet => ?_⟩
  rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hpr_lt : pw 0 < pr 0 ∧ pr 0 ≤ q 0 := by
      rcases haway with ⟨a, b⟩ | ⟨a, b⟩ | c
      · exact ⟨a, b⟩
      · linarith
      · exact ⟨c ▸ h1, c.symm.le⟩
    have hb := hbound j hjw hjr hj1 (Or.inl ⟨hpr_lt.1, lt_of_le_of_lt hpr_lt.2 h2⟩)
    rw [abs_of_pos (sub_pos.2 h2), abs_of_pos (sub_pos.2 h1)]
    rw [abs_of_pos (sub_pos.2 (lt_of_le_of_lt hpr_lt.2 h2)), abs_of_pos (sub_pos.2 hpr_lt.1)] at hb
    nlinarith
  · have hpr_gt : pr 0 < pw 0 ∧ q 0 ≤ pr 0 := by
      rcases haway with ⟨a, b⟩ | ⟨a, b⟩ | c
      · linarith
      · exact ⟨a, b⟩
      · exact ⟨c ▸ h2, c.le⟩
    have hb := hbound j hjw hjr hj1 (Or.inr ⟨lt_of_lt_of_le h1 hpr_gt.2, hpr_gt.1⟩)
    rw [abs_of_neg (sub_neg.2 h1), abs_of_neg (sub_neg.2 h2)]
    rw [abs_of_neg (sub_neg.2 (lt_of_lt_of_le h1 hpr_gt.2)), abs_of_neg (sub_neg.2 hpr_gt.1)] at hb
    nlinarith

open Classical in
theorem PhaseTwo.extremeR_mono_w {n : ℕ} {p₀ : Config n} {w r : Fin n} {pw pr q : P}
    (hext : ExtremeR p₀ w r pw pr) (haway : AwayFrom (pr 0) (pw 0) (q 0)) :
    ExtremeR p₀ w r q pr := by
  rcases hext with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; refine ⟨h1, ?_⟩
    rcases haway with ⟨a, b⟩ | ⟨a, b⟩ | c <;> linarith
  · right; refine ⟨h1, ?_⟩
    rcases haway with ⟨a, b⟩ | ⟨a, b⟩ | c <;> linarith

open Classical in
theorem PhaseTwo.extremeR_mono_r {n : ℕ} {p₀ : Config n} {w r : Fin n} {pw pr q : P}
    (hext : ExtremeR p₀ w r pw pr) (haway : AwayFrom (pw 0) (pr 0) (q 0)) :
    ExtremeR p₀ w r pw q := by
  rcases hext with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    have hle : q 0 ≤ pr 0 := by rcases haway with ⟨a, b⟩ | ⟨a, b⟩ | c <;> linarith
    exact ⟨fun j hjw hjr => lt_of_le_of_lt hle (h1 j hjw hjr), lt_of_le_of_lt hle h2⟩
  · right
    have hge : pr 0 ≤ q 0 := by rcases haway with ⟨a, b⟩ | ⟨a, b⟩ | c <;> linarith
    exact ⟨fun j hjw hjr => lt_of_lt_of_le (h1 j hjw hjr) hge, lt_of_lt_of_le h2 hge⟩

open Classical in
theorem PhaseTwo.awayFrom_seg {u v y q : ℝ} (h : AwayFrom u v y) (α β : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : α + β = 1) (hq : q = α * v + β * y) :
    AwayFrom u v q ∧ AwayFrom u q y := by
  have hv1 : α * v + β * v = v := by rw [← add_mul, hab, one_mul]
  have hy1 : α * y + β * y = y := by rw [← add_mul, hab, one_mul]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl
  · exact ⟨Or.inl ⟨h1, by nlinarith⟩, Or.inl ⟨by nlinarith, by nlinarith⟩⟩
  · exact ⟨Or.inr (Or.inl ⟨h1, by nlinarith⟩), Or.inr (Or.inl ⟨by nlinarith, by nlinarith⟩)⟩
  · have hqv : q = y := by linarith
    exact ⟨Or.inr (Or.inr hqv), Or.inr (Or.inr hqv.symm)⟩

open Classical in
noncomputable def PhaseTwo.ValidW {n : ℕ} (p₀ : Config n) (w r : Fin n) (x x' : ℝ) (pw pr y : P) : Prop :=
  y = pw ∨
  (y 0 = pw 0 ∧ y 1 ≤ pw 1 ∧ SafePair p₀ w r x x' y pr) ∨
  (y 1 = pw 1 ∧ pw 1 = x ∧ AwayFrom (pr 0) (pw 0) (y 0) ∧ ExtremeR p₀ w r pw pr)

open Classical in
noncomputable def PhaseTwo.ValidR {n : ℕ} (p₀ : Config n) (w r : Fin n) (x x' : ℝ) (pw pr y : P) : Prop :=
  y = pr ∨
  (y 0 = pr 0 ∧ pr 1 ≤ y 1 ∧ y 1 ≤ (x + x') / 2 ∧ ExtremeR p₀ w r pw pr) ∨
  (y 1 = pr 1 ∧ pr 1 = x ∧ AwayFrom (pw 0) (pr 0) (y 0))

open Classical in
noncomputable def PhaseTwo.PhW {n : ℕ} (rule : Rule n) (p₀ : Config n) (w r : Fin n) (x x' : ℝ)
    (g : GS n (Fin 6)) : Prop :=
  match g.ph w with
  | .idle => True
  | .moving y => (g.lt w = off → y = g.pos w) ∧ ValidW p₀ w r x x' (g.pos w) (g.pos r) y
  | .looked Fr _ cf =>
      let out := rule (oview .unlimited (opaqueSight n) Fr cf w)
      (out.1 = off ∧ Fr.toGlobal out.2 = g.pos w) ∨
      (g.lt w = candidate ∧ out.1 = candidate ∧ ValidW p₀ w r x x' (g.pos w) (g.pos r) (Fr.toGlobal out.2))

open Classical in
noncomputable def PhaseTwo.PhR {n : ℕ} (rule : Rule n) (p₀ : Config n) (w r : Fin n) (x x' : ℝ)
    (g : GS n (Fin 6)) : Prop :=
  match g.ph r with
  | .idle => True
  | .moving y => (g.lt r = off → y = g.pos r) ∧ ValidR p₀ w r x x' (g.pos w) (g.pos r) y
  | .looked Fr _ cf =>
      let out := rule (oview .unlimited (opaqueSight n) Fr cf r)
      (out.1 = off ∧ g.lt w = off ∧ Fr.toGlobal out.2 = g.pos r) ∨
      (g.lt r = candidate ∧ out.1 = candidate ∧ ValidR p₀ w r x x' (g.pos w) (g.pos r) (Fr.toGlobal out.2))

open Classical in
noncomputable def PhaseTwo.ResetInv {n : ℕ} (rule : Rule n) (p₀ : Config n) (w r : Fin n) (x x' : ℝ)
    (g : GS n (Fin 6)) : Prop :=
  SafePair p₀ w r x x' (g.pos w) (g.pos r) ∧
  (∀ j, j ≠ w → j ≠ r → g.pos j = p₀ j ∧ g.lt j = off ∧ NoopPh rule g j) ∧
  (g.lt w = candidate ∨ g.lt w = off) ∧
  (g.lt r = candidate ∨ g.lt r = off) ∧
  (g.lt r = off → g.lt w = off) ∧
  PhW rule p₀ w r x x' g ∧
  PhR rule p₀ w r x x' g

open Classical in
theorem PhaseTwo.resetInv_safeSep {n : ℕ} {rule : Rule n} {p₀ : Config n} {w r : Fin n} {x x' : ℝ}
    {g : GS n (Fin 6)} (hx' : x < x') (hr : ResetInv rule p₀ w r x x' g) :
    SafeSep p₀ w r x x' g := by
  obtain ⟨hsp, hC, hlw, hlr, hro, _, _⟩ := hr
  exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, fun j hjw hjr => ⟨(hC j hjw hjr).1, (hC j hjw hjr).2.1⟩,
    fun j hjw hjr hj1 => safePair_not_openSeg hx' hsp hjw hjr hj1, hlw, hlr, hro⟩

open Classical in
theorem PhaseTwo.validW_seg {n : ℕ} {p₀ : Config n} {w r : Fin n} {x x' : ℝ} {pw pr y q : P}
    (hsp : SafePair p₀ w r x x' pw pr) (hvw : ValidW p₀ w r x x' pw pr y)
    (hq : q ∈ segment ℝ pw y) :
    SafePair p₀ w r x x' q pr ∧ ValidW p₀ w r x x' q pr y ∧
    ∀ yr, ValidR p₀ w r x x' pw pr yr → ValidR p₀ w r x x' q pr yr := by
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hq
  have hq0 : ((α • pw + β • y) : P) 0 = α * pw 0 + β * y 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hq1 : ((α • pw + β • y) : P) 1 = α * pw 1 + β * y 1 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases hvw with rfl | ⟨hy0, hy1, hspy⟩ | ⟨hy1, hwx, haway, hext⟩
  · have heq : α • y + β • y = y := by rw [← add_smul, hab, one_smul]
    rw [heq]; exact ⟨hsp, Or.inl rfl, fun _ h => h⟩
  · have hq0' : ((α • pw + β • y) : P) 0 = pw 0 := by rw [hq0, hy0, ← add_mul, hab, one_mul]
    have hpw_id : α * pw 1 + β * pw 1 = pw 1 := by rw [← add_mul, hab, one_mul]
    have hy_id : α * y 1 + β * y 1 = y 1 := by rw [← add_mul, hab, one_mul]
    have hq1_le : ((α • pw + β • y) : P) 1 ≤ pw 1 := by rw [hq1]; nlinarith
    have hy1_le : y 1 ≤ ((α • pw + β • y) : P) 1 := by rw [hq1]; nlinarith
    have hspq : SafePair p₀ w r x x' (α • pw + β • y) pr := by
      refine ⟨by linarith [hsp.1], by linarith [hsp.2.1], hsp.2.2.1, hsp.2.2.2.1, ?_⟩
      rcases hspy.2.2.2.2 with hext | hls
      · left; rcases hext with ⟨a, b⟩ | ⟨a, b⟩
        · left; exact ⟨a, by rw [hq0', ← hy0]; exact b⟩
        · right; exact ⟨a, by rw [hq0', ← hy0]; exact b⟩
      · right
        have hpw1 : pw 1 < x := by
          by_contra h; have : pw 1 = x := le_antisymm hsp.2.1 (le_of_not_gt h)
          linarith [hsp.1, hls.1]
        exact leftSafe_mono_w hls hy0 hy1 hpw1 ⟨α, β, hα, hβ, hab, rfl⟩
    refine ⟨hspq, Or.inr (Or.inl ⟨hy0.trans hq0'.symm, hy1_le, hspy⟩), fun yr hvr => ?_⟩
    rcases hvr with rfl | ⟨h1, h2, h3, hext⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨h1, h2, h3, by
        rcases hext with ⟨a, b⟩ | ⟨a, b⟩
        · left; exact ⟨a, by rw [hq0']; exact b⟩
        · right; exact ⟨a, by rw [hq0']; exact b⟩⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, by rw [hq0']; exact h3⟩)
  · have hq1' : ((α • pw + β • y) : P) 1 = x := by rw [hq1, hy1, hwx, ← add_mul, hab, one_mul]
    obtain ⟨haw1, haw2⟩ := awayFrom_seg haway α β hα hβ hab hq0
    have hextq := extremeR_mono_w hext haw1
    have hspq : SafePair p₀ w r x x' (α • pw + β • y) pr :=
      ⟨by rw [hq1', ← hwx]; exact hsp.1, hq1'.le, hsp.2.2.1, hsp.2.2.2.1, Or.inl hextq⟩
    refine ⟨hspq, Or.inr (Or.inr ⟨hy1.trans (hwx.trans hq1'.symm), hq1', haw2, hextq⟩), fun yr hvr => ?_⟩
    rcases hvr with rfl | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨h1, h2, h3, hextq⟩)
    · linarith [hsp.1, hwx, h2]

open Classical in
theorem PhaseTwo.validR_seg {n : ℕ} {p₀ : Config n} {w r : Fin n} {x x' : ℝ} {pw pr y q : P}
    (hx' : x < x') (hsp : SafePair p₀ w r x x' pw pr) (hvr : ValidR p₀ w r x x' pw pr y)
    (hq : q ∈ segment ℝ pr y) :
    SafePair p₀ w r x x' pw q ∧ ValidR p₀ w r x x' pw q y ∧
    ∀ yw, ValidW p₀ w r x x' pw pr yw → ValidW p₀ w r x x' pw q yw := by
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hq
  have hq0 : ((α • pr + β • y) : P) 0 = α * pr 0 + β * y 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hq1 : ((α • pr + β • y) : P) 1 = α * pr 1 + β * y 1 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases hvr with rfl | ⟨hy0, hy1, hy2, hext⟩ | ⟨hy1, hrx, haway⟩
  · have heq : α • y + β • y = y := by rw [← add_smul, hab, one_smul]
    rw [heq]; exact ⟨hsp, Or.inl rfl, fun _ h => h⟩
  · have hq0' : ((α • pr + β • y) : P) 0 = pr 0 := by rw [hq0, hy0, ← add_mul, hab, one_mul]
    have hpr_id : α * pr 1 + β * pr 1 = pr 1 := by rw [← add_mul, hab, one_mul]
    have hy_id : α * y 1 + β * y 1 = y 1 := by rw [← add_mul, hab, one_mul]
    have hq1_ge : pr 1 ≤ ((α • pr + β • y) : P) 1 := by rw [hq1]; nlinarith
    have hq1_le : ((α • pr + β • y) : P) 1 ≤ y 1 := by rw [hq1]; nlinarith
    have hextq : ExtremeR p₀ w r pw (α • pr + β • y) := by
      rcases hext with ⟨a, b⟩ | ⟨a, b⟩
      · left; exact ⟨fun j hjw hjr => by rw [hq0']; exact a j hjw hjr, by rw [hq0']; exact b⟩
      · right; exact ⟨fun j hjw hjr => by rw [hq0']; exact a j hjw hjr, by rw [hq0']; exact b⟩
    have hspq : SafePair p₀ w r x x' pw (α • pr + β • y) :=
      ⟨by linarith [hsp.1], hsp.2.1, by linarith [hsp.2.2.1], by linarith, Or.inl hextq⟩
    refine ⟨hspq, Or.inr (Or.inl ⟨hy0.trans hq0'.symm, hq1_le, hy2, hextq⟩), fun yw hvw => ?_⟩
    rcases hvw with rfl | ⟨h1, h2, hspy⟩ | ⟨h1, h2, h3, _⟩
    · exact Or.inl rfl
    · refine Or.inr (Or.inl ⟨h1, h2, ⟨by linarith [hspy.1], hspy.2.1, hspq.2.2.1, hspq.2.2.2.1, Or.inl ?_⟩⟩)
      rcases hextq with ⟨a, b⟩ | ⟨a, b⟩
      · left; exact ⟨a, by rw [h1]; exact b⟩
      · right; exact ⟨a, by rw [h1]; exact b⟩
    · exact Or.inr (Or.inr ⟨h1, h2, by rw [hq0']; exact h3, hextq⟩)
  · have hq1' : ((α • pr + β • y) : P) 1 = x := by rw [hq1, hy1, hrx, ← add_mul, hab, one_mul]
    obtain ⟨haw1, haw2⟩ := awayFrom_seg haway α β hα hβ hab hq0
    have hspq : SafePair p₀ w r x x' pw (α • pr + β • y) := by
      refine ⟨by rw [hq1', ← hrx]; exact hsp.1, hsp.2.1, hq1'.ge, by linarith, ?_⟩
      rcases hsp.2.2.2.2 with hext | hls
      · exact Or.inl (extremeR_mono_r hext haw1)
      · exact Or.inr (leftSafe_mono_r hx' hls hq1' haw1)
    refine ⟨hspq, Or.inr (Or.inr ⟨hy1.trans (hrx.trans hq1'.symm), hq1', haw2⟩), fun yw hvw => ?_⟩
    rcases hvw with rfl | ⟨h1, h2, hspy⟩ | ⟨h1, h2, _, _⟩
    · exact Or.inl rfl
    · refine Or.inr (Or.inl ⟨h1, h2, ⟨by rw [hq1', ← hrx]; exact hspy.1, hspy.2.1, hq1'.ge, by linarith, ?_⟩⟩)
      rcases hspy.2.2.2.2 with hext | hls
      · exact Or.inl (extremeR_mono_r hext (by rw [h1]; exact haw1))
      · exact Or.inr (leftSafe_mono_r hx' hls hq1' (by rw [h1]; exact haw1))
    · linarith [hsp.1, h2, hrx]

open Classical in
theorem PhaseTwo.step_resetInv {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    {p₀ : Config n} {w r : Fin n} {x x' : ℝ}
    (hp₀ : Function.Injective p₀) (hx' : x < x') (hC₀ : ∀ j, j ≠ w → j ≠ r → x' ≤ p₀ j 1)
    (hL'_ne : ∃ u, u ≠ w ∧ u ≠ r ∧ p₀ u 1 = x')
    {g : GS n (Fin 6)} (hr : ResetInv (runRule phaseTwo form F) p₀ w r x x' g)
    (hrc : g.lt r = candidate)
    (fr : Fin n → Frame) (hfr : ∀ j, AxF (fr j)) (tr : Fin n → ℝ) (e : Ev n P) :
    ResetInv (runRule phaseTwo form F) p₀ w r x x'
      (gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwo form F) g fr tr e) := by
  have hs := resetInv_safeSep hx' hr
  obtain ⟨hsp, hC, hlw, hlr, hro, hpw, hpr⟩ := hr
  have hwr_ne : w ≠ r := fun h => by subst h; exact lt_irrefl _ hsp.1
  cases e with
  | idle => exact ⟨hsp, hC, hlw, hlr, hro, hpw, hpr⟩
  | look i =>
    dsimp [gstep]
    cases hpi : g.ph i with
    | looked _ _ _ => exact ⟨hsp, hC, hlw, hlr, hro, hpw, hpr⟩
    | moving _ => exact ⟨hsp, hC, hlw, hlr, hro, hpw, hpr⟩
    | idle =>
      by_cases hiw : i = w
      · subst hiw
        refine ⟨hsp, fun j hjw hjr => ?_, hlw, hlr, hro, ?_, ?_⟩
        · have hjg := hC j hjw hjr
          exact ⟨hjg.1, hjg.2.1, by simpa [NoopPh, Function.update_of_ne hjw] using hjg.2.2⟩
        · simp only [PhW, Function.update_self]
          rw [safeSep_view_w phaseTwo form F hF hp₀ hx' hC₀ hs (hfr i) hrc]
          exact Or.inl ⟨rfl, (fr i).toGlobal_toLocal _⟩
        · simpa [PhR, Function.update_of_ne (Ne.symm hwr_ne)] using hpr
      · by_cases hir : i = r
        · subst hir
          refine ⟨hsp, fun j hjw hjr => ?_, hlw, hlr, hro, ?_, ?_⟩
          · have hjg := hC j hjw hjr
            exact ⟨hjg.1, hjg.2.1, by simpa [NoopPh, Function.update_of_ne hjr] using hjg.2.2⟩
          · simpa [PhW, Function.update_of_ne hwr_ne] using hpw
          · simp only [PhR, Function.update_self]
            rw [safeSep_view_r phaseTwo form F hF hx' hC₀ hs (hfr i) hrc]
            by_cases hwo : g.lt w = off
            · rw [if_pos hwo]; exact Or.inl ⟨rfl, hwo, (fr i).toGlobal_toLocal _⟩
            · rw [if_neg hwo]; exact Or.inr ⟨hrc, rfl, Or.inl ((fr i).toGlobal_toLocal _)⟩
        · refine ⟨hsp, fun j hjw hjr => ?_, hlw, hlr, hro, ?_, ?_⟩
          · by_cases hji : j = i
            · subst hji
              refine ⟨(hC j hjw hjr).1, (hC j hjw hjr).2.1, ?_⟩
              simp only [NoopPh, Function.update_self, (hC j hjw hjr).1, (hC j hjw hjr).2.1]
              rw [safeSep_view_C0 phaseTwo form F hF hp₀ hx' hC₀ hL'_ne hs (hfr j) hjw hjr]
              exact ⟨rfl, (fr j).toGlobal_toLocal _⟩
            · have hjg := hC j hjw hjr
              exact ⟨hjg.1, hjg.2.1, by simpa [NoopPh, Function.update_of_ne hji] using hjg.2.2⟩
          · simpa [PhW, Function.update_of_ne (Ne.symm hiw)] using hpw
          · simpa [PhR, Function.update_of_ne (Ne.symm hir)] using hpr
  | compute i =>
    dsimp [gstep]
    cases hpi : g.ph i with
    | idle => exact ⟨hsp, hC, hlw, hlr, hro, hpw, hpr⟩
    | moving _ => exact ⟨hsp, hC, hlw, hlr, hro, hpw, hpr⟩
    | looked Fr τ cf =>
      by_cases hiw : i = w
      · subst hiw
        have hpw' := hpw; rw [PhW, hpi] at hpw'
        rcases hpw' with ⟨h1, h2⟩ | ⟨hwc, h1, h2⟩
        · refine ⟨hsp, fun j hjw hjr => ?_, Or.inr (by simp [Function.update_self, h1]),
            by simp [Function.update_of_ne (Ne.symm hwr_ne), hlr],
            fun _ => by simp [Function.update_self, h1], ?_, ?_⟩
          · have hjg := hC j hjw hjr
            exact ⟨hjg.1, by simp [Function.update_of_ne hjw, hjg.2.1],
              by simpa [NoopPh, Function.update_of_ne hjw] using hjg.2.2⟩
          · simp only [PhW, Function.update_self, moveTo]
            exact ⟨fun _ => h2, Or.inl h2⟩
          · simp only [PhR, Function.update_of_ne (Ne.symm hwr_ne)]
            cases hpr_eq : g.ph r with
            | idle => trivial
            | moving y => rw [PhR, hpr_eq] at hpr; exact hpr
            | looked Fr' τ' cf' =>
              rw [PhR, hpr_eq] at hpr
              rcases hpr with ⟨a, _, c⟩ | ⟨a, b, c⟩
              · exact Or.inl ⟨a, by simp [Function.update_self, h1], c⟩
              · exact Or.inr ⟨a, b, c⟩
        · refine ⟨hsp, fun j hjw hjr => ?_, Or.inl (by simp [Function.update_self, h1]),
            by simp [Function.update_of_ne (Ne.symm hwr_ne), hlr],
            fun h => by simp only [Function.update_of_ne (Ne.symm hwr_ne), hrc] at h; exact absurd h (by decide), ?_, ?_⟩
          · have hjg := hC j hjw hjr
            exact ⟨hjg.1, by simp [Function.update_of_ne hjw, hjg.2.1],
              by simpa [NoopPh, Function.update_of_ne hjw] using hjg.2.2⟩
          · simp only [PhW, Function.update_self, moveTo]
            exact ⟨fun h => absurd (h1.symm.trans h) (by decide), h2⟩
          · simp only [PhR, Function.update_of_ne (Ne.symm hwr_ne)]
            cases hpr_eq : g.ph r with
            | idle => trivial
            | moving y => rw [PhR, hpr_eq] at hpr; exact hpr
            | looked Fr' τ' cf' =>
              rw [PhR, hpr_eq] at hpr
              rcases hpr with ⟨_, b, _⟩ | ⟨a, b, c⟩
              · exact absurd (hwc.symm.trans b) (by decide)
              · exact Or.inr ⟨a, b, c⟩
      · by_cases hir : i = r
        · subst hir
          have hpr' := hpr; rw [PhR, hpi] at hpr'
          rcases hpr' with ⟨h1, hwo, h2⟩ | ⟨_, h1, h2⟩
          · refine ⟨hsp, fun j hjw hjr => ?_, by simp [Function.update_of_ne hwr_ne, hlw],
              Or.inr (by simp [Function.update_self, h1]),
              fun _ => by simp [Function.update_of_ne hwr_ne, hwo], ?_, ?_⟩
            · have hjg := hC j hjw hjr
              exact ⟨hjg.1, by simp [Function.update_of_ne hjr, hjg.2.1],
                by simpa [NoopPh, Function.update_of_ne hjr] using hjg.2.2⟩
            · simpa [PhW, Function.update_of_ne hwr_ne] using hpw
            · simp only [PhR, Function.update_self, moveTo]
              exact ⟨fun _ => h2, Or.inl h2⟩
          · refine ⟨hsp, fun j hjw hjr => ?_, by simp [Function.update_of_ne hwr_ne, hlw],
              Or.inl (by simp [Function.update_self, h1]),
              fun h => absurd (by simpa [Function.update_self, h1] using h) (by decide), ?_, ?_⟩
            · have hjg := hC j hjw hjr
              exact ⟨hjg.1, by simp [Function.update_of_ne hjr, hjg.2.1],
                by simpa [NoopPh, Function.update_of_ne hjr] using hjg.2.2⟩
            · simpa [PhW, Function.update_of_ne hwr_ne] using hpw
            · simp only [PhR, Function.update_self, moveTo]
              exact ⟨fun h => absurd (h1.symm.trans h) (by decide), h2⟩
        · have hig := hC i hiw hir
          have hno : (runRule phaseTwo form F (oview .unlimited (opaqueSight n) Fr cf i)).1 = off ∧
              Fr.toGlobal (runRule phaseTwo form F (oview .unlimited (opaqueSight n) Fr cf i)).2 = p₀ i := by
            simpa [NoopPh, hpi, hig.1, hig.2.1] using hig.2.2
          refine ⟨hsp, fun j hjw hjr => ?_, by simp [Function.update_of_ne (Ne.symm hiw), hlw],
            by simp [Function.update_of_ne (Ne.symm hir), hlr],
            fun h => by simpa [Function.update_of_ne (Ne.symm hiw), Function.update_of_ne (Ne.symm hir)] using hro (by simpa [Function.update_of_ne (Ne.symm hir)] using h),
            by simpa [PhW, Function.update_of_ne (Ne.symm hiw)] using hpw,
            by simpa [PhR, Function.update_of_ne (Ne.symm hir), Function.update_of_ne (Ne.symm hiw)] using hpr⟩
          by_cases hji : j = i
          · subst hji
            exact ⟨hig.1, by simp [Function.update_self, hno.1],
              by simp [NoopPh, Function.update_self, moveTo, hno.2, hig.1]⟩
          · have hjg := hC j hjw hjr
            exact ⟨hjg.1, by simp [Function.update_of_ne hji, hjg.2.1],
              by simpa [NoopPh, Function.update_of_ne hji] using hjg.2.2⟩
  | progress i q =>
    dsimp [gstep]
    cases hpi : g.ph i with
    | idle => exact ⟨hsp, hC, hlw, hlr, hro, hpw, hpr⟩
    | looked _ _ _ => exact ⟨hsp, hC, hlw, hlr, hro, hpw, hpr⟩
    | moving y =>
      dsimp only
      split_ifs with hq
      · by_cases hiw : i = w
        · subst hiw
          have hpw' := hpw; rw [PhW, hpi] at hpw'
          obtain ⟨hspq, hvwq, hvrq⟩ := validW_seg hsp hpw'.2 hq
          refine ⟨by simpa [Function.update_self, Function.update_of_ne (Ne.symm hwr_ne)] using hspq,
            fun j hjw hjr => ?_, hlw, hlr, hro, ?_, ?_⟩
          · have hjg := hC j hjw hjr
            exact ⟨by simp [Function.update_of_ne hjw, hjg.1], hjg.2.1,
              by simpa [NoopPh, Function.update_of_ne hjw] using hjg.2.2⟩
          · simp only [PhW, hpi, Function.update_self, Function.update_of_ne (Ne.symm hwr_ne)]
            refine ⟨fun hwo => ?_, hvwq⟩
            have hy := hpw'.1 hwo; subst hy; rw [segment_same, Set.mem_singleton_iff] at hq; exact hq.symm
          · simp only [PhR, Function.update_self, Function.update_of_ne (Ne.symm hwr_ne)]
            cases hpr_eq : g.ph r with
            | idle => trivial
            | moving yr =>
              rw [PhR, hpr_eq] at hpr
              exact ⟨hpr.1, hvrq yr hpr.2⟩
            | looked Fr' τ' cf' =>
              rw [PhR, hpr_eq] at hpr
              rcases hpr with ⟨a, b, c⟩ | ⟨a, b, c⟩
              · exact Or.inl ⟨a, b, c⟩
              · exact Or.inr ⟨a, b, hvrq _ c⟩
        · by_cases hir : i = r
          · subst hir
            have hpr' := hpr; rw [PhR, hpi] at hpr'
            obtain ⟨hspq, hvrq, hvwq⟩ := validR_seg hx' hsp hpr'.2 hq
            refine ⟨by simpa [Function.update_self, Function.update_of_ne hwr_ne] using hspq,
              fun j hjw hjr => ?_, hlw, hlr, hro, ?_, ?_⟩
            · have hjg := hC j hjw hjr
              exact ⟨by simp [Function.update_of_ne hjr, hjg.1], hjg.2.1,
                by simpa [NoopPh, Function.update_of_ne hjr] using hjg.2.2⟩
            · simp only [PhW, Function.update_self, Function.update_of_ne hwr_ne]
              cases hpw_eq : g.ph w with
              | idle => trivial
              | moving yw =>
                rw [PhW, hpw_eq] at hpw
                exact ⟨hpw.1, hvwq yw hpw.2⟩
              | looked Fr' τ' cf' =>
                rw [PhW, hpw_eq] at hpw
                rcases hpw with ⟨a, b⟩ | ⟨a, b, c⟩
                · exact Or.inl ⟨a, b⟩
                · exact Or.inr ⟨a, b, hvwq _ c⟩
            · simp only [PhR, hpi, Function.update_self, Function.update_of_ne hwr_ne]
              refine ⟨fun hro' => ?_, hvrq⟩
              have hy := hpr'.1 hro'; subst hy; rw [segment_same, Set.mem_singleton_iff] at hq; exact hq.symm
          · have hig := hC i hiw hir
            have hy : y = p₀ i := by simpa [NoopPh, hpi, hig.1] using hig.2.2
            subst hy; rw [hig.1, segment_same, Set.mem_singleton_iff] at hq; subst hq
            have hupd : Function.update g.pos i (p₀ i) = g.pos := by
              rw [← hig.1]; exact Function.update_eq_self i g.pos
            simp only [hupd]; exact ⟨hsp, hC, hlw, hlr, hro, hpw, hpr⟩
      · exact ⟨hsp, hC, hlw, hlr, hro, hpw, hpr⟩
  | arrive i =>
    dsimp [gstep]
    cases hpi : g.ph i with
    | idle => exact ⟨hsp, hC, hlw, hlr, hro, hpw, hpr⟩
    | looked _ _ _ => exact ⟨hsp, hC, hlw, hlr, hro, hpw, hpr⟩
    | moving y =>
      by_cases hiw : i = w
      · subst hiw
        have hpw' := hpw; rw [PhW, hpi] at hpw'
        obtain ⟨hspy, _, hvry⟩ := validW_seg hsp hpw'.2 (right_mem_segment ℝ _ _)
        refine ⟨by simpa [Function.update_self, Function.update_of_ne (Ne.symm hwr_ne)] using hspy,
          fun j hjw hjr => ?_, hlw, hlr, hro, by simp [PhW, Function.update_self], ?_⟩
        · have hjg := hC j hjw hjr
          exact ⟨by simp [Function.update_of_ne hjw, hjg.1], hjg.2.1,
            by simpa [NoopPh, Function.update_of_ne hjw] using hjg.2.2⟩
        · simp only [PhR, Function.update_self, Function.update_of_ne (Ne.symm hwr_ne)]
          cases hpr_eq : g.ph r with
          | idle => trivial
          | moving yr => rw [PhR, hpr_eq] at hpr; exact ⟨hpr.1, hvry yr hpr.2⟩
          | looked Fr' τ' cf' =>
            rw [PhR, hpr_eq] at hpr
            rcases hpr with ⟨a, b, c⟩ | ⟨a, b, c⟩
            · exact Or.inl ⟨a, b, c⟩
            · exact Or.inr ⟨a, b, hvry _ c⟩
      · by_cases hir : i = r
        · subst hir
          have hpr' := hpr; rw [PhR, hpi] at hpr'
          obtain ⟨hspy, _, hvwy⟩ := validR_seg hx' hsp hpr'.2 (right_mem_segment ℝ _ _)
          refine ⟨by simpa [Function.update_self, Function.update_of_ne hwr_ne] using hspy,
            fun j hjw hjr => ?_, hlw, hlr, hro, ?_, by simp [PhR, Function.update_self]⟩
          · have hjg := hC j hjw hjr
            exact ⟨by simp [Function.update_of_ne hjr, hjg.1], hjg.2.1,
              by simpa [NoopPh, Function.update_of_ne hjr] using hjg.2.2⟩
          · simp only [PhW, Function.update_self, Function.update_of_ne hwr_ne]
            cases hpw_eq : g.ph w with
            | idle => trivial
            | moving yw => rw [PhW, hpw_eq] at hpw; exact ⟨hpw.1, hvwy yw hpw.2⟩
            | looked Fr' τ' cf' =>
              rw [PhW, hpw_eq] at hpw
              rcases hpw with ⟨a, b⟩ | ⟨a, b, c⟩
              · exact Or.inl ⟨a, b⟩
              · exact Or.inr ⟨a, b, hvwy _ c⟩
        · have hig := hC i hiw hir
          have hy : y = p₀ i := by simpa [NoopPh, hpi, hig.1] using hig.2.2
          subst hy
          have hupd : Function.update g.pos i (p₀ i) = g.pos := by
            rw [← hig.1]; exact Function.update_eq_self i g.pos
          refine ⟨by simpa [hupd] using hsp, fun j hjw hjr => ?_, hlw, hlr, hro,
            by simpa [PhW, hupd, Function.update_of_ne (Ne.symm hiw)] using hpw,
            by simpa [PhR, hupd, Function.update_of_ne (Ne.symm hir)] using hpr⟩
          by_cases hji : j = i
          · subst hji; exact ⟨by simp [hupd, hig.1], hig.2.1, by simp [NoopPh, Function.update_self]⟩
          · have hjg := hC j hjw hjr
            exact ⟨by simp [hupd, hjg.1], hjg.2.1, by simpa [NoopPh, hupd, Function.update_of_ne hji] using hjg.2.2⟩

open Classical in
theorem PhaseTwo.stageA_to_leader {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P)
    (hF : 2 < F.card) (hcard : F.card = n)
    {g : ℕ → GS n (Fin 6)} {fr : ℕ → Fin n → Frame} {tr : ℕ → Fin n → ℝ} {ev : ℕ → Ev n P}
    (hrun : OpaqueRun (runRule phaseTwo form F) g fr tr ev) (hax : OneAxis fr)
    {p₀ : Config n} {w r : Fin n} {x x' : ℝ}
    (hp₀ : Function.Injective p₀) (hx' : x < x') (hC₀ : ∀ j, j ≠ w → j ≠ r → x' ≤ p₀ j 1)
    (hL'_ne : ∃ u, u ≠ w ∧ u ≠ r ∧ p₀ u 1 = x')
    {tA : ℕ} (hinv : ResetInv (runRule phaseTwo form F) p₀ w r x x' (g tA)) :
    ∃ t ≥ tA, Leader (g t) ∧ PendingNoops (runRule phaseTwo form F) (g t) := by
  have hfinish : ∀ t, tA ≤ t → ResetInv (runRule phaseTwo form F) p₀ w r x x' (g t) →
      (g t).lt r = off →
      ∃ t' ≥ tA, Leader (g t') ∧ PendingNoops (runRule phaseTwo form F) (g t') := by
    intro t ht hrt hroff
    have hwoff : (g t).lt w = off := hrt.2.2.2.2.1 hroff
    have hs := resetInv_safeSep hx' hrt
    have hinj := safeSep_inj hp₀ hx' hC₀ hs
    have hleft : ∀ j, j ≠ w → (g t).pos w 1 < (g t).pos j 1 := by
      intro j hjw
      by_cases hjr : j = r
      · subst hjr; exact hrt.1.1
      · rw [(hrt.2.1 j hjw hjr).1]; linarith [hrt.1.2.1, hC₀ j hjw hjr]
    have hall_off : ∀ j, (g t).lt j = off := by
      intro j
      by_cases hjw : j = w
      · subst hjw; exact hwoff
      · by_cases hjr : j = r
        · subst hjr; exact hroff
        · exact (hrt.2.1 j hjw hjr).2.1
    have hnoop : PendingNoops (runRule phaseTwo form F) (g t) := by
      intro j
      by_cases hjw : j = w
      · subst hjw
        have hpw := hrt.2.2.2.2.2.1
        cases hph : (g t).ph j with
        | idle => trivial
        | moving y => rw [PhW, hph] at hpw; exact hpw.1 hwoff
        | looked Fr τ cf =>
          rw [PhW, hph] at hpw
          rcases hpw with ⟨a, b⟩ | ⟨hwc, _, _⟩
          · exact ⟨by rw [hwoff]; exact a, b⟩
          · exact absurd (hwc.symm.trans hwoff) (by decide)
      · by_cases hjr : j = r
        · subst hjr
          have hpr := hrt.2.2.2.2.2.2
          cases hph : (g t).ph j with
          | idle => trivial
          | moving y => rw [PhR, hph] at hpr; exact hpr.1 hroff
          | looked Fr τ cf =>
            rw [PhR, hph] at hpr
            rcases hpr with ⟨a, _, b⟩ | ⟨hrc', _, _⟩
            · exact ⟨by rw [hroff]; exact a, b⟩
            · exact absurd (hrc'.symm.trans hroff) (by decide)
        · exact (hrt.2.1 j hjw hjr).2.2
    obtain ⟨t', ht', hl, hn⟩ := uniqueLeftmost_to_leader phaseTwo form F hF hcard hrun hax hinj w hleft hall_off hnoop
    exact ⟨t', le_trans ht ht', hl, hn⟩
  by_contra hno
  have hrc : ∀ t, tA ≤ t → ResetInv (runRule phaseTwo form F) p₀ w r x x' (g t) → (g t).lt r = candidate := by
    intro t ht hrt
    rcases hrt.2.2.2.1 with hc | ho
    · exact hc
    · exact absurd (hfinish t ht hrt ho) hno
  have hR : ∀ k, ResetInv (runRule phaseTwo form F) p₀ w r x x' (g (tA + k)) := by
    intro k
    induction k with
    | zero => simpa using hinv
    | succ k ih =>
      rw [show tA + (k + 1) = tA + k + 1 by omega, hrun.step (tA + k)]
      exact step_resetInv phaseTwo form F hF hp₀ hx' hC₀ hL'_ne ih (hrc _ (by omega) ih)
        (fr (tA + k)) (hax (tA + k)) (tr (tA + k)) (ev (tA + k))
  have hR' : ∀ t, tA ≤ t → ResetInv (runRule phaseTwo form F) p₀ w r x x' (g t) := fun t ht => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; exact hR k
  -- Step 1: w computes from a fresh Look at l_w ≥ tA, turning w's light to off!
  obtain ⟨lw, cw, hlw_ge, hlw_lt, hphw, hevw⟩ := activity hrun w tA
  have hwoff_cw1 : (g (cw + 1)).lt w = off := by
    rw [light_after hrun hphw hevw]
    have hsl := resetInv_safeSep hx' (hR' lw hlw_ge)
    rw [safeSep_view_w phaseTwo form F hF hp₀ hx' hC₀ hsl (hax lw w) (hrc lw hlw_ge (hR' lw hlw_ge))]
  -- Once w is off, w stays off forever (while ResetInv holds)!
  have hwoff_all : ∀ t, cw + 1 ≤ t → (g t).lt w = off := by
    intro t ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    clear ht
    induction d with
    | zero => simpa using hwoff_cw1
    | succ d ih =>
      have hrt := hR' (cw + 1 + d) (by omega)
      rw [show cw + 1 + (d + 1) = cw + 1 + d + 1 by omega, hrun.step (cw + 1 + d)]
      cases he : ev (cw + 1 + d) with
      | idle => exact ih
      | look i => dsimp [gstep]; cases (g (cw + 1 + d)).ph i <;> exact ih
      | progress i q => dsimp [gstep]; cases (g (cw + 1 + d)).ph i with | moving _ => dsimp only; split_ifs <;> exact ih | _ => exact ih
      | arrive i => dsimp [gstep]; cases (g (cw + 1 + d)).ph i <;> exact ih
      | compute i =>
        dsimp [gstep]
        cases hpi : (g (cw + 1 + d)).ph i with
        | idle => exact ih
        | moving _ => exact ih
        | looked Fr τ cf =>
          by_cases hiw : i = w
          · subst hiw
            have hpw := hrt.2.2.2.2.2.1; rw [PhW, hpi] at hpw
            rcases hpw with ⟨a, _⟩ | ⟨hwc, _, _⟩
            · simp [Function.update_self, a]
            · exact absurd (hwc.symm.trans ih) (by decide)
          · simp [Function.update_of_ne (Ne.symm hiw), ih]
  -- Step 2: r computes from a fresh Look at l_r ≥ cw + 1, turning r's light to off!
  obtain ⟨lr, cr, hlr_ge, hlr_lt, hphr, hevr⟩ := activity hrun r (cw + 1)
  have hroff_cr1 : (g (cr + 1)).lt r = off := by
    rw [light_after hrun hphr hevr]
    have hsl := resetInv_safeSep hx' (hR' lr (by omega))
    rw [safeSep_view_r phaseTwo form F hF hx' hC₀ hsl (hax lr r) (hrc lr (by omega) (hR' lr (by omega))),
      if_pos (hwoff_all lr hlr_ge)]
  exact (by decide : candidate ≠ off) ((hrc (cr + 1) (by omega) (hR' (cr + 1) (by omega))).symm.trans hroff_cr1)


/-! ### 6. Stage S: Symmetry Resolution (`a, b` light `symmetry` → `k` on `K0` moves left → Leader) -/


open Classical in
theorem PhaseTwo.sym_mirror_openSeg {K0 : ℝ} {p q r : P}
    (h : r ∈ openSegment ℝ p q) :
    (!₂[2 * K0 - r 0, r 1] : P) ∈ openSegment ℝ !₂[2 * K0 - p 0, p 1] !₂[2 * K0 - q 0, q 1] := by
  obtain ⟨α, β, hα, hβ, hab, hr⟩ := h
  refine ⟨α, β, hα, hβ, hab, ?_⟩
  ext i; fin_cases i
  · change α * (2 * K0 - p 0) + β * (2 * K0 - q 0) = 2 * K0 - r 0
    have h0 := congrArg (fun u : P => u 0) hr
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
    have h2 : α * (2 * K0) + β * (2 * K0) = 2 * K0 := by rw [← add_mul, hab, one_mul]
    have h3 : α * (2 * K0 - p 0) + β * (2 * K0 - q 0) = α * (2 * K0) + β * (2 * K0) - (α * p 0 + β * q 0) := by ring
    rw [← h0]; linarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 := congrArg (fun u : P => u 1) hr
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
    exact h1

open Classical in
/-- Shared helper: in a state where `a, b` are on column `x` with lights in `{candidate, symmetry}`,
and all `j ∈ C₀` are at `p₀ j` (`≥ x' > x`) with light `off`, `nearestRight` from `a` or `b`
is the local image of `L'`. -/
theorem PhaseTwo.col_L'_eq {n : ℕ} {p₀ : Config n} {a b : Fin n} {x x' : ℝ}
    (hp₀ : Function.Injective p₀) (hx' : x < x') (hC₀ : ∀ j, j ≠ a → j ≠ b → x' ≤ p₀ j 1)
    {cf : OSnap n (Fin 6)} (hposa : (cf a).1 1 = x) (hposb : (cf b).1 1 = x)
    (hposC : ∀ j, j ≠ a → j ≠ b → (cf j).1 = p₀ j)
    (hL'_ne : ∃ u, u ≠ a ∧ u ≠ b ∧ p₀ u 1 = x')
    {Fr : Frame} (hFr : AxF Fr) {i : Fin n} (hi : i = a ∨ i = b) :
    nearestRight (oview .unlimited (opaqueSight n) Fr cf i) =
      (Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x')).image (fun j => Fr.toLocal (p₀ j)) := by
  set v := oview .unlimited (opaqueSight n) Fr cf i
  have hpi1 : (cf i).1 1 = x := by rcases hi with rfl | rfl <;> assumption
  have hown : v.own = Fr.toLocal (cf i).1 := rfl
  have hvis_L' : ∀ j, j ≠ a → j ≠ b → p₀ j 1 = x' → SeesOpaque (fun l => (cf l).1) i j := by
    intro j hja hjb hj1 l hli hlj hmem
    obtain ⟨β, hβ0, hβ1, hcoord⟩ := openSeg_coord hmem
    have hc1 := hcoord 1
    dsimp only at hc1
    rw [hpi1, hposC j hja hjb, hj1] at hc1
    by_cases hla : l = a
    · subst hla; rw [hposa] at hc1; nlinarith
    · by_cases hlb : l = b
      · subst hlb; rw [hposb] at hc1; nlinarith
      · rw [hposC l hla hlb] at hc1; have := hC₀ l hla hlb; nlinarith
  obtain ⟨u, hua, hub, hu1⟩ := hL'_ne
  have hui : u ≠ i := by rcases hi with rfl | rfl <;> assumption
  ext q
  simp only [nearestRight, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hqop, hqgt⟩, hqmin⟩
    have hqseen : q ∈ (show Finset P from v.seen) := (Finset.mem_erase.1 hqop).2
    have hqne : q ≠ v.own := (Finset.mem_erase.1 hqop).1
    rw [mem_seen] at hqseen
    rcases hqseen with rfl | ⟨k, hkin, rfl⟩
    · exact absurd rfl hqne
    · have hki : k ≠ i := ((mem_inSight_unlimited _ i k).1 hkin).1
      have hka : k ≠ a := by
        rintro rfl; rw [hown, loc1_lt_iff hFr, hpi1, hposa] at hqgt; exact lt_irrefl _ hqgt
      have hkb : k ≠ b := by
        rintro rfl; rw [hown, loc1_lt_iff hFr, hpi1, hposb] at hqgt; exact lt_irrefl _ hqgt
      have humem : Fr.toLocal (p₀ u) ∈ otherPositions v ∧ v.own 1 < (Fr.toLocal (p₀ u)) 1 := by
        refine ⟨Finset.mem_erase.2 ⟨?_, ?_⟩, ?_⟩
        · rw [hown]; intro heq
          have := congrArg (fun r : P => r 1) (toLocal_inj Fr heq); linarith
        · rw [mem_seen]
          exact Or.inr ⟨u, (mem_inSight_unlimited _ i u).2 ⟨hui, hvis_L' u hua hub hu1⟩,
            by rw [hposC u hua hub]⟩
        · rw [hown, loc1_lt_iff hFr, hpi1, hu1]; exact hx'
      have hkle : (Fr.toLocal (cf k).1) 1 ≤ (Fr.toLocal (p₀ u)) 1 := hqmin _ humem
      rw [loc1_le_iff hFr, hposC k hka hkb, hu1] at hkle
      exact ⟨k, ⟨hka, hkb, le_antisymm hkle (hC₀ k hka hkb)⟩, by rw [hposC k hka hkb]⟩
  · rintro ⟨k, ⟨hka, hkb, hk1⟩, rfl⟩
    have hki : k ≠ i := by rcases hi with rfl | rfl <;> assumption
    have hkop : Fr.toLocal (p₀ k) ∈ otherPositions v := by
      refine Finset.mem_erase.2 ⟨?_, ?_⟩
      · rw [hown]; intro heq
        have := congrArg (fun r : P => r 1) (toLocal_inj Fr heq); linarith
      · rw [mem_seen]
        exact Or.inr ⟨k, (mem_inSight_unlimited _ i k).2 ⟨hki, hvis_L' k hka hkb hk1⟩,
          by rw [hposC k hka hkb]⟩
    refine ⟨⟨hkop, ?_⟩, ?_⟩
    · rw [hown, loc1_lt_iff hFr, hpi1, hk1]; exact hx'
    · intro r hr
      have hrop := hr.1
      have hrseen : r ∈ (show Finset P from v.seen) := (Finset.mem_erase.1 hrop).2
      have hrne : r ≠ v.own := (Finset.mem_erase.1 hrop).1
      rw [mem_seen] at hrseen
      rcases hrseen with rfl | ⟨m, hmin, rfl⟩
      · exact absurd rfl hrne
      · have hgt := hr.2
        rw [hown, loc1_lt_iff hFr, hpi1] at hgt
        have hma : m ≠ a := fun h => by subst h; linarith
        have hmb : m ≠ b := fun h => by subst h; linarith
        rw [loc1_le_iff hFr, hposC m hma hmb, hk1]
        exact hC₀ m hma hmb

open Classical in
/-- Mean of `nearestRight` in local coordinates equals `Fr.scale * (Fr.R 0 0 * (K0 - Fr.origin 0))`. -/
theorem PhaseTwo.col_K0_loc {n : ℕ} {p₀ : Config n} {a b : Fin n} {x' K0 : ℝ}
    (hp₀ : Function.Injective p₀)
    (hL'_ne : ∃ u, u ≠ a ∧ u ≠ b ∧ p₀ u 1 = x')
    (hK0 : K0 = (∑ j ∈ Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x'), p₀ j 0) /
      ((Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x')).card : ℝ))
    {Fr : Frame} (hFr : AxF Fr) :
    let L'_g := Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x')
    let L' := L'_g.image (fun j => Fr.toLocal (p₀ j))
    (∑ q ∈ L', q 0) / (L'.card : ℝ) = Fr.scale * (Fr.R 0 0 * (K0 - Fr.origin 0)) := by
  intro L'_g L'
  have hne : L'_g.Nonempty := by
    obtain ⟨u, hua, hub, hu1⟩ := hL'_ne; exact ⟨u, by simp [L'_g, hua, hub, hu1]⟩
  have hinj : Set.InjOn (fun j => Fr.toLocal (p₀ j)) L'_g := fun _ _ _ _ h => hp₀ (toLocal_inj Fr h)
  have hcard_pos : (0 : ℝ) < (L'_g.card : ℝ) := Nat.cast_pos.2 hne.card_pos
  rw [Finset.sum_image hinj, Finset.card_image_of_injOn hinj]
  have hsum : ∑ k ∈ L'_g, (Fr.toLocal (p₀ k)) 0 =
      Fr.scale * (Fr.R 0 0 * ((∑ k ∈ L'_g, p₀ k 0) - (L'_g.card : ℝ) * Fr.origin 0)) := by
    simp_rw [loc0 hFr]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, hK0]; field_simp [hcard_pos.ne']; ring

/-! #### Sub-stage S23: Both `a, b` at mirror positions on `x` with light `symmetry` → `k` moves left → Leader -/

open Classical in
noncomputable def PhaseTwo.Sym23Inv {n : ℕ} (rule : Rule n) (p₀ : Config n) (a b k : Fin n)
    (x K0 pa0 : ℝ) (g : GS n (Fin 6)) : Prop :=
  g.pos a = !₂[pa0, x] ∧
  g.pos b = !₂[2 * K0 - pa0, x] ∧
  (∀ j, j ≠ a → j ≠ b → j ≠ k → g.pos j = p₀ j ∧ g.lt j = off ∧ NoopPh rule g j) ∧
  g.pos k 0 = K0 ∧
  2 * x - p₀ k 1 ≤ g.pos k 1 ∧
  g.pos k 1 ≤ p₀ k 1 ∧
  g.lt k = off ∧
  (g.lt a = symmetry ∨ (g.lt a = off ∧ g.pos k 1 < x)) ∧
  (g.lt b = symmetry ∨ (g.lt b = off ∧ g.pos k 1 < x)) ∧
  (match g.ph a with
    | .idle => True
    | .moving y => y = g.pos a
    | .looked Fr _ cf =>
        let out := rule (oview .unlimited (opaqueSight n) Fr cf a)
        (out.1 = g.lt a ∨ (out.1 = off ∧ g.pos k 1 < x)) ∧ Fr.toGlobal out.2 = g.pos a) ∧
  (match g.ph b with
    | .idle => True
    | .moving y => y = g.pos b
    | .looked Fr _ cf =>
        let out := rule (oview .unlimited (opaqueSight n) Fr cf b)
        (out.1 = g.lt b ∨ (out.1 = off ∧ g.pos k 1 < x)) ∧ Fr.toGlobal out.2 = g.pos b) ∧
  (match g.ph k with
    | .idle => g.pos k 1 = p₀ k 1 ∨ g.pos k 1 < x
    | .moving y => (y = g.pos k ∧ (g.pos k 1 = p₀ k 1 ∨ g.pos k 1 < x)) ∨ y = !₂[K0, 2 * x - p₀ k 1]
    | .looked Fr _ cf =>
        let out := rule (oview .unlimited (opaqueSight n) Fr cf k)
        out.1 = off ∧ ((Fr.toGlobal out.2 = g.pos k ∧ (g.pos k 1 = p₀ k 1 ∨ g.pos k 1 < x)) ∨
          (g.pos k 1 = p₀ k 1 ∧ Fr.toGlobal out.2 = !₂[K0, 2 * x - p₀ k 1])))

open Classical in
theorem PhaseTwo.sym23_inj {n : ℕ} {rule : Rule n} {p₀ : Config n} {a b k : Fin n} {x x' K0 pa0 : ℝ}
    {g : GS n (Fin 6)} (hp₀ : Function.Injective p₀) (hab : a ≠ b) (hka : k ≠ a) (hkb : k ≠ b)
    (hx' : x < x') (hC₀ : ∀ j, j ≠ a → j ≠ b → x' ≤ p₀ j 1) (hpa0 : pa0 ≠ K0)
    (hk0 : p₀ k 0 = K0) (hk_min : ∀ j, j ≠ a → j ≠ b → p₀ j 0 = K0 → p₀ k 1 ≤ p₀ j 1)
    (hinv : Sym23Inv rule p₀ a b k x K0 pa0 g) : Function.Injective g.pos := by
  obtain ⟨hpa, hpb, hC, hk0g, hkge, hkle, _, _, _, _, _, _⟩ := hinv
  have hne_ab : g.pos a 0 ≠ g.pos b 0 := by
    rw [hpa, hpb]; simp only [Matrix.cons_val_zero]; intro h; apply hpa0; linarith
  have hne_ak : g.pos a 0 ≠ g.pos k 0 := by
    rw [hpa, hk0g]; simp only [Matrix.cons_val_zero]; exact hpa0
  have hne_bk : g.pos b 0 ≠ g.pos k 0 := by
    rw [hpb, hk0g]; simp only [Matrix.cons_val_zero]; intro h; apply hpa0; linarith
  have ha1 : g.pos a 1 = x := by rw [hpa]; simp
  have hb1 : g.pos b 1 = x := by rw [hpb]; simp
  intro i j hij
  have h0 : g.pos i 0 = g.pos j 0 := congrArg (fun q : P => q 0) hij
  have h1 : g.pos i 1 = g.pos j 1 := congrArg (fun q : P => q 1) hij
  by_cases hia : i = a
  · subst hia
    by_cases hja : j = i; · exact hja.symm
    by_cases hjb : j = b; · subst hjb; exact absurd h0 hne_ab
    by_cases hjk : j = k; · subst hjk; exact absurd h0 hne_ak
    rw [(hC j hja hjb hjk).1, ha1] at h1; linarith [hC₀ j hja hjb]
  · by_cases hib : i = b
    · subst hib
      by_cases hja : j = a; · subst hja; exact absurd h0.symm hne_ab
      by_cases hjb : j = i; · exact hjb.symm
      by_cases hjk : j = k; · subst hjk; exact absurd h0 hne_bk
      rw [(hC j hja hjb hjk).1, hb1] at h1; linarith [hC₀ j hja hjb]
    · by_cases hik : i = k
      · subst hik
        by_cases hja : j = a; · subst hja; exact absurd h0.symm hne_ak
        by_cases hjb : j = b; · subst hjb; exact absurd h0.symm hne_bk
        by_cases hjk : j = i; · exact hjk.symm
        rw [(hC j hja hjb hjk).1] at h0 h1
        have hkj_le : p₀ i 1 ≤ p₀ j 1 := hk_min j hja hjb (h0.symm.trans hk0g)
        have hkj_eq : p₀ j 1 = p₀ i 1 := le_antisymm (h1 ▸ hkle) hkj_le
        exact (hp₀ (by
          ext m; fin_cases m
          · exact h0.symm.trans (hk0g.trans hk0.symm)
          · exact hkj_eq)).symm
      · by_cases hja : j = a
        · subst hja; rw [(hC i hia hib hik).1, ha1] at h1; linarith [hC₀ i hia hib]
        · by_cases hjb : j = b
          · subst hjb; rw [(hC i hia hib hik).1, hb1] at h1; linarith [hC₀ i hia hib]
          · by_cases hjk : j = k
            · subst hjk; rw [(hC i hia hib hik).1] at h0 h1
              have hki_le : p₀ j 1 ≤ p₀ i 1 := hk_min i hia hib (h0.trans hk0g)
              have hki_eq : p₀ i 1 = p₀ j 1 := le_antisymm (h1.symm ▸ hkle) hki_le
              exact absurd (hp₀ (by
                ext m; fin_cases m
                · exact h0.trans (hk0g.trans hk0.symm)
                · exact hki_eq)) hik
            · rw [(hC i hia hib hik).1, (hC j hja hjb hjk).1] at hij; exact hp₀ hij

open Classical in
theorem PhaseTwo.sym23_no_leader_no_cand {n : ℕ} {rule : Rule n} {p₀ : Config n} {a b k : Fin n}
    {x K0 pa0 : ℝ} {g : GS n (Fin 6)} (hinv : Sym23Inv rule p₀ a b k x K0 pa0 g)
    (Fr : Frame) (i : Fin n) :
    ¬ hasColour (oview .unlimited (opaqueSight n) Fr (cur g) i) leader ∧
    ∀ q ∈ (show Finset (P × Fin 6) from (oview .unlimited (opaqueSight n) Fr (cur g) i).othersLights),
      q.2 = symmetry ∨ q.2 = off := by
  obtain ⟨_, _, hC, _, _, _, hlk, hla, hlb, _, _, _⟩ := hinv
  have hlt : ∀ m, g.lt m = symmetry ∨ g.lt m = off := by
    intro m
    by_cases hma : m = a; · subst hma; rcases hla with h | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
    by_cases hmb : m = b; · subst hmb; rcases hlb with h | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
    by_cases hmk : m = k; · subst hmk; exact Or.inr hlk
    exact Or.inr (hC m hma hmb hmk).2.1
  have hmem : ∀ q ∈ (show Finset (P × Fin 6) from (oview .unlimited (opaqueSight n) Fr (cur g) i).othersLights),
      q.2 = symmetry ∨ q.2 = off := by
    intro q hq
    rw [mem_othersLights] at hq
    rcases hq with rfl | ⟨m, _, rfl⟩ <;> exact hlt _
  refine ⟨?_, hmem⟩
  rintro ⟨q, hq, hql⟩
  rcases hmem q hq with h | h <;> rw [h] at hql <;> exact absurd hql (by decide)

open Classical in
theorem PhaseTwo.sym23_view_ab {n : ℕ} (form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    {p₀ : Config n} {a b k : Fin n} {x x' K0 pa0 : ℝ} {g : GS n (Fin 6)}
    (hx' : x < x') (hC₀ : ∀ j, j ≠ a → j ≠ b → x' ≤ p₀ j 1)
    (hinv : Sym23Inv (runRule phaseTwoRule form F) p₀ a b k x K0 pa0 g)
    {Fr : Frame} (hFr : AxF Fr) {i : Fin n} (hi : i = a ∨ i = b) (his : g.lt i = symmetry) :
    runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr (cur g) i) =
      (if g.pos k 1 < x then off else symmetry, Fr.toLocal (g.pos i)) := by
  set v := oview .unlimited (opaqueSight n) Fr (cur g) i
  have hown : v.own = Fr.toLocal (g.pos i) := rfl
  have hlti : v.ownLight = some symmetry := by simp [v, oview, cur, his]
  have ⟨hnl, _⟩ := sym23_no_leader_no_cand hinv Fr i
  have hp2 : usePhaseTwo v := Or.inl ⟨(v.own, symmetry), by
    rw [mem_othersLights]; exact Or.inl (by simp [v, oview, cur, his]), rfl⟩
  have hnd : v.ownLight ≠ some done := by rw [hlti]; decide
  rw [runRule_r0, dispatch_phaseTwo phaseTwoRule form F hF v hnd hnl hp2]
  unfold phaseTwoRule
  simp only [r0, hlti, Option.getD_some, ↓reduceIte]
  obtain ⟨hpa, hpb, hC, _, _, _, hlk, _, _, _, _, _⟩ := hinv
  have hi1 : g.pos i 1 = x := by rcases hi with rfl | rfl <;> [rw [hpa]; rw [hpb]] <;> simp
  have hki : k ≠ i := by
    intro h; subst h; exact absurd (his.symm.trans hlk) (by decide)
  by_cases hkx : g.pos k 1 < x
  · rw [if_pos hkx]
    have hsee_k : SeesOpaque g.pos i k := by
      intro l hli hlk' hmem
      obtain ⟨β, hβ0, hβ1, hcoord⟩ := openSeg_coord hmem
      have hc1 := hcoord 1; rw [hi1] at hc1
      by_cases hla : l = a
      · subst hla; rw [hpa] at hc1; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc1; nlinarith
      · by_cases hlb : l = b
        · subst hlb; rw [hpb] at hc1; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc1; nlinarith
        · rw [(hC l hla hlb hlk').1] at hc1; have := hC₀ l hla hlb; nlinarith
    have hex : ∃ q ∈ (show Finset (P × Fin 6) from v.othersLights), q.2 = off ∧ q.1 1 < v.own 1 := by
      refine ⟨(Fr.toLocal (g.pos k), off), ?_, rfl, ?_⟩
      · rw [mem_othersLights]
        exact Or.inr ⟨k, (mem_inSight_unlimited _ i k).2 ⟨hki, hsee_k⟩, by simp [cur, hlk]⟩
      · rw [hown, loc1_lt_iff hFr, hi1]; exact hkx
    rw [if_pos hex]; exact Prod.ext rfl hown
  · rw [if_neg hkx]
    have hnex : ¬ ∃ q ∈ (show Finset (P × Fin 6) from v.othersLights), q.2 = off ∧ q.1 1 < v.own 1 := by
      rintro ⟨q, hq, _, hqlt⟩
      rw [mem_othersLights] at hq
      rcases hq with rfl | ⟨m, hmin, rfl⟩
      · exact lt_irrefl _ hqlt
      · dsimp only [cur] at hqlt; rw [hown, loc1_lt_iff hFr, hi1] at hqlt
        by_cases hma : m = a; · subst hma; rw [hpa] at hqlt; simp at hqlt
        by_cases hmb : m = b; · subst hmb; rw [hpb] at hqlt; simp at hqlt
        by_cases hmk : m = k; · subst hmk; exact hkx hqlt
        rw [(hC m hma hmb hmk).1] at hqlt; linarith [hC₀ m hma hmb]
    rw [if_neg hnex]; unfold stay
    simp only [hlti, Option.getD_some]; exact Prod.ext rfl hown

open Classical in
theorem PhaseTwo.sym23_view_other {n : ℕ} (form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    {p₀ : Config n} {a b k : Fin n} {x x' K0 pa0 : ℝ} {g : GS n (Fin 6)}
    (hp₀ : Function.Injective p₀) (hab : a ≠ b) (hka : k ≠ a) (hkb : k ≠ b)
    (hx' : x < x') (hC₀ : ∀ j, j ≠ a → j ≠ b → x' ≤ p₀ j 1) (hpa0 : pa0 ≠ K0)
    (hk0 : p₀ k 0 = K0) (hk_min : ∀ j, j ≠ a → j ≠ b → p₀ j 0 = K0 → p₀ k 1 ≤ p₀ j 1)
    (hinv : Sym23Inv (runRule phaseTwoRule form F) p₀ a b k x K0 pa0 g)
    {Fr : Frame} (hFr : AxF Fr) {j : Fin n} (hja : j ≠ a) (hjb : j ≠ b) (hjk : j ≠ k) :
    runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr (cur g) j) =
      (off, Fr.toLocal (p₀ j)) := by
  set v := oview .unlimited (opaqueSight n) Fr (cur g) j
  have hposj : g.pos j = p₀ j := (hinv.2.2.1 j hja hjb hjk).1
  have hltj : g.lt j = off := (hinv.2.2.1 j hja hjb hjk).2.1
  have hown : v.own = Fr.toLocal (p₀ j) := by simp [v, oview, cur, hposj]
  have hownlt : v.ownLight = some off := by simp [v, oview, cur, hltj]
  have ⟨hnl, hmem_lt⟩ := sym23_no_leader_no_cand hinv Fr j
  have hnd : v.ownLight ≠ some done := by rw [hownlt]; decide
  have hinj := sym23_inj hp₀ hab hka hkb hx' hC₀ hpa0 hk0 hk_min hinv
  obtain ⟨hpa, hpb, hC, hk0g, hkge, hkle, hlk, hla, hlb, _, _, _⟩ := hinv
  by_cases hp2 : usePhaseTwo v
  · rw [runRule_r0, dispatch_phaseTwo phaseTwoRule form F hF v hnd hnl hp2]
    have get_ab : ∀ r ∈ (show Finset (P × Fin 6) from v.othersLights), r.2 = symmetry →
        r.1 = Fr.toLocal !₂[pa0, x] ∨ r.1 = Fr.toLocal !₂[2 * K0 - pa0, x] := by
      intro r hr hrs
      rw [mem_othersLights] at hr
      rcases hr with rfl | ⟨m, _, rfl⟩
      · exact absurd (hltj.symm.trans hrs) (by decide)
      · by_cases hma : m = a; · subst hma; left; simp [cur, hpa]
        by_cases hmb : m = b; · subst hmb; right; simp [cur, hpb]
        by_cases hmk : m = k; · subst hmk; exact absurd (hlk.symm.trans hrs) (by decide)
        exact absurd ((hC m hma hmb hmk).2.1.symm.trans hrs) (by decide)
    by_cases hsym : ∃ p ∈ (show Finset (P × Fin 6) from (r0 v).othersLights),
        ∃ q ∈ (show Finset (P × Fin 6) from (r0 v).othersLights),
          p.2 = symmetry ∧ q.2 = symmetry ∧ p.1 ≠ q.1 ∧ p.1 1 = q.1 1 ∧ p.1 1 < (r0 v).own 1
    · rw [phaseTwoRule_off_two F (r0 v) hownlt hsym (xL := Fr.scale * (x - Fr.origin 1))
        (m := Fr.scale * (Fr.R 0 0 * (K0 - Fr.origin 0)))]
      · rw [if_neg]
        · exact Prod.ext rfl hown
        · rintro ⟨h1, h2, _⟩
          have hj0 : p₀ j 0 = K0 := by
            rw [show (r0 v).own = Fr.toLocal (p₀ j) from hown, loc0 hFr] at h1
            have h2' := mul_left_cancel₀ Fr.scale_pos.ne' h1
            rcases axF_sign hFr with hs | hs <;> rw [hs] at h2' <;> linarith
          have hkj_le : p₀ k 1 ≤ p₀ j 1 := hk_min j hja hjb hj0
          have hkj_lt : g.pos k 1 < p₀ j 1 := by
            by_contra hge
            have heq1 : p₀ j 1 = p₀ k 1 := le_antisymm (by linarith) hkj_le
            exact hjk (hp₀ (by ext m; fin_cases m <;> [exact hj0.trans hk0.symm; exact heq1]))
          obtain ⟨l, hlj, hsee, hseg⟩ := near_visible g.pos hinj j k (Ne.symm hjk)
          have hlne : g.pos l ≠ g.pos j := fun h => hlj (hinj h)
          obtain ⟨β, hβ0, _, hcoord⟩ := seg_coord hseg hlne
          have hl0 : g.pos l 0 = K0 := by
            have hc0 := hcoord 0; rw [hposj, hj0, hk0g] at hc0; linarith
          have hl1 : g.pos l 1 < p₀ j 1 := by
            have hc1 := hcoord 1; rw [hposj] at hc1; nlinarith
          have hlm : Fr.toLocal (g.pos l) ∈ otherPositions (r0 v) := by
            refine Finset.mem_erase.2 ⟨?_, ?_⟩
            · rw [show (r0 v).own = Fr.toLocal (p₀ j) from hown]; intro heq
              exact hlne (by rw [hposj]; exact toLocal_inj Fr heq)
            · change _ ∈ (show Finset P from v.seen); rw [mem_seen]
              exact Or.inr ⟨l, (mem_inSight_unlimited _ j l).2 ⟨hlj, hsee⟩, rfl⟩
          have hle_j := h2 (Fr.toLocal (g.pos l)) hlm (by rw [loc0 hFr, hl0])
          rw [show (r0 v).own = Fr.toLocal (p₀ j) from hown, loc1_le_iff hFr] at hle_j; linarith
      · intro p hp q hq hps hqs hpq _
        rcases get_ab p hp hps with hp1 | hp1 <;> rcases get_ab q hq hqs with hq1 | hq1
        · exact absurd (hp1.trans hq1.symm) hpq
        · refine ⟨by rw [hp1, loc1 hFr]; simp, by rw [hp1, hq1, loc0 hFr, loc0 hFr]; simp; ring⟩
        · refine ⟨by rw [hp1, loc1 hFr]; simp, by rw [hp1, hq1, loc0 hFr, loc0 hFr]; simp; ring⟩
        · exact absurd (hp1.trans hq1.symm) hpq
    · rw [phaseTwoRule_off_no_two F (r0 v) hownlt hsym]
      exact Prod.ext rfl hown
  · -- ¬ usePhaseTwo v: j sees no symmetry robot! So j runs phaseOne.
    -- Take nearest visible robot on segment j -- a (or j -- k): it has coord 1 < j.1 and light off!
    rw [runRule_r0, dispatch_phaseOne phaseTwoRule form F hF v hnd hnl hp2]
    have hno_sym : ∀ q ∈ (show Finset (P × Fin 6) from v.othersLights), q.2 = off := by
      intro q hq
      rcases hmem_lt q hq with hs | ho
      · exact absurd (Or.inl ⟨q, hq, hs⟩) hp2
      · exact ho
    obtain ⟨l, hlj, hsee, hseg⟩ := near_visible g.pos hinj j a (Ne.symm hja)
    have hlne : g.pos l ≠ g.pos j := fun h => hlj (hinj h)
    obtain ⟨β, hβ0, _, hcoord⟩ := seg_coord hseg hlne
    have hl1 : g.pos l 1 < p₀ j 1 := by
      have hc1 := hcoord 1; rw [hposj, hpa] at hc1
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc1
      nlinarith [hC₀ j hja hjb]
    have hmem_l : (Fr.toLocal (g.pos l), g.lt l) ∈ (show Finset (P × Fin 6) from v.othersLights) := by
      rw [mem_othersLights]; exact Or.inr ⟨l, (mem_inSight_unlimited _ j l).2 ⟨hlj, hsee⟩, rfl⟩
    have hseen_l : Fr.toLocal (g.pos l) ∈ otherPositions v := by
      refine Finset.mem_erase.2 ⟨?_, ?_⟩
      · rw [hown]; intro heq; exact hlne (by rw [hposj]; exact toLocal_inj Fr heq)
      · rw [mem_seen]; exact Or.inr ⟨l, (mem_inSight_unlimited _ j l).2 ⟨hlj, hsee⟩, rfl⟩
    have hlt_l : (Fr.toLocal (g.pos l)) 1 < v.own 1 := by
      rw [hown, loc1_lt_iff hFr]; exact hl1
    have := phaseOne_stay_of_left_off (r0 v) hownlt _ hmem_l hseen_l hlt_l (hno_sym _ hmem_l)
    simpa [r0, hown] using this

open Classical in
theorem PhaseTwo.sym23_view_k {n : ℕ} (form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    {p₀ : Config n} {a b k : Fin n} {x x' K0 pa0 : ℝ} {g : GS n (Fin 6)}
    (hp₀ : Function.Injective p₀) (hab : a ≠ b) (hka : k ≠ a) (hkb : k ≠ b)
    (hx' : x < x') (hC₀ : ∀ j, j ≠ a → j ≠ b → x' ≤ p₀ j 1) (hpa0 : pa0 ≠ K0)
    (hk0 : p₀ k 0 = K0) (hk_min : ∀ j, j ≠ a → j ≠ b → p₀ j 0 = K0 → p₀ k 1 ≤ p₀ j 1)
    (hC₀_sym : ∀ j, j ≠ a → j ≠ b → ∃ j', j' ≠ a ∧ j' ≠ b ∧ p₀ j' 0 = 2 * K0 - p₀ j 0 ∧ p₀ j' 1 = p₀ j 1)
    (hfull_a : ∀ j, j ≠ a → j ≠ b → ∀ l, l ≠ a → l ≠ b → l ≠ j → p₀ l ∉ openSegment ℝ !₂[pa0, x] (p₀ j))
    (hinv : Sym23Inv (runRule phaseTwoRule form F) p₀ a b k x K0 pa0 g)
    (hsym_any : g.lt a = symmetry ∨ g.lt b = symmetry)
    (hk_pos : g.pos k 1 = p₀ k 1 ∨ g.pos k 1 < x)
    {Fr : Frame} (hFr : AxF Fr) :
    let out := runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr (cur g) k)
    out.1 = off ∧
    (Fr.toGlobal out.2 = g.pos k ∨ Fr.toGlobal out.2 = !₂[K0, 2 * x - p₀ k 1]) ∧
    (g.pos k 1 = p₀ k 1 → g.lt a = symmetry → g.lt b = symmetry →
      Fr.toGlobal out.2 = !₂[K0, 2 * x - p₀ k 1]) ∧
    (g.pos k 1 < x → Fr.toGlobal out.2 = g.pos k) := by
  set v := oview .unlimited (opaqueSight n) Fr (cur g) k
  have hown : v.own = Fr.toLocal (g.pos k) := rfl
  have hownlt : v.ownLight = some off := by simp [v, oview, cur, hinv.2.2.2.2.2.2.1]
  have ⟨hnl, _⟩ := sym23_no_leader_no_cand hinv Fr k
  have hnd : v.ownLight ≠ some done := by rw [hownlt]; decide
  obtain ⟨hpa, hpb, hC, hk0g, hkge, hkle, hlk, hla, hlb, _, _, _⟩ := hinv
  have hsee_a_of_lt : g.pos k 1 < x → SeesOpaque g.pos k a := by
    intro hkx l hlk' hla' hmem
    obtain ⟨β, hβ0, hβ1, hcoord⟩ := openSeg_coord hmem
    have hc1 := hcoord 1; rw [hpa] at hc1; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc1
    by_cases hlb' : l = b
    · subst hlb'; rw [hpb] at hc1; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc1; nlinarith
    · rw [(hC l hla' hlb' hlk').1] at hc1; have := hC₀ l hla' hlb'; nlinarith
  have hsee_b_of_lt : g.pos k 1 < x → SeesOpaque g.pos k b := by
    intro hkx l hlk' hlb' hmem
    obtain ⟨β, hβ0, hβ1, hcoord⟩ := openSeg_coord hmem
    have hc1 := hcoord 1; rw [hpb] at hc1; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc1
    by_cases hla' : l = a
    · subst hla'; rw [hpa] at hc1; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc1; nlinarith
    · rw [(hC l hla' hlb' hlk').1] at hc1; have := hC₀ l hla' hlb'; nlinarith
  have hsee_ab_of_eq : g.pos k 1 = p₀ k 1 → SeesOpaque g.pos k a ∧ SeesOpaque g.pos k b := by
    intro hkeq
    have hgk : g.pos k = p₀ k := by ext m; fin_cases m <;> [exact hk0g.trans hk0.symm; exact hkeq]
    have h1 : SeesOpaque g.pos k a := by
      apply seesOpaque_symm
      intro l hla' hlk' hmem
      rw [hpa, hgk] at hmem
      by_cases hlb' : l = b
      · subst hlb'; obtain ⟨β, hβ0, hβ1, hcoord⟩ := openSeg_coord hmem
        have hc1 := hcoord 1; rw [hpb] at hc1
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc1
        have := hC₀ k hka hkb; nlinarith
      · rw [(hC l hla' hlb' hlk').1] at hmem
        exact hfull_a k hka hkb l hla' hlb' hlk' hmem
    have h2 : SeesOpaque g.pos k b := by
      apply seesOpaque_symm
      intro l hlb' hlk' hmem
      rw [hpb, hgk] at hmem
      by_cases hla' : l = a
      · subst hla'; obtain ⟨β, hβ0, hβ1, hcoord⟩ := openSeg_coord hmem
        have hc1 := hcoord 1; rw [hpa] at hc1
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc1
        have := hC₀ k hka hkb; nlinarith
      · rw [(hC l hla' hlb' hlk').1] at hmem
        obtain ⟨l', hl'a, hl'b, hl'0, hl'1⟩ := hC₀_sym l hla' hlb'
        have hm := sym_mirror_openSeg (K0 := K0) hmem
        have heq_b : (!₂[2 * K0 - (!₂[2 * K0 - pa0, x] : P) 0, (!₂[2 * K0 - pa0, x] : P) 1] : P) = !₂[pa0, x] := by
          ext m; fin_cases m
          · change 2 * K0 - (2 * K0 - pa0) = pa0; ring
          · rfl
        have heq_k : (!₂[2 * K0 - p₀ k 0, p₀ k 1] : P) = p₀ k := by
          ext m; fin_cases m
          · change 2 * K0 - p₀ k 0 = p₀ k 0; linarith
          · rfl
        have heq_l : (!₂[2 * K0 - p₀ l 0, p₀ l 1] : P) = p₀ l' := by
          ext m; fin_cases m
          · exact hl'0.symm
          · exact hl'1.symm
        rw [heq_b, heq_k, heq_l] at hm
        have hl'k : l' ≠ k := by
          rintro rfl
          have hlk0 : p₀ l 0 = K0 := by linarith [hl'0, hk0]
          have hlk1 : p₀ l 1 = p₀ l' 1 := hl'1.symm
          exact hlk' (hp₀ (by
            ext m; fin_cases m
            · exact hlk0.trans hk0.symm
            · exact hlk1))
        exact hfull_a k hka hkb l' hl'a hl'b hl'k hm
    exact ⟨h1, h2⟩
  by_cases hp2 : usePhaseTwo v
  · rw [runRule_r0, dispatch_phaseTwo phaseTwoRule form F hF v hnd hnl hp2]
    have get_ab : ∀ r ∈ (show Finset (P × Fin 6) from v.othersLights), r.2 = symmetry →
        r.1 = Fr.toLocal !₂[pa0, x] ∨ r.1 = Fr.toLocal !₂[2 * K0 - pa0, x] := by
      intro r hr hrs
      rw [mem_othersLights] at hr
      rcases hr with rfl | ⟨m, _, rfl⟩
      · exact absurd (hlk.symm.trans hrs) (by decide)
      · by_cases hma : m = a; · subst hma; left; simp [cur, hpa]
        by_cases hmb : m = b; · subst hmb; right; simp [cur, hpb]
        by_cases hmk : m = k; · subst hmk; exact absurd (hlk.symm.trans hrs) (by decide)
        exact absurd ((hC m hma hmb hmk).2.1.symm.trans hrs) (by decide)
    by_cases hsym : ∃ p ∈ (show Finset (P × Fin 6) from (r0 v).othersLights),
        ∃ q ∈ (show Finset (P × Fin 6) from (r0 v).othersLights),
          p.2 = symmetry ∧ q.2 = symmetry ∧ p.1 ≠ q.1 ∧ p.1 1 = q.1 1 ∧ p.1 1 < (r0 v).own 1
    · rw [phaseTwoRule_off_two F (r0 v) hownlt hsym (xL := Fr.scale * (x - Fr.origin 1))
        (m := Fr.scale * (Fr.R 0 0 * (K0 - Fr.origin 0)))]
      · have hkx_gt : x < g.pos k 1 := by
          obtain ⟨p, hp, q, hq, hps, hqs, hpq, _, hplt⟩ := hsym
          have hp1_eq : p.1 1 = Fr.scale * (x - Fr.origin 1) := by
            rcases get_ab p hp hps with h | h <;> rw [h, loc1 hFr] <;> simp
          rw [hp1_eq, show (r0 v).own = Fr.toLocal (g.pos k) from hown, loc1 hFr] at hplt
          nlinarith [Fr.scale_pos]
        have hkeq : g.pos k 1 = p₀ k 1 := hk_pos.resolve_right (not_lt_of_gt hkx_gt)
        have hglob_dest : Fr.toGlobal !₂[(r0 v).own 0, 2 * (Fr.scale * (x - Fr.origin 1)) - (r0 v).own 1] =
            !₂[K0, 2 * x - p₀ k 1] := by
          ext m; fin_cases m
          · change (Fr.toGlobal _).ofLp 0 = K0
            rw [glob0 hFr]; simp only [Matrix.cons_val_zero]
            rw [show (r0 v).own = Fr.toLocal (g.pos k) from hown, loc0 hFr, hk0g]
            rcases axF_sign hFr with hs | hs <;> rw [hs] <;> field_simp [Fr.scale_pos.ne'] <;> ring
          · change (Fr.toGlobal _).ofLp 1 = 2 * x - p₀ k 1
            rw [glob1 hFr]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
            rw [show (r0 v).own = Fr.toLocal (g.pos k) from hown, loc1 hFr, hkeq]
            field_simp [Fr.scale_pos.ne']; ring
        split_ifs with hcond
        · exact ⟨rfl, Or.inr hglob_dest, fun _ _ _ => hglob_dest, fun h => absurd h (not_lt_of_gt hkx_gt)⟩
        · refine ⟨rfl, Or.inl (by simp [r0, hown, Fr.toGlobal_toLocal]), ?_, fun h => absurd h (not_lt_of_gt hkx_gt)⟩
          intro _ hhas hhbs
          exfalso; apply hcond
          refine ⟨by rw [show (r0 v).own = Fr.toLocal (g.pos k) from hown, loc0 hFr, hk0g], ?_, ?_⟩
          · intro r hr hr0
            have hrseen : r ∈ (show Finset P from v.seen) := (Finset.mem_erase.1 hr).2
            have hrne : r ≠ v.own := (Finset.mem_erase.1 hr).1
            rw [mem_seen] at hrseen
            rcases hrseen with rfl | ⟨m, hmin, rfl⟩
            · exact absurd rfl hrne
            · have hmk : m ≠ k := ((mem_inSight_unlimited _ k m).1 hmin).1
              rw [show (r0 v).own = Fr.toLocal (g.pos k) from hown, loc1_le_iff hFr, hkeq]
              have hm0 : g.pos m 0 = K0 := by
                dsimp only [cur] at hr0; rw [loc0 hFr] at hr0
                have h2 := mul_left_cancel₀ Fr.scale_pos.ne' hr0
                rcases axF_sign hFr with hs | hs <;> rw [hs] at h2 <;> linarith
              have hma : m ≠ a := by rintro rfl; rw [hpa] at hm0; simp at hm0; exact hpa0 hm0
              have hmb : m ≠ b := by rintro rfl; rw [hpb] at hm0; simp at hm0; apply hpa0; linarith
              dsimp only [cur]
              rw [(hC m hma hmb hmk).1] at hm0 ⊢
              exact hk_min m hma hmb hm0
          · intro r hr
            have hrseen : r ∈ (show Finset P from v.seen) := (Finset.mem_erase.1 hr).2
            have hrne : r ≠ v.own := (Finset.mem_erase.1 hr).1
            rw [mem_seen] at hrseen
            rcases hrseen with rfl | ⟨m, hmin, rfl⟩
            · exact absurd rfl hrne
            · have hmk : m ≠ k := ((mem_inSight_unlimited _ k m).1 hmin).1
              dsimp only [cur]; rw [loc1 hFr]
              suffices h : x ≤ g.pos m 1 by nlinarith [Fr.scale_pos]
              by_cases hma : m = a; · subst hma; rw [hpa]; simp
              by_cases hmb : m = b; · subst hmb; rw [hpb]; simp
              rw [(hC m hma hmb hmk).1]; linarith [hC₀ m hma hmb, hx']
      · intro p hp q hq hps hqs hpq _
        rcases get_ab p hp hps with hp1 | hp1 <;> rcases get_ab q hq hqs with hq1 | hq1
        · exact absurd (hp1.trans hq1.symm) hpq
        · refine ⟨by rw [hp1, loc1 hFr]; simp, by rw [hp1, hq1, loc0 hFr, loc0 hFr]; simp; ring⟩
        · refine ⟨by rw [hp1, loc1 hFr]; simp, by rw [hp1, hq1, loc0 hFr, loc0 hFr]; simp; ring⟩
        · exact absurd (hp1.trans hq1.symm) hpq
    · rw [phaseTwoRule_off_no_two F (r0 v) hownlt hsym]
      refine ⟨rfl, Or.inl (by simp [r0, hown, Fr.toGlobal_toLocal]), ?_,
        fun _ => by simp [r0, hown, Fr.toGlobal_toLocal]⟩
      intro hkeq hhas hhbs
      exfalso; apply hsym
      obtain ⟨hsa, hsb⟩ := hsee_ab_of_eq hkeq
      refine ⟨(Fr.toLocal !₂[pa0, x], symmetry), ?_, (Fr.toLocal !₂[2 * K0 - pa0, x], symmetry), ?_,
        rfl, rfl, ?_, ?_, ?_⟩
      · change _ ∈ (show Finset (P × Fin 6) from v.othersLights)
        rw [mem_othersLights]; exact Or.inr ⟨a, (mem_inSight_unlimited _ k a).2 ⟨Ne.symm hka, hsa⟩, by simp [cur, hpa, hhas]⟩
      · change _ ∈ (show Finset (P × Fin 6) from v.othersLights)
        rw [mem_othersLights]; exact Or.inr ⟨b, (mem_inSight_unlimited _ k b).2 ⟨Ne.symm hkb, hsb⟩, by simp [cur, hpb, hhbs]⟩
      · intro h; have := congrArg (fun u : P => u 0) (toLocal_inj Fr h); simp at this; apply hpa0; linarith
      · rw [loc1 hFr, loc1 hFr]; simp
      · rw [show (r0 v).own = Fr.toLocal (g.pos k) from hown, loc1_lt_iff hFr, hkeq]
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith [hC₀ k hka hkb]
  · -- ¬ usePhaseTwo v: contradiction because k sees whichever of a, b has light symmetry!
    exfalso; apply hp2; left
    rcases hk_pos with hkeq | hkx
    · obtain ⟨hsa, hsb⟩ := hsee_ab_of_eq hkeq
      rcases hsym_any with has | hbs
      · exact ⟨(Fr.toLocal (g.pos a), symmetry), by
          rw [mem_othersLights]; exact Or.inr ⟨a, (mem_inSight_unlimited _ k a).2 ⟨Ne.symm hka, hsa⟩, by simp [cur, has]⟩, rfl⟩
      · exact ⟨(Fr.toLocal (g.pos b), symmetry), by
          rw [mem_othersLights]; exact Or.inr ⟨b, (mem_inSight_unlimited _ k b).2 ⟨Ne.symm hkb, hsb⟩, by simp [cur, hbs]⟩, rfl⟩
    · rcases hsym_any with has | hbs
      · exact ⟨(Fr.toLocal (g.pos a), symmetry), by
          rw [mem_othersLights]; exact Or.inr ⟨a, (mem_inSight_unlimited _ k a).2 ⟨Ne.symm hka, hsee_a_of_lt hkx⟩, by simp [cur, has]⟩, rfl⟩
      · exact ⟨(Fr.toLocal (g.pos b), symmetry), by
          rw [mem_othersLights]; exact Or.inr ⟨b, (mem_inSight_unlimited _ k b).2 ⟨Ne.symm hkb, hsee_b_of_lt hkx⟩, by simp [cur, hbs]⟩, rfl⟩

open Classical in
theorem PhaseTwo.step_sym23Inv {n : ℕ} (form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    {p₀ : Config n} {a b k : Fin n} {x x' K0 pa0 : ℝ}
    (hp₀ : Function.Injective p₀) (hab : a ≠ b) (hka : k ≠ a) (hkb : k ≠ b)
    (hx' : x < x') (hC₀ : ∀ j, j ≠ a → j ≠ b → x' ≤ p₀ j 1) (hpa0 : pa0 ≠ K0)
    (hk0 : p₀ k 0 = K0) (hk_min : ∀ j, j ≠ a → j ≠ b → p₀ j 0 = K0 → p₀ k 1 ≤ p₀ j 1)
    (hC₀_sym : ∀ j, j ≠ a → j ≠ b → ∃ j', j' ≠ a ∧ j' ≠ b ∧ p₀ j' 0 = 2 * K0 - p₀ j 0 ∧ p₀ j' 1 = p₀ j 1)
    (hfull_a : ∀ j, j ≠ a → j ≠ b → ∀ l, l ≠ a → l ≠ b → l ≠ j → p₀ l ∉ openSegment ℝ !₂[pa0, x] (p₀ j))
    {g : GS n (Fin 6)} (hinv : Sym23Inv (runRule phaseTwoRule form F) p₀ a b k x K0 pa0 g)
    (hsym_any : g.lt a = symmetry ∨ g.lt b = symmetry)
    (fr : Fin n → Frame) (hfr : ∀ j, AxF (fr j)) (tr : Fin n → ℝ) (e : Ev n P) :
    Sym23Inv (runRule phaseTwoRule form F) p₀ a b k x K0 pa0
      (gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwoRule form F) g fr tr e) := by
  obtain ⟨hpa, hpb, hC, hk0g, hkge, hkle, hlk, hla, hlb, hpha, hphb, hphk⟩ := hinv
  have hinv0 : Sym23Inv (runRule phaseTwoRule form F) p₀ a b k x K0 pa0 g :=
    ⟨hpa, hpb, hC, hk0g, hkge, hkle, hlk, hla, hlb, hpha, hphb, hphk⟩
  have hkx_dest : 2 * x - p₀ k 1 < x := by linarith [hC₀ k hka hkb]
  cases e with
  | idle => exact hinv0
  | look i =>
    dsimp [gstep]
    cases hpi : g.ph i with
    | looked _ _ _ => exact hinv0
    | moving _ => exact hinv0
    | idle =>
      by_cases hia : i = a
      · subst hia
        refine ⟨hpa, hpb, fun j hja hjb hjk => ?_, hk0g, hkge, hkle, hlk, hla, hlb, ?_,
          by simpa [Function.update_of_ne (Ne.symm hab)] using hphb,
          by simpa [Function.update_of_ne hka] using hphk⟩
        · have hjg := hC j hja hjb hjk
          exact ⟨hjg.1, hjg.2.1, by simpa [NoopPh, Function.update_of_ne hja] using hjg.2.2⟩
        · simp only [Function.update_self]
          rcases hla with has | ⟨hao, hkx⟩
          · rw [sym23_view_ab form F hF hx' hC₀ hinv0 (hfr i) (Or.inl rfl) has]
            split_ifs with h1
            · exact ⟨Or.inr ⟨rfl, h1⟩, (fr i).toGlobal_toLocal _⟩
            · exact ⟨Or.inl has.symm, (fr i).toGlobal_toLocal _⟩
          · -- a already off, b is symmetry, k.1 < x: a sees b (symmetry) so runs phaseTwo Case 2 and stays!
            have hbs : g.lt b = symmetry := hsym_any.resolve_left (by rw [hao]; decide)
            have hsee_b : SeesOpaque g.pos i b := by
              intro l hli hlb' hmem
              obtain ⟨β, hβ0, hβ1, hcoord⟩ := openSeg_coord hmem
              have hc1 := hcoord 1; rw [hpa, hpb] at hc1
              simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc1
              by_cases hlk' : l = k; · subst hlk'; linarith
              rw [(hC l hli hlb' hlk').1] at hc1; linarith [hC₀ l hli hlb']
            have hp2 : usePhaseTwo (oview .unlimited (opaqueSight n) (fr i) (cur g) i) :=
              Or.inl ⟨( (fr i).toLocal (g.pos b), symmetry ), by
                rw [mem_othersLights]; exact Or.inr ⟨b, (mem_inSight_unlimited _ i b).2 ⟨Ne.symm hab, hsee_b⟩, by simp [cur, hbs]⟩, rfl⟩
            have ⟨hnl, _⟩ := sym23_no_leader_no_cand hinv0 (fr i) i
            have hlt_i : (oview .unlimited (opaqueSight n) (fr i) (cur g) i).ownLight = some off := by
              simp [oview, cur, hao]
            have hnd : (oview .unlimited (opaqueSight n) (fr i) (cur g) i).ownLight ≠ some done := by
              rw [hlt_i]; decide
            rw [runRule_r0, dispatch_phaseTwo phaseTwoRule form F hF _ hnd hnl hp2]
            have hnsym : ¬ ∃ p ∈ (show Finset (P × Fin 6) from (r0 (oview .unlimited (opaqueSight n) (fr i) (cur g) i)).othersLights),
                ∃ q ∈ (show Finset (P × Fin 6) from (r0 (oview .unlimited (opaqueSight n) (fr i) (cur g) i)).othersLights),
                  p.2 = symmetry ∧ q.2 = symmetry ∧ p.1 ≠ q.1 ∧ p.1 1 = q.1 1 ∧
                  p.1 1 < (r0 (oview .unlimited (opaqueSight n) (fr i) (cur g) i)).own 1 := by
              rintro ⟨p, hp, q, hq, hps, hqs, hpq, _, _⟩
              have get_b : ∀ r ∈ (show Finset (P × Fin 6) from (oview .unlimited (opaqueSight n) (fr i) (cur g) i).othersLights),
                  r.2 = symmetry → r.1 = (fr i).toLocal (g.pos b) := by
                intro r hr hrs; rw [mem_othersLights] at hr
                rcases hr with rfl | ⟨m, _, rfl⟩
                · exact absurd (hao.symm.trans hrs) (by decide)
                · by_cases hma : m = i; · subst hma; exact absurd (hao.symm.trans hrs) (by decide)
                  by_cases hmb : m = b; · subst hmb; rfl
                  by_cases hmk : m = k; · subst hmk; exact absurd (hlk.symm.trans hrs) (by decide)
                  exact absurd ((hC m hma hmb hmk).2.1.symm.trans hrs) (by decide)
              exact hpq ((get_b p hp hps).trans (get_b q hq hqs).symm)
            rw [phaseTwoRule_off_no_two F _ hlt_i hnsym]
            exact ⟨Or.inl hao.symm, (fr i).toGlobal_toLocal _⟩
      · by_cases hib : i = b
        · subst hib
          refine ⟨hpa, hpb, fun j hja hjb hjk => ?_, hk0g, hkge, hkle, hlk, hla, hlb,
            by simpa [Function.update_of_ne hab] using hpha, ?_,
            by simpa [Function.update_of_ne hkb] using hphk⟩
          · have hjg := hC j hja hjb hjk
            exact ⟨hjg.1, hjg.2.1, by simpa [NoopPh, Function.update_of_ne hjb] using hjg.2.2⟩
          · simp only [Function.update_self]
            rcases hlb with hbs | ⟨hbo, hkx⟩
            · rw [sym23_view_ab form F hF hx' hC₀ hinv0 (hfr i) (Or.inr rfl) hbs]
              split_ifs with h1
              · exact ⟨Or.inr ⟨rfl, h1⟩, (fr i).toGlobal_toLocal _⟩
              · exact ⟨Or.inl hbs.symm, (fr i).toGlobal_toLocal _⟩
            · have has : g.lt a = symmetry := hsym_any.resolve_right (by rw [hbo]; decide)
              have hsee_a : SeesOpaque g.pos i a := by
                intro l hli hla' hmem
                obtain ⟨β, hβ0, hβ1, hcoord⟩ := openSeg_coord hmem
                have hc1 := hcoord 1; rw [hpa, hpb] at hc1
                simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc1
                by_cases hlk' : l = k; · subst hlk'; linarith
                rw [(hC l hla' hli hlk').1] at hc1; linarith [hC₀ l hla' hli]
              have hp2 : usePhaseTwo (oview .unlimited (opaqueSight n) (fr i) (cur g) i) :=
                Or.inl ⟨((fr i).toLocal (g.pos a), symmetry), by
                  rw [mem_othersLights]; exact Or.inr ⟨a, (mem_inSight_unlimited _ i a).2 ⟨hab, hsee_a⟩, by simp [cur, has]⟩, rfl⟩
              have ⟨hnl, _⟩ := sym23_no_leader_no_cand hinv0 (fr i) i
              have hlt_i : (oview .unlimited (opaqueSight n) (fr i) (cur g) i).ownLight = some off := by
                simp [oview, cur, hbo]
              have hnd : (oview .unlimited (opaqueSight n) (fr i) (cur g) i).ownLight ≠ some done := by
                rw [hlt_i]; decide
              rw [runRule_r0, dispatch_phaseTwo phaseTwoRule form F hF _ hnd hnl hp2]
              have hnsym : ¬ ∃ p ∈ (show Finset (P × Fin 6) from (r0 (oview .unlimited (opaqueSight n) (fr i) (cur g) i)).othersLights),
                  ∃ q ∈ (show Finset (P × Fin 6) from (r0 (oview .unlimited (opaqueSight n) (fr i) (cur g) i)).othersLights),
                    p.2 = symmetry ∧ q.2 = symmetry ∧ p.1 ≠ q.1 ∧ p.1 1 = q.1 1 ∧
                    p.1 1 < (r0 (oview .unlimited (opaqueSight n) (fr i) (cur g) i)).own 1 := by
                rintro ⟨p, hp, q, hq, hps, hqs, hpq, _, _⟩
                have get_a : ∀ r ∈ (show Finset (P × Fin 6) from (oview .unlimited (opaqueSight n) (fr i) (cur g) i).othersLights),
                    r.2 = symmetry → r.1 = (fr i).toLocal (g.pos a) := by
                  intro r hr hrs; rw [mem_othersLights] at hr
                  rcases hr with rfl | ⟨m, _, rfl⟩
                  · exact absurd (hbo.symm.trans hrs) (by decide)
                  · by_cases hma : m = a; · subst hma; rfl
                    by_cases hmb : m = i; · subst hmb; exact absurd (hbo.symm.trans hrs) (by decide)
                    by_cases hmk : m = k; · subst hmk; exact absurd (hlk.symm.trans hrs) (by decide)
                    exact absurd ((hC m hma hmb hmk).2.1.symm.trans hrs) (by decide)
                exact hpq ((get_a p hp hps).trans (get_a q hq hqs).symm)
              rw [phaseTwoRule_off_no_two F _ hlt_i hnsym]
              exact ⟨Or.inl hbo.symm, (fr i).toGlobal_toLocal _⟩
        · by_cases hik : i = k
          · subst hik
            have hk_pos : g.pos i 1 = p₀ i 1 ∨ g.pos i 1 < x := by simpa [hpi] using hphk
            have hv := sym23_view_k form F hF hp₀ hab hka hkb hx' hC₀ hpa0 hk0 hk_min hC₀_sym hfull_a hinv0 hsym_any hk_pos (hfr i)
            refine ⟨hpa, hpb, fun j hja hjb hjk => ?_, hk0g, hkge, hkle, hlk, hla, hlb,
              by simpa [Function.update_of_ne (Ne.symm hka)] using hpha,
              by simpa [Function.update_of_ne (Ne.symm hkb)] using hphb, ?_⟩
            · have hjg := hC j hja hjb hjk
              exact ⟨hjg.1, hjg.2.1, by simpa [NoopPh, Function.update_of_ne hjk] using hjg.2.2⟩
            · simp only [Function.update_self]
              refine ⟨hv.1, ?_⟩
              rcases hk_pos with hkeq | hkx
              · rcases hv.2.1 with h | h
                · exact Or.inl ⟨h, Or.inl hkeq⟩
                · exact Or.inr ⟨hkeq, h⟩
              · exact Or.inl ⟨hv.2.2.2 hkx, Or.inr hkx⟩
          · refine ⟨hpa, hpb, fun j hja hjb hjk => ?_, hk0g, hkge, hkle, hlk, hla, hlb,
              by simpa [Function.update_of_ne (Ne.symm hia)] using hpha,
              by simpa [Function.update_of_ne (Ne.symm hib)] using hphb,
              by simpa [Function.update_of_ne (Ne.symm hik)] using hphk⟩
            by_cases hji : j = i
            · subst hji
              refine ⟨(hC j hja hjb hjk).1, (hC j hja hjb hjk).2.1, ?_⟩
              simp only [NoopPh, Function.update_self, (hC j hja hjb hjk).1, (hC j hja hjb hjk).2.1]
              rw [sym23_view_other form F hF hp₀ hab hka hkb hx' hC₀ hpa0 hk0 hk_min hinv0 (hfr j) hja hjb hjk]
              exact ⟨rfl, (fr j).toGlobal_toLocal _⟩
            · have hjg := hC j hja hjb hjk
              exact ⟨hjg.1, hjg.2.1, by simpa [NoopPh, Function.update_of_ne hji] using hjg.2.2⟩
  | compute i =>
    dsimp [gstep]
    cases hpi : g.ph i with
    | idle => exact hinv0
    | moving _ => exact hinv0
    | looked Fr τ cf =>
      by_cases hia : i = a
      · subst hia
        rw [hpi] at hpha
        refine ⟨hpa, hpb, fun j hja hjb hjk => ?_, hk0g, hkge, hkle,
          by simp [Function.update_of_ne hka, hlk], ?_,
          by simpa [Function.update_of_ne (Ne.symm hab)] using hlb,
          by simp [Function.update_self, moveTo, hpha.2],
          by simpa [Function.update_of_ne (Ne.symm hab)] using hphb,
          by simpa [Function.update_of_ne hka] using hphk⟩
        · have hjg := hC j hja hjb hjk
          exact ⟨hjg.1, by simp [Function.update_of_ne hja, hjg.2.1],
            by simpa [NoopPh, Function.update_of_ne hja] using hjg.2.2⟩
        · simp only [Function.update_self]
          rcases hpha.1 with h1 | ⟨h1, hkx⟩
          · rw [h1]; exact hla
          · exact Or.inr ⟨h1, hkx⟩
      · by_cases hib : i = b
        · subst hib
          rw [hpi] at hphb
          refine ⟨hpa, hpb, fun j hja hjb hjk => ?_, hk0g, hkge, hkle,
            by simp [Function.update_of_ne hkb, hlk],
            by simpa [Function.update_of_ne hab] using hla, ?_,
            by simpa [Function.update_of_ne hab] using hpha,
            by simp [Function.update_self, moveTo, hphb.2],
            by simpa [Function.update_of_ne hkb] using hphk⟩
          · have hjg := hC j hja hjb hjk
            exact ⟨hjg.1, by simp [Function.update_of_ne hjb, hjg.2.1],
              by simpa [NoopPh, Function.update_of_ne hjb] using hjg.2.2⟩
          · simp only [Function.update_self]
            rcases hphb.1 with h1 | ⟨h1, hkx⟩
            · rw [h1]; exact hlb
            · exact Or.inr ⟨h1, hkx⟩
        · by_cases hik : i = k
          · subst hik
            rw [hpi] at hphk
            refine ⟨hpa, hpb, fun j hja hjb hjk => ?_, hk0g, hkge, hkle,
              by simp [Function.update_self, hphk.1],
              by simpa [Function.update_of_ne (Ne.symm hka)] using hla,
              by simpa [Function.update_of_ne (Ne.symm hkb)] using hlb,
              by simpa [Function.update_of_ne (Ne.symm hka)] using hpha,
              by simpa [Function.update_of_ne (Ne.symm hkb)] using hphb,
              by simp only [Function.update_self, moveTo]; rcases hphk.2 with h | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h]⟩
            have hjg := hC j hja hjb hjk
            exact ⟨hjg.1, by simp [Function.update_of_ne hjk, hjg.2.1],
              by simpa [NoopPh, Function.update_of_ne hjk] using hjg.2.2⟩
          · have hig := hC i hia hib hik
            have hno : (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr cf i)).1 = off ∧
                Fr.toGlobal (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr cf i)).2 = p₀ i := by
              simpa [NoopPh, hpi, hig.1, hig.2.1] using hig.2.2
            refine ⟨hpa, hpb, fun j hja hjb hjk => ?_, hk0g, hkge, hkle,
              by simp [Function.update_of_ne (Ne.symm hik), hlk],
              by simpa [Function.update_of_ne (Ne.symm hia)] using hla,
              by simpa [Function.update_of_ne (Ne.symm hib)] using hlb,
              by simpa [Function.update_of_ne (Ne.symm hia)] using hpha,
              by simpa [Function.update_of_ne (Ne.symm hib)] using hphb,
              by simpa [Function.update_of_ne (Ne.symm hik)] using hphk⟩
            by_cases hji : j = i
            · subst hji; exact ⟨hig.1, by simp [Function.update_self, hno.1],
                by simp [NoopPh, Function.update_self, moveTo, hno.2, hig.1]⟩
            · have hjg := hC j hja hjb hjk
              exact ⟨hjg.1, by simp [Function.update_of_ne hji, hjg.2.1],
                by simpa [NoopPh, Function.update_of_ne hji] using hjg.2.2⟩
  | progress i q =>
    dsimp [gstep]
    cases hpi : g.ph i with
    | idle => exact hinv0
    | looked _ _ _ => exact hinv0
    | moving y =>
      dsimp only
      split_ifs with hq
      · by_cases hia : i = a
        · subst hia; rw [hpi] at hpha; subst hpha
          rw [segment_same, Set.mem_singleton_iff] at hq; subst hq
          have hupd : Function.update g.pos i (g.pos i) = g.pos := Function.update_eq_self _ _
          simp only [hupd]; exact hinv0
        · by_cases hib : i = b
          · subst hib; rw [hpi] at hphb; subst hphb
            rw [segment_same, Set.mem_singleton_iff] at hq; subst hq
            have hupd : Function.update g.pos i (g.pos i) = g.pos := Function.update_eq_self _ _
            simp only [hupd]; exact hinv0
          · by_cases hik : i = k
            · subst hik; rw [hpi] at hphk
              rcases hphk with ⟨rfl, _⟩ | rfl
              · rw [segment_same, Set.mem_singleton_iff] at hq; subst hq
                have hupd : Function.update g.pos i (g.pos i) = g.pos := Function.update_eq_self _ _
                simp only [hupd]; exact hinv0
              · obtain ⟨α, β, hα, hβ, hab', rfl⟩ := hq
                have hq0 : ((α • g.pos i + β • !₂[K0, 2 * x - p₀ i 1]) : P) 0 = K0 := by
                  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hk0g, Matrix.cons_val_zero]
                  rw [← add_mul, hab', one_mul]
                have hq1_le : ((α • g.pos i + β • !₂[K0, 2 * x - p₀ i 1]) : P) 1 ≤ g.pos i 1 := by
                  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
                  have : α * g.pos i 1 + β * g.pos i 1 = g.pos i 1 := by rw [← add_mul, hab', one_mul]
                  nlinarith
                have hq1_ge : 2 * x - p₀ i 1 ≤ ((α • g.pos i + β • !₂[K0, 2 * x - p₀ i 1]) : P) 1 := by
                  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
                  have : α * (2 * x - p₀ i 1) + β * (2 * x - p₀ i 1) = 2 * x - p₀ i 1 := by rw [← add_mul, hab', one_mul]
                  nlinarith
                refine ⟨by simp [Function.update_of_ne (Ne.symm hka), hpa],
                  by simp [Function.update_of_ne (Ne.symm hkb), hpb],
                  fun j hja hjb hjk => ?_, by simp only [Function.update_self, hq0],
                  by simp only [Function.update_self]; exact hq1_ge,
                  by simp only [Function.update_self]; linarith,
                  hlk, ?_, ?_, ?_, ?_, by rw [hpi]; exact Or.inr rfl⟩
                · have hjg := hC j hja hjb hjk
                  exact ⟨by simp [Function.update_of_ne hjk, hjg.1], hjg.2.1,
                    by simpa [NoopPh, Function.update_of_ne hjk] using hjg.2.2⟩
                · rcases hla with h | ⟨h, hkx⟩; · exact Or.inl h
                  exact Or.inr ⟨h, by simp only [Function.update_self]; linarith⟩
                · rcases hlb with h | ⟨h, hkx⟩; · exact Or.inl h
                  exact Or.inr ⟨h, by simp only [Function.update_self]; linarith⟩
                · simp only [Function.update_of_ne (Ne.symm hka)]
                  cases hpa_eq : g.ph a with
                  | idle => trivial
                  | moving y => rw [hpa_eq] at hpha; exact hpha
                  | looked Fr τ cf =>
                    rw [hpa_eq] at hpha
                    refine ⟨?_, hpha.2⟩
                    rcases hpha.1 with h | ⟨h, hkx⟩; · exact Or.inl h
                    exact Or.inr ⟨h, by simp only [Function.update_self]; linarith⟩
                · simp only [Function.update_of_ne (Ne.symm hkb)]
                  cases hpb_eq : g.ph b with
                  | idle => trivial
                  | moving y => rw [hpb_eq] at hphb; exact hphb
                  | looked Fr τ cf =>
                    rw [hpb_eq] at hphb
                    refine ⟨?_, hphb.2⟩
                    rcases hphb.1 with h | ⟨h, hkx⟩; · exact Or.inl h
                    exact Or.inr ⟨h, by simp only [Function.update_self]; linarith⟩
            · have hig := hC i hia hib hik
              have hy : y = p₀ i := by simpa [NoopPh, hpi, hig.1] using hig.2.2
              subst hy; rw [hig.1, segment_same, Set.mem_singleton_iff] at hq; subst hq
              have hupd : Function.update g.pos i (p₀ i) = g.pos := by rw [← hig.1]; exact Function.update_eq_self _ _
              simp only [hupd]; exact hinv0
      · exact hinv0
  | arrive i =>
    dsimp [gstep]
    cases hpi : g.ph i with
    | idle => exact hinv0
    | looked _ _ _ => exact hinv0
    | moving y =>
      by_cases hia : i = a
      · subst hia; rw [hpi] at hpha; subst hpha
        have hupd : Function.update g.pos i (g.pos i) = g.pos := Function.update_eq_self _ _
        refine ⟨by simp [hupd, hpa], by simp [hupd, hpb], fun j hja hjb hjk => ?_,
          by simp [hupd, hk0g], by simp [hupd, hkge], by simp [hupd, hkle], hlk,
          by simpa [hupd] using hla, by simpa [hupd] using hlb,
          by simp [Function.update_self],
          by simpa [hupd, Function.update_of_ne (Ne.symm hab)] using hphb,
          by simpa [hupd, Function.update_of_ne hka] using hphk⟩
        have hjg := hC j hja hjb hjk
        exact ⟨by simp [hupd, hjg.1], hjg.2.1, by simpa [NoopPh, hupd, Function.update_of_ne hja] using hjg.2.2⟩
      · by_cases hib : i = b
        · subst hib; rw [hpi] at hphb; subst hphb
          have hupd : Function.update g.pos i (g.pos i) = g.pos := Function.update_eq_self _ _
          refine ⟨by simp [hupd, hpa], by simp [hupd, hpb], fun j hja hjb hjk => ?_,
            by simp [hupd, hk0g], by simp [hupd, hkge], by simp [hupd, hkle], hlk,
            by simpa [hupd] using hla, by simpa [hupd] using hlb,
            by simpa [hupd, Function.update_of_ne hab] using hpha,
            by simp [Function.update_self],
            by simpa [hupd, Function.update_of_ne hkb] using hphk⟩
          have hjg := hC j hja hjb hjk
          exact ⟨by simp [hupd, hjg.1], hjg.2.1, by simpa [NoopPh, hupd, Function.update_of_ne hjb] using hjg.2.2⟩
        · by_cases hik : i = k
          · subst hik; rw [hpi] at hphk
            rcases hphk with ⟨rfl, hkpos⟩ | rfl
            · have hupd : Function.update g.pos i (g.pos i) = g.pos := Function.update_eq_self _ _
              refine ⟨by simp [hupd, hpa], by simp [hupd, hpb], fun j hja hjb hjk => ?_,
                by simp [hupd, hk0g], by simp [hupd, hkge], by simp [hupd, hkle], hlk,
                by simpa [hupd] using hla, by simpa [hupd] using hlb,
                by simpa [hupd, Function.update_of_ne (Ne.symm hka)] using hpha,
                by simpa [hupd, Function.update_of_ne (Ne.symm hkb)] using hphb,
                by simp [hupd, Function.update_self, hkpos]⟩
              have hjg := hC j hja hjb hjk
              exact ⟨by simp [hupd, hjg.1], hjg.2.1, by simpa [NoopPh, hupd, Function.update_of_ne hjk] using hjg.2.2⟩
            · refine ⟨by simp [Function.update_of_ne (Ne.symm hka), hpa],
                by simp [Function.update_of_ne (Ne.symm hkb), hpb],
                fun j hja hjb hjk => ?_, by simp [Function.update_self],
                by simp [Function.update_self], by simp [Function.update_self]; linarith [hC₀ i hka hkb],
                hlk, ?_, ?_, ?_, ?_, by simp [Function.update_self]; exact Or.inr hkx_dest⟩
              · have hjg := hC j hja hjb hjk
                exact ⟨by simp [Function.update_of_ne hjk, hjg.1], hjg.2.1,
                  by simpa [NoopPh, Function.update_of_ne hjk] using hjg.2.2⟩
              · rcases hla with h | ⟨h, _⟩; · exact Or.inl h
                exact Or.inr ⟨h, by simp [Function.update_self]; exact hkx_dest⟩
              · rcases hlb with h | ⟨h, _⟩; · exact Or.inl h
                exact Or.inr ⟨h, by simp [Function.update_self]; exact hkx_dest⟩
              · simp only [Function.update_of_ne (Ne.symm hka)]
                cases hpa_eq : g.ph a with
                | idle => trivial
                | moving y => rw [hpa_eq] at hpha; exact hpha
                | looked Fr τ cf =>
                  rw [hpa_eq] at hpha; refine ⟨?_, hpha.2⟩
                  rcases hpha.1 with h | ⟨h, _⟩; · exact Or.inl h
                  exact Or.inr ⟨h, by simp [Function.update_self]; exact hkx_dest⟩
              · simp only [Function.update_of_ne (Ne.symm hkb)]
                cases hpb_eq : g.ph b with
                | idle => trivial
                | moving y => rw [hpb_eq] at hphb; exact hphb
                | looked Fr τ cf =>
                  rw [hpb_eq] at hphb; refine ⟨?_, hphb.2⟩
                  rcases hphb.1 with h | ⟨h, _⟩; · exact Or.inl h
                  exact Or.inr ⟨h, by simp [Function.update_self]; exact hkx_dest⟩
          · have hig := hC i hia hib hik
            have hy : y = p₀ i := by simpa [NoopPh, hpi, hig.1] using hig.2.2
            subst hy
            have hupd : Function.update g.pos i (p₀ i) = g.pos := by rw [← hig.1]; exact Function.update_eq_self _ _
            refine ⟨by simp [hupd, hpa], by simp [hupd, hpb], fun j hja hjb hjk => ?_,
              by simp [hupd, hk0g], by simp [hupd, hkge], by simp [hupd, hkle], hlk,
              by simpa [hupd] using hla, by simpa [hupd] using hlb,
              by simpa [hupd, Function.update_of_ne (Ne.symm hia)] using hpha,
              by simpa [hupd, Function.update_of_ne (Ne.symm hib)] using hphb,
              by simpa [hupd, Function.update_of_ne (Ne.symm hik)] using hphk⟩
            by_cases hji : j = i
            · subst hji; exact ⟨by simp [hupd, hig.1], hig.2.1, by simp [NoopPh, Function.update_self]⟩
            · have hjg := hC j hja hjb hjk
              exact ⟨by simp [hupd, hjg.1], hjg.2.1, by simpa [NoopPh, hupd, Function.update_of_ne hji] using hjg.2.2⟩

open Classical in
theorem PhaseTwo.symBoth_to_leader {n : ℕ} (form : PatternRule) (F : Multiset P)
    (hF : 2 < F.card) (hcard : F.card = n)
    {g : ℕ → GS n (Fin 6)} {fr : ℕ → Fin n → Frame} {tr : ℕ → Fin n → ℝ} {ev : ℕ → Ev n P}
    (hrun : OpaqueRun (runRule phaseTwoRule form F) g fr tr ev) (hax : OneAxis fr)
    {p₀ : Config n} {a b k : Fin n} {x x' K0 pa0 : ℝ}
    (hp₀ : Function.Injective p₀) (hab : a ≠ b) (hka : k ≠ a) (hkb : k ≠ b)
    (hx' : x < x') (hC₀ : ∀ j, j ≠ a → j ≠ b → x' ≤ p₀ j 1) (hpa0 : pa0 ≠ K0)
    (hk0 : p₀ k 0 = K0) (hk_min : ∀ j, j ≠ a → j ≠ b → p₀ j 0 = K0 → p₀ k 1 ≤ p₀ j 1)
    (hC₀_sym : ∀ j, j ≠ a → j ≠ b → ∃ j', j' ≠ a ∧ j' ≠ b ∧ p₀ j' 0 = 2 * K0 - p₀ j 0 ∧ p₀ j' 1 = p₀ j 1)
    (hfull_a : ∀ j, j ≠ a → j ≠ b → ∀ l, l ≠ a → l ≠ b → l ≠ j → p₀ l ∉ openSegment ℝ !₂[pa0, x] (p₀ j))
    {tS : ℕ} (hinv : Sym23Inv (runRule phaseTwoRule form F) p₀ a b k x K0 pa0 (g tS)) :
    ∃ t ≥ tS, Leader (g t) ∧ PendingNoops (runRule phaseTwoRule form F) (g t) := by
  have hkx_dest : 2 * x - p₀ k 1 < x := by linarith [hC₀ k hka hkb]
  have hfinish : ∀ t, tS ≤ t → Sym23Inv (runRule phaseTwoRule form F) p₀ a b k x K0 pa0 (g t) →
      (g t).lt a = off → (g t).lt b = off →
      ∃ t' ≥ tS, Leader (g t') ∧ PendingNoops (runRule phaseTwoRule form F) (g t') := by
    intro t ht hst hao hbo
    have hkx : (g t).pos k 1 < x := by
      rcases hst.2.2.2.2.2.2.2.1 with h | ⟨_, hkx⟩
      · exact absurd (h.symm.trans hao) (by decide)
      · exact hkx
    have hcall_B : ∀ t', t ≤ t' → Sym23Inv (runRule phaseTwoRule form F) p₀ a b k x K0 pa0 (g t') →
        (g t').lt a = off → (g t').lt b = off → (g t').pos k 1 < x →
        NoopPh (runRule phaseTwoRule form F) (g t') k →
        ∃ t'' ≥ tS, Leader (g t'') ∧ PendingNoops (runRule phaseTwoRule form F) (g t'') := by
      intro t' ht' hst' hao' hbo' hkx' hnk'
      have hinj' := sym23_inj hp₀ hab hka hkb hx' hC₀ hpa0 hk0 hk_min hst'
      have hleft' : ∀ j, j ≠ k → (g t').pos k 1 < (g t').pos j 1 := by
        intro j hjk
        by_cases hja : j = a; · subst hja; rw [hst'.1]; simp [hkx']
        by_cases hjb : j = b; · subst hjb; rw [hst'.2.1]; simp [hkx']
        rw [(hst'.2.2.1 j hja hjb hjk).1]; linarith [hC₀ j hja hjb]
      have hall_off' : ∀ j, (g t').lt j = off := by
        intro j
        by_cases hja : j = a; · subst hja; exact hao'
        by_cases hjb : j = b; · subst hjb; exact hbo'
        by_cases hjk : j = k; · subst hjk; exact hst'.2.2.2.2.2.2.1
        exact (hst'.2.2.1 j hja hjb hjk).2.1
      have hnoop' : PendingNoops (runRule phaseTwoRule form F) (g t') := by
        intro j
        by_cases hja : j = a
        · subst hja
          have hpha := hst'.2.2.2.2.2.2.2.2.2.1
          cases hph : (g t').ph j with
          | idle => trivial
          | moving y => rw [hph] at hpha; exact hpha
          | looked Fr τ cf =>
            rw [hph] at hpha
            refine ⟨?_, hpha.2⟩
            rcases hpha.1 with h1 | ⟨h1, _⟩ <;> [exact h1; exact h1.trans hao'.symm]
        · by_cases hjb : j = b
          · subst hjb
            have hphb := hst'.2.2.2.2.2.2.2.2.2.2.1
            cases hph : (g t').ph j with
            | idle => trivial
            | moving y => rw [hph] at hphb; exact hphb
            | looked Fr τ cf =>
              rw [hph] at hphb
              refine ⟨?_, hphb.2⟩
              rcases hphb.1 with h1 | ⟨h1, _⟩ <;> [exact h1; exact h1.trans hbo'.symm]
          · by_cases hjk : j = k
            · subst hjk; exact hnk'
            · exact (hst'.2.2.1 j hja hjb hjk).2.2
      obtain ⟨t'', ht'', hl, hn⟩ := uniqueLeftmost_to_leader phaseTwoRule form F hF hcard hrun hax hinj' k hleft' hall_off' hnoop'
      exact ⟨t'', by omega, hl, hn⟩
    have hfinish_moving : ∀ s, t ≤ s → Sym23Inv (runRule phaseTwoRule form F) p₀ a b k x K0 pa0 (g s) →
        (g s).lt a = off → (g s).lt b = off → (g s).pos k 1 < x →
        (g s).ph k = .moving !₂[K0, 2 * x - p₀ k 1] →
        ∃ t' ≥ tS, Leader (g t') ∧ PendingNoops (runRule phaseTwoRule form F) (g t') := by
      intro s hs hss haos hbos hkxs hphks
      set p₁ := (g s).pos
      have hp₁_inj : Function.Injective p₁ := sym23_inj hp₀ hab hka hkb hx' hC₀ hpa0 hk0 hk_min hss
      have hp₁_left : ∀ j, j ≠ k → p₁ k 1 < p₁ j 1 := by
        intro j hjk
        by_cases hja : j = a; · subst hja; rw [show p₁ j = (g s).pos j from rfl, hss.1]; simp [hkxs]
        by_cases hjb : j = b; · subst hjb; rw [show p₁ j = (g s).pos j from rfl, hss.2.1]; simp [hkxs]
        rw [show p₁ j = (g s).pos j from rfl, (hss.2.2.1 j hja hjb hjk).1]; linarith [hC₀ j hja hjb]
      have hnoop_j0 : ∀ j, j ≠ k → (g s).pos j = p₁ j ∧ (g s).lt j = off ∧
          NoopPh (runRule phaseTwoRule form F) (g s) j := by
        intro j hjk
        by_cases hja : j = a
        · subst hja
          refine ⟨rfl, haos, ?_⟩
          have hpha := hss.2.2.2.2.2.2.2.2.2.1
          cases hph : (g s).ph j with
          | idle => simp [NoopPh, hph]
          | moving y => rw [hph] at hpha; simp only [NoopPh, hph]; exact hpha
          | looked Fr τ cf =>
            rw [hph] at hpha; simp only [NoopPh, hph, haos]
            exact ⟨by rcases hpha.1 with h | ⟨h, _⟩ <;> [exact h.trans haos; exact h], hpha.2⟩
        · by_cases hjb : j = b
          · subst hjb
            refine ⟨rfl, hbos, ?_⟩
            have hphb := hss.2.2.2.2.2.2.2.2.2.2.1
            cases hph : (g s).ph j with
            | idle => simp [NoopPh, hph]
            | moving y => rw [hph] at hphb; simp only [NoopPh, hph]; exact hphb
            | looked Fr τ cf =>
              rw [hph] at hphb; simp only [NoopPh, hph, hbos]
              exact ⟨by rcases hphb.1 with h | ⟨h, _⟩ <;> [exact h.trans hbos; exact h], hphb.2⟩
          · exact ⟨rfl, (hss.2.2.1 j hja hjb hjk).2.1, (hss.2.2.1 j hja hjb hjk).2.2⟩
      have hex_arr : ∃ d, ev (s + d) = .arrive k := by
        obtain ⟨t', ht', hev, _⟩ := hrun.fair k s
        exact ⟨t' - s, by rwa [Nat.add_sub_cancel' ht']⟩
      set d := Nat.find hex_arr
      have hda : ev (s + d) = .arrive k := Nat.find_spec hex_arr
      have hmin : ∀ m < d, ev (s + m) ≠ .arrive k := fun m hm => Nat.find_min hex_arr hm
      have hstay : ∀ m ≤ d,
          (∀ j, j ≠ k → (g (s + m)).pos j = p₁ j ∧ (g (s + m)).lt j = off ∧
            NoopPh (runRule phaseTwoRule form F) (g (s + m)) j) ∧
          (g (s + m)).lt k = off ∧ (g (s + m)).pos k 1 ≤ p₁ k 1 ∧
          (g (s + m)).ph k = .moving !₂[K0, 2 * x - p₀ k 1] := by
        intro m hm
        induction m with
        | zero => simpa using ⟨hnoop_j0, hss.2.2.2.2.2.2.1, le_rfl, hphks⟩
        | succ m ih =>
          obtain ⟨hjm, hlkm, hposm, hphm⟩ := ih (by omega)
          have hne_arr : ev (s + m) ≠ .arrive k := hmin m (by omega)
          have hpos_lt : ∀ j, j ≠ k → (g (s + m)).pos k 1 < p₁ j 1 := fun j hjk =>
            lt_of_le_of_lt hposm (hp₁_left j hjk)
          have hcur_eq : cur (g (s + m)) = snapB (Function.update p₁ k ((g (s + m)).pos k)) k ((g (s + m)).pos k) := by
            funext j; by_cases hjk : j = k
            · subst hjk; simp [cur, snapB, paB, hlkm]
            · simp [cur, snapB, paB, Function.update_of_ne hjk, (hjm j hjk).1, (hjm j hjk).2.1]
          rw [show s + (m + 1) = s + m + 1 by omega, hrun.step (s + m)]
          cases he : ev (s + m) with
          | idle => exact ⟨hjm, hlkm, hposm, hphm⟩
          | look i =>
            dsimp [gstep]
            cases hpi : (g (s + m)).ph i with
            | looked _ _ _ => exact ⟨hjm, hlkm, hposm, hphm⟩
            | moving _ => exact ⟨hjm, hlkm, hposm, hphm⟩
            | idle =>
              by_cases hik : i = k
              · subst hik; rw [hphm] at hpi; cases hpi
              · refine ⟨fun j hjk => ?_, hlkm, hposm, by simp [Function.update_of_ne (Ne.symm hik), hphm]⟩
                by_cases hji : j = i
                · subst hji
                  refine ⟨(hjm j hjk).1, (hjm j hjk).2.1, ?_⟩
                  simp only [NoopPh, Function.update_self, hcur_eq, (hjm j hjk).1, (hjm j hjk).2.1]
                  have hinj_upd : Function.Injective (Function.update p₁ k ((g (s + m)).pos k)) := by
                    intro u v huv
                    by_cases huk : u = k <;> by_cases hvk : v = k
                    · exact huk.trans hvk.symm
                    · subst huk; simp only [Function.update_self, Function.update_of_ne hvk] at huv
                      linarith [congrArg (fun q : P => q 1) huv, hpos_lt v hvk]
                    · subst hvk; simp only [Function.update_self, Function.update_of_ne huk] at huv
                      linarith [congrArg (fun q : P => q 1) huv, hpos_lt u huk]
                    · simp only [Function.update_of_ne huk, Function.update_of_ne hvk] at huv
                      exact hp₁_inj huv
                  have hvj := view_j_B phaseTwoRule form F hF
                    (Function.update p₁ k ((g (s + m)).pos k)) k hinj_upd
                    (fun l hlk => by simp only [Function.update_self, Function.update_of_ne hlk]; exact hpos_lt l hlk)
                    (x := (g (s + m)).pos k) (by simp) (hax (s + m) j) hjk
                  rw [Function.update_of_ne hjk] at hvj
                  rw [hvj]; exact ⟨rfl, (fr (s + m) j).toGlobal_toLocal _⟩
                · have hjg := hjm j hjk
                  exact ⟨hjg.1, hjg.2.1, by simpa [NoopPh, Function.update_of_ne hji] using hjg.2.2⟩
          | compute i =>
            dsimp [gstep]
            cases hpi : (g (s + m)).ph i with
            | idle => exact ⟨hjm, hlkm, hposm, hphm⟩
            | moving _ => exact ⟨hjm, hlkm, hposm, hphm⟩
            | looked Fr τ cf =>
              by_cases hik : i = k
              · subst hik; rw [hphm] at hpi; cases hpi
              · have hig := hjm i hik
                have hno : (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr cf i)).1 = off ∧
                    Fr.toGlobal (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr cf i)).2 = p₁ i := by
                  simpa [NoopPh, hpi, hig.1, hig.2.1] using hig.2.2
                refine ⟨fun j hjk => ?_, by simp [Function.update_of_ne (Ne.symm hik), hlkm], hposm,
                  by simp [Function.update_of_ne (Ne.symm hik), hphm]⟩
                by_cases hji : j = i
                · subst hji; exact ⟨hig.1, by simp [Function.update_self, hno.1],
                    by simp [NoopPh, Function.update_self, moveTo, hno.2, hig.1]⟩
                · have hjg := hjm j hjk
                  exact ⟨hjg.1, by simp [Function.update_of_ne hji, hjg.2.1],
                    by simpa [NoopPh, Function.update_of_ne hji] using hjg.2.2⟩
          | progress i q =>
            dsimp [gstep]
            cases hpi : (g (s + m)).ph i with
            | idle => exact ⟨hjm, hlkm, hposm, hphm⟩
            | looked _ _ _ => exact ⟨hjm, hlkm, hposm, hphm⟩
            | moving y =>
              dsimp only; split_ifs with hq
              · by_cases hik : i = k
                · subst hik; rw [hphm] at hpi; obtain rfl := GPh.moving.inj hpi
                  obtain ⟨α, β, hα, hβ, hab', rfl⟩ := hq
                  have hq1_le : ((α • (g (s + m)).pos i + β • !₂[K0, 2 * x - p₀ i 1]) : P) 1 ≤ p₁ i 1 := by
                    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
                    have : α * p₁ i 1 + β * p₁ i 1 = p₁ i 1 := by rw [← add_mul, hab', one_mul]
                    have hge : 2 * x - p₀ i 1 ≤ p₁ i 1 := hss.2.2.2.2.1
                    nlinarith
                  refine ⟨fun j hjk => ?_, hlkm, by simp only [Function.update_self]; exact hq1_le, hphm⟩
                  have hjg := hjm j hjk
                  exact ⟨by simp [Function.update_of_ne hjk, hjg.1], hjg.2.1,
                    by simpa [NoopPh, Function.update_of_ne hjk] using hjg.2.2⟩
                · have hig := hjm i hik
                  have hy : y = p₁ i := by simpa [NoopPh, hpi, hig.1] using hig.2.2
                  subst hy; rw [hig.1, segment_same, Set.mem_singleton_iff] at hq; subst hq
                  have hupd : Function.update (g (s + m)).pos i (p₁ i) = (g (s + m)).pos := by
                    rw [← hig.1]; exact Function.update_eq_self _ _
                  simp only [hupd]; exact ⟨hjm, hlkm, hposm, hphm⟩
              · exact ⟨hjm, hlkm, hposm, hphm⟩
          | arrive i =>
            dsimp [gstep]
            cases hpi : (g (s + m)).ph i with
            | idle => exact ⟨hjm, hlkm, hposm, hphm⟩
            | looked _ _ _ => exact ⟨hjm, hlkm, hposm, hphm⟩
            | moving y =>
              by_cases hik : i = k
              · subst hik; exact absurd he hne_arr
              · have hig := hjm i hik
                have hy : y = p₁ i := by simpa [NoopPh, hpi, hig.1] using hig.2.2
                subst hy
                have hupd : Function.update (g (s + m)).pos i (p₁ i) = (g (s + m)).pos := by
                  rw [← hig.1]; exact Function.update_eq_self _ _
                refine ⟨fun j hjk => ?_, hlkm, by simp [hupd, hposm],
                  by simp [Function.update_of_ne (Ne.symm hik), hphm]⟩
                by_cases hji : j = i
                · subst hji; exact ⟨by simp [hupd, hig.1], hig.2.1, by simp [NoopPh, Function.update_self]⟩
                · have hjg := hjm j hjk
                  exact ⟨by simp [hupd, hjg.1], hjg.2.1, by simpa [NoopPh, hupd, Function.update_of_ne hji] using hjg.2.2⟩
      obtain ⟨hjd, hlkd, hposd, hphd⟩ := hstay d le_rfl
      have hstep_arr : g (s + d + 1) =
          { g (s + d) with pos := Function.update (g (s + d)).pos k !₂[K0, 2 * x - p₀ k 1],
                           ph := Function.update (g (s + d)).ph k .idle } := by
        rw [hrun.step (s + d), hda]; dsimp [gstep]; rw [hphd]
      have hpos_left' : ∀ j, j ≠ k → (g (s + d + 1)).pos k 1 < (g (s + d + 1)).pos j 1 := by
        intro j hjk
        rw [hstep_arr]; simp only [Function.update_self, Function.update_of_ne hjk, (hjd j hjk).1,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith [hss.2.2.2.2.1, hp₁_left j hjk]
      have hinj' : Function.Injective (g (s + d + 1)).pos := by
        intro i j hij
        by_cases hik : i = k <;> by_cases hjk : j = k
        · exact hik.trans hjk.symm
        · subst hik; linarith [congrArg (fun q : P => q 1) hij, hpos_left' j hjk]
        · subst hjk; linarith [congrArg (fun q : P => q 1) hij, hpos_left' i hik]
        · rw [hstep_arr] at hij; simp only [Function.update_of_ne hik, Function.update_of_ne hjk,
            (hjd i hik).1, (hjd j hjk).1] at hij; exact hp₁_inj hij
      have hall_off' : ∀ j, (g (s + d + 1)).lt j = off := by
        intro j; rw [hstep_arr]; by_cases hjk : j = k
        · subst hjk; exact hlkd
        · exact (hjd j hjk).2.1
      have hnoop' : PendingNoops (runRule phaseTwoRule form F) (g (s + d + 1)) := by
        intro j; rw [hstep_arr]; by_cases hjk : j = k
        · subst hjk; simp [Function.update_self]
        · have hj := (hjd j hjk).2.2
          cases hpg : (g (s + d)).ph j <;> simp only [Function.update_of_ne hjk, hpg] <;>
            simpa [NoopPh, hpg] using hj
      obtain ⟨t', ht', hl, hn⟩ := uniqueLeftmost_to_leader phaseTwoRule form F hF hcard hrun hax hinj' k hpos_left' hall_off' hnoop'
      exact ⟨t', by omega, hl, hn⟩
    have hphk := hst.2.2.2.2.2.2.2.2.2.2.2
    cases hpk : (g t).ph k with
    | idle => exact hcall_B t le_rfl hst hao hbo hkx (by simp [NoopPh, hpk])
    | moving y =>
      rw [hpk] at hphk
      rcases hphk with ⟨rfl, _⟩ | rfl
      · exact hcall_B t le_rfl hst hao hbo hkx (by simp [NoopPh, hpk])
      · exact hfinish_moving t le_rfl hst hao hbo hkx hpk
    | looked Fr τ cf =>
      rw [hpk] at hphk
      rcases hphk.2 with ⟨heq, _⟩ | ⟨hkeq, _⟩
      · exact hcall_B t le_rfl hst hao hbo hkx (by simp [NoopPh, hpk, hst.2.2.2.2.2.2.1, hphk.1, heq])
      · linarith [hC₀ k hka hkb]
  by_contra hno
  have hsym_any : ∀ t, tS ≤ t → Sym23Inv (runRule phaseTwoRule form F) p₀ a b k x K0 pa0 (g t) →
      (g t).lt a = symmetry ∨ (g t).lt b = symmetry := by
    intro t ht hst
    rcases hst.2.2.2.2.2.2.2.1 with ha | ⟨hao, _⟩
    · exact Or.inl ha
    · rcases hst.2.2.2.2.2.2.2.2.1 with hb | ⟨hbo, _⟩
      · exact Or.inr hb
      · exact absurd (hfinish t ht hst hao hbo) hno
  have hS : ∀ m, Sym23Inv (runRule phaseTwoRule form F) p₀ a b k x K0 pa0 (g (tS + m)) := by
    intro m
    induction m with
    | zero => simpa using hinv
    | succ m ih =>
      rw [show tS + (m + 1) = tS + m + 1 by omega, hrun.step (tS + m)]
      exact step_sym23Inv form F hF hp₀ hab hka hkb hx' hC₀ hpa0 hk0 hk_min hC₀_sym hfull_a ih
        (hsym_any _ (by omega) ih) (fr (tS + m)) (hax (tS + m)) (tr (tS + m)) (ev (tS + m))
  have hS' : ∀ t, tS ≤ t → Sym23Inv (runRule phaseTwoRule form F) p₀ a b k x K0 pa0 (g t) := fun t ht => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht; exact hS m
  have hkx_exists : ∃ t₁ ≥ tS, (g t₁).pos k 1 < x := by
    by_contra hge
    have hge' : ∀ t, tS ≤ t → x ≤ (g t).pos k 1 := fun t ht => le_of_not_gt fun h => hge ⟨t, ht, h⟩
    have hab_sym : ∀ t, tS ≤ t → (g t).lt a = symmetry ∧ (g t).lt b = symmetry := by
      intro t ht
      have hst := hS' t ht
      refine ⟨?_, ?_⟩
      · rcases hst.2.2.2.2.2.2.2.1 with h | ⟨_, hkx⟩
        · exact h
        · linarith [hge' t ht]
      · rcases hst.2.2.2.2.2.2.2.2.1 with h | ⟨_, hkx⟩
        · exact h
        · linarith [hge' t ht]
    obtain ⟨lk, ck, hlk_ge, hlk_lt, hidle_lk, hphk, hevk⟩ := fresh_look_compute hrun k tS
    have hkl_pos : (g lk).pos k 1 = p₀ k 1 := by
      have hph := (hS' lk hlk_ge).2.2.2.2.2.2.2.2.2.2.2; rw [hidle_lk] at hph
      exact hph.resolve_right (not_lt_of_ge (hge' lk hlk_ge))
    have hdest : (g (ck + 1)).ph k = .moving !₂[K0, 2 * x - p₀ k 1] := by
      rw [target_after hrun hphk hevk]; simp only [moveTo]
      congr 1
      have hv := sym23_view_k form F hF hp₀ hab hka hkb hx' hC₀ hpa0 hk0 hk_min hC₀_sym hfull_a
        (hS' lk hlk_ge) (Or.inl (hab_sym lk hlk_ge).1) (Or.inl hkl_pos) (hax lk k)
      exact hv.2.2.1 hkl_pos (hab_sym lk hlk_ge).1 (hab_sym lk hlk_ge).2
    obtain ⟨ta, hta, _, _, hpos_ta, _⟩ := moving_until_arrive hrun hdest
    have hlt_ta : (g (ta + 1)).pos k 1 < x := by rw [hpos_ta]; simp [hkx_dest]
    exact hge ⟨ta + 1, by omega, hlt_ta⟩
  obtain ⟨t₁, ht₁, hkx₁⟩ := hkx_exists
  have hkx_all : ∀ t, t₁ ≤ t → (g t).pos k 1 < x := by
    intro t ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    clear ht
    induction d with
    | zero => simpa using hkx₁
    | succ d ih =>
      have hst := hS' (t₁ + d) (by omega)
      rw [show t₁ + (d + 1) = t₁ + d + 1 by omega, hrun.step (t₁ + d)]
      cases he : ev (t₁ + d) with
      | idle => exact ih
      | look i => dsimp [gstep]; cases (g (t₁ + d)).ph i <;> exact ih
      | compute i => dsimp [gstep]; cases (g (t₁ + d)).ph i <;> exact ih
      | progress i q =>
        dsimp [gstep]
        cases hpi : (g (t₁ + d)).ph i with
        | idle => exact ih
        | looked _ _ _ => exact ih
        | moving y =>
          dsimp only; split_ifs with hq
          · by_cases hik : i = k
            · subst hik; simp only [Function.update_self]
              have hphk := hst.2.2.2.2.2.2.2.2.2.2.2; rw [hpi] at hphk
              rcases hphk with ⟨rfl, _⟩ | rfl
              · rw [segment_same, Set.mem_singleton_iff] at hq; rw [hq]; exact ih
              · obtain ⟨α, β, hα, hβ, hab', rfl⟩ := hq
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
                have : α * x + β * x = x := by rw [← add_mul, hab', one_mul]
                rcases eq_or_lt_of_le hα with rfl | hαp <;> nlinarith [hC₀ i hka hkb, hx', ih]
            · simp [Function.update_of_ne (Ne.symm hik), ih]
          · exact ih
      | arrive i =>
        dsimp [gstep]
        cases hpi : (g (t₁ + d)).ph i with
        | idle => exact ih
        | looked _ _ _ => exact ih
        | moving y =>
          by_cases hik : i = k
          · subst hik; simp only [Function.update_self]
            have hphk := hst.2.2.2.2.2.2.2.2.2.2.2; rw [hpi] at hphk
            rcases hphk with ⟨rfl, _⟩ | rfl
            · exact ih
            · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith [hC₀ i hka hkb, hx']
          · simp [Function.update_of_ne (Ne.symm hik), ih]
  have ha_stays_off : ∀ s, t₁ ≤ s → (g s).lt a = off → ∀ t, s ≤ t → (g t).lt a = off := by
    intro s hs hao t ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    clear ht
    induction d with
    | zero => simpa using hao
    | succ d ih =>
      have hst := hS' (s + d) (by omega)
      rw [show s + (d + 1) = s + d + 1 by omega, hrun.step (s + d)]
      cases he : ev (s + d) with
      | idle => exact ih
      | look i => dsimp [gstep]; cases (g (s + d)).ph i <;> exact ih
      | progress i q => dsimp [gstep]; cases (g (s + d)).ph i with | moving _ => dsimp only; split_ifs <;> exact ih | _ => exact ih
      | arrive i => dsimp [gstep]; cases (g (s + d)).ph i <;> exact ih
      | compute i =>
        dsimp [gstep]
        cases hpi : (g (s + d)).ph i with
        | idle => exact ih
        | moving _ => exact ih
        | looked Fr τ cf =>
          by_cases hia : i = a
          · subst hia
            have hpha := hst.2.2.2.2.2.2.2.2.2.1; rw [hpi] at hpha
            simp only [Function.update_self]
            rcases hpha.1 with h1 | ⟨h1, _⟩ <;> [exact h1.trans ih; exact h1]
          · simp [Function.update_of_ne (Ne.symm hia), ih]
  -- Step 2: a turns off at some t₂ ≥ t₁:
  have ha_off_exists : ∃ t₂ ≥ t₁, (g t₂).lt a = off := by
    by_cases hao : (g t₁).lt a = off
    · exact ⟨t₁, le_rfl, hao⟩
    · obtain ⟨la, ca, hla_ge, hla_lt, _, hpha, heva⟩ := fresh_look_compute hrun a t₁
      by_cases haol : (g la).lt a = off
      · exact ⟨la, hla_ge, haol⟩
      · have has : (g la).lt a = symmetry :=
          (hS' la (by omega)).2.2.2.2.2.2.2.1.resolve_right (fun h => haol h.1)
        refine ⟨ca + 1, by omega, ?_⟩
        rw [light_after hrun hpha heva,
          sym23_view_ab form F hF hx' hC₀ (hS' la (by omega)) (hax la a) (Or.inl rfl) has,
          if_pos (hkx_all la hla_ge)]
  obtain ⟨t₂, ht₂, hao₂⟩ := ha_off_exists
  -- Step 3: b turns off at some t₃ ≥ t₂:
  have hb_off_exists : ∃ t₃ ≥ t₂, (g t₃).lt b = off := by
    by_cases hbo : (g t₂).lt b = off
    · exact ⟨t₂, le_rfl, hbo⟩
    · obtain ⟨lb, cb, hlb_ge, hlb_lt, _, hphb, hevb⟩ := fresh_look_compute hrun b t₂
      by_cases hbol : (g lb).lt b = off
      · exact ⟨lb, hlb_ge, hbol⟩
      · have hbs : (g lb).lt b = symmetry :=
          (hS' lb (by omega)).2.2.2.2.2.2.2.2.1.resolve_right (fun h => hbol h.1)
        refine ⟨cb + 1, by omega, ?_⟩
        rw [light_after hrun hphb hevb,
          sym23_view_ab form F hF hx' hC₀ (hS' lb (by omega)) (hax lb b) (Or.inr rfl) hbs,
          if_pos (hkx_all lb (by omega))]
  obtain ⟨t₃, ht₃, hbo₃⟩ := hb_off_exists
  have hao₃ : (g t₃).lt a = off := ha_stays_off t₂ ht₂ hao₂ t₃ ht₃
  exact hno (hfinish t₃ (by omega) (hS' t₃ (by omega)) hao₃ hbo₃)

/-! #### Sub-stage S1: One robot (`a`) has `symmetry`, other (`b`) has `candidate` with `|b.0 - K0| ≤ |a.0 - K0|` → `Sym23Inv` → Leader -/

open Classical in
noncomputable def PhaseTwo.Sym1Inv {n : ℕ} (rule : Rule n) (p₀ : Config n) (a b : Fin n)
    (x K0 pa0 : ℝ) (g : GS n (Fin 6)) : Prop :=
  g.pos a = !₂[pa0, x] ∧
  g.lt a = symmetry ∧
  NoopPh rule g a ∧
  g.pos b 1 = x ∧
  (g.pos b 0 - K0) * (pa0 - K0) < 0 ∧
  |g.pos b 0 - K0| ≤ |pa0 - K0| ∧
  (g.lt b = candidate ∨ (g.lt b = symmetry ∧ g.pos b 0 = 2 * K0 - pa0)) ∧
  (∀ j, j ≠ a → j ≠ b → g.pos j = p₀ j ∧ g.lt j = off ∧ NoopPh rule g j) ∧
  (match g.ph b with
    | .idle => True
    | .moving y =>
        (g.lt b = symmetry → y = g.pos b) ∧
        y 1 = x ∧ (y 0 - K0) * (pa0 - K0) < 0 ∧ |y 0 - K0| ≤ |pa0 - K0|
    | .looked Fr _ cf =>
        let out := rule (oview .unlimited (opaqueSight n) Fr cf b)
        (g.lt b = candidate ∧ out.1 = candidate ∧
          (Fr.toGlobal out.2) 1 = x ∧
          ((Fr.toGlobal out.2) 0 - K0) * (pa0 - K0) < 0 ∧
          |(Fr.toGlobal out.2) 0 - K0| ≤ |pa0 - K0|) ∨
        (out.1 = symmetry ∧ g.pos b 0 = 2 * K0 - pa0 ∧ Fr.toGlobal out.2 = g.pos b))

open Classical in
theorem PhaseTwo.sym1_inj {n : ℕ} {rule : Rule n} {p₀ : Config n} {a b : Fin n} {x x' K0 pa0 : ℝ}
    {g : GS n (Fin 6)} (hp₀ : Function.Injective p₀) (hx' : x < x')
    (hC₀ : ∀ j, j ≠ a → j ≠ b → x' ≤ p₀ j 1)
    (hinv : Sym1Inv rule p₀ a b x K0 pa0 g) : Function.Injective g.pos := by
  obtain ⟨hpa, _, _, hb1, hopp, _, _, hC, _⟩ := hinv
  have hne_ab : g.pos a 0 ≠ g.pos b 0 := by
    rw [hpa]; simp only [Matrix.cons_val_zero]
    intro h; rw [← h] at hopp; nlinarith [sq_nonneg (pa0 - K0)]
  intro i j hij
  have h0 := congrArg (fun q : P => q 0) hij
  have h1 := congrArg (fun q : P => q 1) hij
  by_cases hia : i = a
  · subst hia
    by_cases hja : j = i; · exact hja.symm
    by_cases hjb : j = b; · subst hjb; exact absurd h0 hne_ab
    rw [hpa, (hC j hja hjb).1] at h1; simp at h1; linarith [hC₀ j hja hjb]
  · by_cases hib : i = b
    · subst hib
      by_cases hja : j = a; · subst hja; exact absurd h0.symm hne_ab
      by_cases hjb : j = i; · exact hjb.symm
      rw [hb1, (hC j hja hjb).1] at h1; linarith [hC₀ j hja hjb]
    · by_cases hja : j = a
      · subst hja; rw [hpa, (hC i hia hib).1] at h1; simp at h1; linarith [hC₀ i hia hib]
      · by_cases hjb : j = b
        · subst hjb; rw [hb1, (hC i hia hib).1] at h1; linarith [hC₀ i hia hib]
        · rw [(hC i hia hib).1, (hC j hja hjb).1] at hij; exact hp₀ hij

open Classical in
theorem PhaseTwo.sym1_view_a {n : ℕ} (form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    {p₀ : Config n} {a b : Fin n} {x x' K0 pa0 : ℝ} {g : GS n (Fin 6)}
    (hx' : x < x') (hC₀ : ∀ j, j ≠ a → j ≠ b → x' ≤ p₀ j 1)
    (hinv : Sym1Inv (runRule phaseTwoRule form F) p₀ a b x K0 pa0 g)
    {Fr : Frame} (hFr : AxF Fr) :
    runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr (cur g) a) =
      (symmetry, Fr.toLocal !₂[pa0, x]) := by
  obtain ⟨hpa, hla, _, hb1, _, _, hlb, hC, _⟩ := hinv
  set v := oview .unlimited (opaqueSight n) Fr (cur g) a
  have hown : v.own = Fr.toLocal !₂[pa0, x] := by simp [v, oview, cur, hpa]
  have hlt : v.ownLight = some symmetry := by simp [v, oview, cur, hla]
  have hnd : v.ownLight ≠ some done := by rw [hlt]; decide
  have hnl : ¬ hasColour v leader := by
    rintro ⟨q, hq, hql⟩; rw [mem_othersLights] at hq
    rcases hq with rfl | ⟨m, _, rfl⟩
    · exact absurd (hla.symm.trans hql) (by decide)
    · by_cases hma : m = a; · subst hma; exact absurd (hla.symm.trans hql) (by decide)
      by_cases hmb : m = b
      · subst hmb; rcases hlb with hc | ⟨hs, _⟩ <;> [exact absurd (hc.symm.trans hql) (by decide); exact absurd (hs.symm.trans hql) (by decide)]
      · exact absurd ((hC m hma hmb).2.1.symm.trans hql) (by decide)
  have hp2 : usePhaseTwo v := Or.inl ⟨(v.own, symmetry), by
    rw [mem_othersLights]; exact Or.inl (by simp [v, oview, cur, hla]), rfl⟩
  rw [runRule_r0, dispatch_phaseTwo phaseTwoRule form F hF v hnd hnl hp2,
    phaseTwoRule_symmetry F (r0 v) hlt]
  have hnex : ¬ ∃ q ∈ (show Finset (P × Fin 6) from (r0 v).othersLights), q.2 = off ∧ q.1 1 < (r0 v).own 1 := by
    rintro ⟨q, hq, _, hqlt⟩
    change q ∈ (show Finset (P × Fin 6) from v.othersLights) at hq
    rw [mem_othersLights] at hq
    rcases hq with rfl | ⟨m, _, rfl⟩
    · exact lt_irrefl _ hqlt
    · dsimp only [cur] at hqlt; rw [show (r0 v).own = Fr.toLocal !₂[pa0, x] from hown, loc1_lt_iff hFr] at hqlt
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hqlt
      by_cases hma : m = a; · subst hma; rw [hpa] at hqlt; simp at hqlt
      by_cases hmb : m = b; · subst hmb; linarith
      rw [(hC m hma hmb).1] at hqlt; linarith [hC₀ m hma hmb]
  rw [if_neg hnex]; exact Prod.ext rfl hown

open Classical in
theorem PhaseTwo.sym1_view_C0 {n : ℕ} (form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    {p₀ : Config n} {a b : Fin n} {x x' K0 pa0 : ℝ} {g : GS n (Fin 6)}
    (hp₀ : Function.Injective p₀) (hx' : x < x') (hC₀ : ∀ j, j ≠ a → j ≠ b → x' ≤ p₀ j 1)
    (hinv : Sym1Inv (runRule phaseTwoRule form F) p₀ a b x K0 pa0 g)
    (hbc : g.lt b = candidate)
    {Fr : Frame} (hFr : AxF Fr) {j : Fin n} (hja : j ≠ a) (hjb : j ≠ b) :
    runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr (cur g) j) =
      (off, Fr.toLocal (p₀ j)) := by
  have hinj := sym1_inj hp₀ hx' hC₀ hinv
  obtain ⟨hpa, hla, _, hb1, _, _, _, hC, _⟩ := hinv
  have hposj : g.pos j = p₀ j := (hC j hja hjb).1
  have hltj : g.lt j = off := (hC j hja hjb).2.1
  set v := oview .unlimited (opaqueSight n) Fr (cur g) j
  have hown : v.own = Fr.toLocal (p₀ j) := by simp [v, oview, cur, hposj]
  have hlt : v.ownLight = some off := by simp [v, oview, cur, hltj]
  have hnd : v.ownLight ≠ some done := by rw [hlt]; decide
  have hnl : ¬ hasColour v leader := by
    rintro ⟨q, hq, hql⟩; rw [mem_othersLights] at hq
    rcases hq with rfl | ⟨m, _, rfl⟩
    · exact absurd (hltj.symm.trans hql) (by decide)
    · by_cases hma : m = a; · subst hma; exact absurd (hla.symm.trans hql) (by decide)
      by_cases hmb : m = b; · subst hmb; exact absurd (hbc.symm.trans hql) (by decide)
      exact absurd ((hC m hma hmb).2.1.symm.trans hql) (by decide)
  by_cases hp2 : usePhaseTwo v
  · rw [runRule_r0, dispatch_phaseTwo phaseTwoRule form F hF v hnd hnl hp2]
    have hnsym : ¬ ∃ p ∈ (show Finset (P × Fin 6) from (r0 v).othersLights),
        ∃ q ∈ (show Finset (P × Fin 6) from (r0 v).othersLights),
          p.2 = symmetry ∧ q.2 = symmetry ∧ p.1 ≠ q.1 ∧ p.1 1 = q.1 1 ∧ p.1 1 < (r0 v).own 1 := by
      rintro ⟨p, hp, q, hq, hps, hqs, hpq, _, _⟩
      have get_a : ∀ r ∈ (show Finset (P × Fin 6) from v.othersLights), r.2 = symmetry → r.1 = Fr.toLocal (g.pos a) := by
        intro r hr hrs; rw [mem_othersLights] at hr
        rcases hr with rfl | ⟨m, _, rfl⟩
        · exact absurd (hltj.symm.trans hrs) (by decide)
        · by_cases hma : m = a; · subst hma; rfl
          by_cases hmb : m = b; · subst hmb; exact absurd (hbc.symm.trans hrs) (by decide)
          exact absurd ((hC m hma hmb).2.1.symm.trans hrs) (by decide)
      exact hpq ((get_a p hp hps).trans (get_a q hq hqs).symm)
    rw [phaseTwoRule_off_no_two F (r0 v) hlt hnsym]
    exact Prod.ext rfl hown
  · rw [runRule_r0, dispatch_phaseOne phaseTwoRule form F hF v hnd hnl hp2]
    obtain ⟨l, hlj, hsee, hseg⟩ := near_visible g.pos hinj j a (Ne.symm hja)
    have hlne : g.pos l ≠ g.pos j := fun h => hlj (hinj h)
    obtain ⟨β, hβ0, _, hcoord⟩ := seg_coord hseg hlne
    have hl1 : g.pos l 1 < p₀ j 1 := by
      have hc1 := hcoord 1; rw [hposj, hpa] at hc1
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc1
      nlinarith [hC₀ j hja hjb]
    have hmem_l : (Fr.toLocal (g.pos l), g.lt l) ∈ (show Finset (P × Fin 6) from v.othersLights) := by
      rw [mem_othersLights]; exact Or.inr ⟨l, (mem_inSight_unlimited _ j l).2 ⟨hlj, hsee⟩, rfl⟩
    have hlo : g.lt l = off := by
      by_cases hla' : l = a
      · subst hla'; exact absurd (Or.inl ⟨_, hmem_l, hla⟩) hp2
      · by_cases hlb' : l = b
        · subst hlb'
          have hc1 := hcoord 1; rw [hposj, hpa, hb1] at hc1
          simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc1
          -- β = 1! So b = a, contradiction with hne_ab!
          have hβ1 : β = 1 := by nlinarith [hC₀ j hja hjb]
          have hba : g.pos l = g.pos a := by
            ext m; have := hcoord m; rw [hβ1] at this; linarith
          exact absurd (hinj hba) hla'
        · exact (hC l hla' hlb').2.1
    have hseen_l : Fr.toLocal (g.pos l) ∈ otherPositions v := by
      refine Finset.mem_erase.2 ⟨?_, ?_⟩
      · rw [hown]; intro heq; exact hlne (by rw [hposj]; exact toLocal_inj Fr heq)
      · rw [mem_seen]; exact Or.inr ⟨l, (mem_inSight_unlimited _ j l).2 ⟨hlj, hsee⟩, rfl⟩
    have hlt_l : (Fr.toLocal (g.pos l)) 1 < v.own 1 := by rw [hown, loc1_lt_iff hFr]; exact hl1
    have := phaseOne_stay_of_left_off (r0 v) hlt _ hmem_l hseen_l hlt_l hlo
    simpa [r0, hown] using this

open Classical in
theorem PhaseTwo.sym1_view_b {n : ℕ} (form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    {p₀ : Config n} {a b : Fin n} {x x' K0 pa0 : ℝ} {g : GS n (Fin 6)}
    (hp₀ : Function.Injective p₀) (hab : a ≠ b) (hx' : x < x')
    (hC₀ : ∀ j, j ≠ a → j ≠ b → x' ≤ p₀ j 1)
    (hL'_ne : ∃ u, u ≠ a ∧ u ≠ b ∧ p₀ u 1 = x')
    (hK0 : K0 = (∑ j ∈ Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x'), p₀ j 0) /
      ((Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x')).card : ℝ))
    (hinv : Sym1Inv (runRule phaseTwoRule form F) p₀ a b x K0 pa0 g)
    (hbc : g.lt b = candidate)
    {Fr : Frame} (hFr : AxF Fr) :
    let out := runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr (cur g) b)
    if |g.pos b 0 - K0| < |pa0 - K0| then out.1 = candidate ∧ Fr.toGlobal out.2 = !₂[2 * K0 - pa0, x]
    else out.1 = symmetry ∧ Fr.toGlobal out.2 = g.pos b := by
  obtain ⟨hpa, hla, _, hb1, hopp, hle_d, _, hC, _⟩ := hinv
  have hne_ab : g.pos a 0 ≠ g.pos b 0 := by
    rw [hpa]; simp only [Matrix.cons_val_zero]
    intro h; rw [← h] at hopp; nlinarith [sq_nonneg (pa0 - K0)]
  set v := oview .unlimited (opaqueSight n) Fr (cur g) b
  have hown : v.own = Fr.toLocal (g.pos b) := rfl
  have hlt : v.ownLight = some candidate := by simp [v, oview, cur, hbc]
  have hnd : v.ownLight ≠ some done := by rw [hlt]; decide
  have hnl : ¬ hasColour v leader := by
    rintro ⟨q, hq, hql⟩; rw [mem_othersLights] at hq
    rcases hq with rfl | ⟨m, _, rfl⟩
    · exact absurd (hbc.symm.trans hql) (by decide)
    · by_cases hma : m = a; · subst hma; exact absurd (hla.symm.trans hql) (by decide)
      by_cases hmb : m = b; · subst hmb; exact absurd (hbc.symm.trans hql) (by decide)
      exact absurd ((hC m hma hmb).2.1.symm.trans hql) (by decide)
  have hsee_a : SeesOpaque g.pos b a := by
    intro l hlb hla' hmem
    obtain ⟨β, hβ0, hβ1, hcoord⟩ := openSeg_coord hmem
    have hc1 := hcoord 1; rw [hb1, hpa] at hc1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc1
    rw [(hC l hla' hlb).1] at hc1; linarith [hC₀ l hla' hlb]
  have hmem_a : (Fr.toLocal !₂[pa0, x], symmetry) ∈ (show Finset (P × Fin 6) from v.othersLights) := by
    rw [mem_othersLights]
    exact Or.inr ⟨a, (mem_inSight_unlimited _ b a).2 ⟨hab, hsee_a⟩, by simp [cur, hpa, hla]⟩
  have hp2 : usePhaseTwo v := Or.inl ⟨_, hmem_a, rfl⟩
  rw [runRule_r0, dispatch_phaseTwo phaseTwoRule form F hF v hnd hnl hp2]
  have hnr : nearestRight (r0 v) =
      (Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x')).image (fun j => Fr.toLocal (p₀ j)) :=
    col_L'_eq hp₀ hx' hC₀ (by simp [cur, hpa]) (by simp [cur, hb1]) (fun j hja hjb => by simp [cur, (hC j hja hjb).1]) hL'_ne hFr (Or.inr rfl)
  have hL'_nonempty : (nearestRight (r0 v)).Nonempty := by
    rw [hnr]; obtain ⟨u, hua, hub, hu1⟩ := hL'_ne
    exact ⟨Fr.toLocal (p₀ u), Finset.mem_image_of_mem _ (by simp [hua, hub, hu1])⟩
  have hr' : ∃ q ∈ (show Finset (P × Fin 6) from (r0 v).othersLights),
      q.1 ≠ (r0 v).own ∧ q.1 1 = (r0 v).own 1 ∧ (q.2 = candidate ∨ q.2 = symmetry) := by
    refine ⟨(Fr.toLocal !₂[pa0, x], symmetry), hmem_a, ?_, ?_, Or.inr rfl⟩
    · intro h; apply hne_ab; rw [hpa]; exact congrArg (fun u : P => u 0) (toLocal_inj Fr h)
    · rw [show (r0 v).own = Fr.toLocal (g.pos b) from hown, loc1 hFr, loc1 hFr, hb1]; simp
  have huniq : ∀ q ∈ (show Finset (P × Fin 6) from (r0 v).othersLights),
      q.1 ≠ (r0 v).own → q.1 1 = (r0 v).own 1 → (q.2 = candidate ∨ q.2 = symmetry) →
      q = (Fr.toLocal !₂[pa0, x], symmetry) := by
    intro q hq hne _ _
    change q ∈ (show Finset (P × Fin 6) from v.othersLights) at hq
    rw [mem_othersLights] at hq
    rcases hq with rfl | ⟨m, _, rfl⟩
    · exact absurd rfl hne
    · by_cases hma : m = a; · subst hma; simp [cur, hpa, hla]
      by_cases hmb : m = b; · subst hmb; exact absurd rfl hne
      exfalso; rcases ‹_ ∨ _› with hc | hs
      · exact absurd ((hC m hma hmb).2.1.symm.trans hc) (by decide)
      · exact absurd ((hC m hma hmb).2.1.symm.trans hs) (by decide)
  rw [phaseTwoRule_candidate_sym F (r0 v) hlt hr' huniq rfl hL'_nonempty]
  have hK0_loc : (∑ p ∈ nearestRight (r0 v), p 0) / ((nearestRight (r0 v)).card : ℝ) =
      Fr.scale * (Fr.R 0 0 * (K0 - Fr.origin 0)) := by
    rw [hnr]; exact col_K0_loc hp₀ hL'_ne hK0 hFr
  have hd_b : |(r0 v).own 0 - Fr.scale * (Fr.R 0 0 * (K0 - Fr.origin 0))| = Fr.scale * |g.pos b 0 - K0| := by
    rw [show (r0 v).own = Fr.toLocal (g.pos b) from hown, loc0 hFr]
    have e : Fr.scale * (Fr.R 0 0 * (g.pos b 0 - Fr.origin 0)) - Fr.scale * (Fr.R 0 0 * (K0 - Fr.origin 0)) =
        Fr.scale * (Fr.R 0 0 * (g.pos b 0 - K0)) := by ring
    rw [e, abs_mul, abs_mul, abs_of_pos Fr.scale_pos]
    rcases axF_sign hFr with hs | hs <;> simp [hs]
  have hd_a : |(Fr.toLocal !₂[pa0, x]) 0 - Fr.scale * (Fr.R 0 0 * (K0 - Fr.origin 0))| = Fr.scale * |pa0 - K0| := by
    rw [loc0 hFr]; simp only [Matrix.cons_val_zero]
    have e : Fr.scale * (Fr.R 0 0 * (pa0 - Fr.origin 0)) - Fr.scale * (Fr.R 0 0 * (K0 - Fr.origin 0)) =
        Fr.scale * (Fr.R 0 0 * (pa0 - K0)) := by ring
    rw [e, abs_mul, abs_mul, abs_of_pos Fr.scale_pos]
    rcases axF_sign hFr with hs | hs <;> simp [hs]
  dsimp only
  rw [hK0_loc, hd_b, hd_a]
  by_cases hlt_d : |g.pos b 0 - K0| < |pa0 - K0|
  · have h1 : Fr.scale * |g.pos b 0 - K0| < Fr.scale * |pa0 - K0| := mul_lt_mul_of_pos_left hlt_d Fr.scale_pos
    rw [if_pos hlt_d, if_pos h1]
    refine ⟨rfl, ?_⟩
    ext m; fin_cases m
    · change (Fr.toGlobal _).ofLp 0 = 2 * K0 - pa0
      rw [glob0 hFr]; simp only [Matrix.cons_val_zero]; rw [loc0 hFr]; simp only [Matrix.cons_val_zero]
      rcases axF_sign hFr with hs | hs <;> rw [hs] <;> field_simp [Fr.scale_pos.ne'] <;> ring
    · change (Fr.toGlobal _).ofLp 1 = x
      rw [glob1 hFr]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show (r0 v).own = Fr.toLocal (g.pos b) from hown, loc1 hFr, hb1]
      field_simp [Fr.scale_pos.ne']; ring
  · have heq_d : |g.pos b 0 - K0| = |pa0 - K0| := le_antisymm hle_d (le_of_not_gt hlt_d)
    have h1 : ¬ (Fr.scale * |g.pos b 0 - K0| < Fr.scale * |pa0 - K0|) := by rw [heq_d]; exact lt_irrefl _
    have h2 : Fr.scale * |g.pos b 0 - K0| = Fr.scale * |pa0 - K0| := by rw [heq_d]
    rw [if_neg hlt_d, if_neg h1, if_pos h2]
    exact ⟨rfl, by rw [show (r0 v).own = Fr.toLocal (g.pos b) from hown, Fr.toGlobal_toLocal]⟩

open Classical in
theorem PhaseTwo.step_sym1Inv {n : ℕ} (form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    {p₀ : Config n} {a b : Fin n} {x x' K0 pa0 : ℝ}
    (hp₀ : Function.Injective p₀) (hab : a ≠ b) (hx' : x < x')
    (hC₀ : ∀ j, j ≠ a → j ≠ b → x' ≤ p₀ j 1)
    (hL'_ne : ∃ u, u ≠ a ∧ u ≠ b ∧ p₀ u 1 = x')
    (hK0 : K0 = (∑ j ∈ Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x'), p₀ j 0) /
      ((Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x')).card : ℝ))
    {g : GS n (Fin 6)} (hinv : Sym1Inv (runRule phaseTwoRule form F) p₀ a b x K0 pa0 g)
    (hbc : g.lt b = candidate)
    (fr : Fin n → Frame) (hfr : ∀ j, AxF (fr j)) (tr : Fin n → ℝ) (e : Ev n P) :
    Sym1Inv (runRule phaseTwoRule form F) p₀ a b x K0 pa0
      (gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwoRule form F) g fr tr e) := by
  obtain ⟨hpa, hla, hna, hb1, hopp, hle_d, hlb, hC, hphb⟩ := hinv
  have hinv0 : Sym1Inv (runRule phaseTwoRule form F) p₀ a b x K0 pa0 g :=
    ⟨hpa, hla, hna, hb1, hopp, hle_d, hlb, hC, hphb⟩
  have hpa0_ne : pa0 ≠ K0 := fun h => by rw [h, sub_self, mul_zero] at hopp; exact lt_irrefl _ hopp
  cases e with
  | idle => exact hinv0
  | look i =>
    dsimp [gstep]
    cases hpi : g.ph i with
    | looked _ _ _ => exact hinv0
    | moving _ => exact hinv0
    | idle =>
      by_cases hia : i = a
      · subst hia
        refine ⟨hpa, hla, ?_, hb1, hopp, hle_d, hlb, fun j hja hjb => ?_,
          by simpa [Function.update_of_ne (Ne.symm hab)] using hphb⟩
        · simp only [NoopPh, Function.update_self, hla, hpa]
          rw [sym1_view_a form F hF hx' hC₀ hinv0 (hfr i)]
          exact ⟨rfl, (fr i).toGlobal_toLocal _⟩
        · have hjg := hC j hja hjb
          exact ⟨hjg.1, hjg.2.1, by simpa [NoopPh, Function.update_of_ne hja] using hjg.2.2⟩
      · by_cases hib : i = b
        · subst hib
          refine ⟨hpa, hla, by simpa [NoopPh, Function.update_of_ne hab] using hna,
            hb1, hopp, hle_d, hlb, fun j hja hjb => ?_, ?_⟩
          · have hjg := hC j hja hjb
            exact ⟨hjg.1, hjg.2.1, by simpa [NoopPh, Function.update_of_ne hjb] using hjg.2.2⟩
          · simp only [Function.update_self]
            have hv := sym1_view_b form F hF hp₀ hab hx' hC₀ hL'_ne hK0 hinv0 hbc (hfr i)
            split_ifs at hv with hlt_d
            · left
              refine ⟨hbc, hv.1, by rw [hv.2]; simp, ?_, ?_⟩
              · rw [hv.2]; simp only [Matrix.cons_val_zero]
                have : (2 * K0 - pa0 - K0) * (pa0 - K0) = -(pa0 - K0) ^ 2 := by ring
                rw [this]; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 hpa0_ne)]
              · rw [hv.2]; simp only [Matrix.cons_val_zero]
                rw [show 2 * K0 - pa0 - K0 = -(pa0 - K0) by ring, abs_neg]
            · right
              have heq_d : |g.pos i 0 - K0| = |pa0 - K0| := le_antisymm hle_d (le_of_not_gt hlt_d)
              have hmir : g.pos i 0 = 2 * K0 - pa0 := by
                rcases abs_eq_abs.1 heq_d with h | h
                · exfalso; rw [h] at hopp; nlinarith [sq_nonneg (pa0 - K0)]
                · linarith
              exact ⟨hv.1, hmir, hv.2⟩
        · refine ⟨hpa, hla, by simpa [NoopPh, Function.update_of_ne (Ne.symm hia)] using hna,
            hb1, hopp, hle_d, hlb, fun j hja hjb => ?_,
            by simpa [Function.update_of_ne (Ne.symm hib)] using hphb⟩
          by_cases hji : j = i
          · subst hji
            refine ⟨(hC j hja hjb).1, (hC j hja hjb).2.1, ?_⟩
            simp only [NoopPh, Function.update_self, (hC j hja hjb).1, (hC j hja hjb).2.1]
            rw [sym1_view_C0 form F hF hp₀ hx' hC₀ hinv0 hbc (hfr j) hja hjb]
            exact ⟨rfl, (fr j).toGlobal_toLocal _⟩
          · have hjg := hC j hja hjb
            exact ⟨hjg.1, hjg.2.1, by simpa [NoopPh, Function.update_of_ne hji] using hjg.2.2⟩
  | compute i =>
    dsimp [gstep]
    cases hpi : g.ph i with
    | idle => exact hinv0
    | moving _ => exact hinv0
    | looked Fr τ cf =>
      by_cases hia : i = a
      · subst hia
        have hno : (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr cf i)).1 = symmetry ∧
            Fr.toGlobal (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr cf i)).2 = !₂[pa0, x] := by
          simpa [NoopPh, hpi, hla, hpa] using hna
        refine ⟨hpa, by simp [Function.update_self, hno.1],
          by simp [NoopPh, Function.update_self, moveTo, hno.2, hpa],
          hb1, hopp, hle_d, by simp [Function.update_of_ne (Ne.symm hab), hlb],
          fun j hja hjb => ?_, by simpa [Function.update_of_ne (Ne.symm hab)] using hphb⟩
        have hjg := hC j hja hjb
        exact ⟨hjg.1, by simp [Function.update_of_ne hja, hjg.2.1],
          by simpa [NoopPh, Function.update_of_ne hja] using hjg.2.2⟩
      · by_cases hib : i = b
        · subst hib
          rw [hpi] at hphb
          rcases hphb with ⟨_, h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
          · refine ⟨hpa, by simp [Function.update_of_ne hab, hla],
              by simpa [NoopPh, Function.update_of_ne hab] using hna,
              hb1, hopp, hle_d, Or.inl (by simp [Function.update_self, h1]),
              fun j hja hjb => ?_, ?_⟩
            · have hjg := hC j hja hjb
              exact ⟨hjg.1, by simp [Function.update_of_ne hjb, hjg.2.1],
                by simpa [NoopPh, Function.update_of_ne hjb] using hjg.2.2⟩
            · simp only [Function.update_self, moveTo]
              exact ⟨fun h => absurd (h1.symm.trans h) (by decide), h2, h3, h4⟩
          · refine ⟨hpa, by simp [Function.update_of_ne hab, hla],
              by simpa [NoopPh, Function.update_of_ne hab] using hna,
              hb1, hopp, hle_d, Or.inr ⟨by simp [Function.update_self, h1], h2⟩,
              fun j hja hjb => ?_, ?_⟩
            · have hjg := hC j hja hjb
              exact ⟨hjg.1, by simp [Function.update_of_ne hjb, hjg.2.1],
                by simpa [NoopPh, Function.update_of_ne hjb] using hjg.2.2⟩
            · simp only [Function.update_self, moveTo]
              rw [h3]; exact ⟨fun _ => rfl, hb1, hopp, hle_d⟩
        · have hig := hC i hia hib
          have hno : (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr cf i)).1 = off ∧
              Fr.toGlobal (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr cf i)).2 = p₀ i := by
            simpa [NoopPh, hpi, hig.1, hig.2.1] using hig.2.2
          refine ⟨hpa, by simp [Function.update_of_ne (Ne.symm hia), hla],
            by simpa [NoopPh, Function.update_of_ne (Ne.symm hia)] using hna,
            hb1, hopp, hle_d, by simp [Function.update_of_ne (Ne.symm hib), hlb],
            fun j hja hjb => ?_, by simpa [Function.update_of_ne (Ne.symm hib)] using hphb⟩
          by_cases hji : j = i
          · subst hji; exact ⟨hig.1, by simp [Function.update_self, hno.1],
              by simp [NoopPh, Function.update_self, moveTo, hno.2, hig.1]⟩
          · have hjg := hC j hja hjb
            exact ⟨hjg.1, by simp [Function.update_of_ne hji, hjg.2.1],
              by simpa [NoopPh, Function.update_of_ne hji] using hjg.2.2⟩
  | progress i q =>
    dsimp [gstep]
    cases hpi : g.ph i with
    | idle => exact hinv0
    | looked _ _ _ => exact hinv0
    | moving y =>
      dsimp only; split_ifs with hq
      · by_cases hia : i = a
        · subst hia
          have hy : y = g.pos i := by simpa [NoopPh, hpi] using hna
          subst hy; rw [segment_same, Set.mem_singleton_iff] at hq; subst hq
          have hupd : Function.update g.pos i (g.pos i) = g.pos := Function.update_eq_self _ _
          simp only [hupd]; exact hinv0
        · by_cases hib : i = b
          · subst hib; rw [hpi] at hphb
            obtain ⟨α, β, hα, hβ, hab', rfl⟩ := hq
            have hq1 : ((α • g.pos i + β • y) : P) 1 = x := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb1, hphb.2.1]
              rw [← add_mul, hab', one_mul]
            have hq0_sub : ((α • g.pos i + β • y) : P) 0 - K0 =
                α * (g.pos i 0 - K0) + β * (y 0 - K0) := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              have : α * K0 + β * K0 = K0 := by rw [← add_mul, hab', one_mul]
              linarith
            have hq_opp : (((α • g.pos i + β • y) : P) 0 - K0) * (pa0 - K0) < 0 := by
              rw [hq0_sub]
              have : (α * (g.pos i 0 - K0) + β * (y 0 - K0)) * (pa0 - K0) =
                  α * ((g.pos i 0 - K0) * (pa0 - K0)) + β * ((y 0 - K0) * (pa0 - K0)) := by ring
              rw [this]; rcases eq_or_lt_of_le hα with rfl | hαp <;> nlinarith [hphb.2.2.1]
            have hq_le : |((α • g.pos i + β • y) : P) 0 - K0| ≤ |pa0 - K0| := by
              rw [hq0_sub]
              calc |α * (g.pos i 0 - K0) + β * (y 0 - K0)|
                  ≤ |α * (g.pos i 0 - K0)| + |β * (y 0 - K0)| := abs_add_le _ _
                _ = α * |g.pos i 0 - K0| + β * |y 0 - K0| := by
                    rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
                _ ≤ α * |pa0 - K0| + β * |pa0 - K0| := by nlinarith [hphb.2.2.2]
                _ = |pa0 - K0| := by rw [← add_mul, hab', one_mul]
            refine ⟨by simp [Function.update_of_ne hab, hpa], hla,
              by simpa [NoopPh, Function.update_of_ne hab] using hna,
              by simp only [Function.update_self, hq1],
              by simp only [Function.update_self]; exact hq_opp,
              by simp only [Function.update_self]; exact hq_le,
              Or.inl hbc, fun j hja hjb => ?_,
              by rw [hpi]; exact ⟨fun h => absurd (hbc.symm.trans h) (by decide), hphb.2⟩⟩
            have hjg := hC j hja hjb
            exact ⟨by simp [Function.update_of_ne hjb, hjg.1], hjg.2.1,
              by simpa [NoopPh, Function.update_of_ne hjb] using hjg.2.2⟩
          · have hig := hC i hia hib
            have hy : y = p₀ i := by simpa [NoopPh, hpi, hig.1] using hig.2.2
            subst hy; rw [hig.1, segment_same, Set.mem_singleton_iff] at hq; subst hq
            have hupd : Function.update g.pos i (p₀ i) = g.pos := by rw [← hig.1]; exact Function.update_eq_self _ _
            simp only [hupd]; exact hinv0
      · exact hinv0
  | arrive i =>
    dsimp [gstep]
    cases hpi : g.ph i with
    | idle => exact hinv0
    | looked _ _ _ => exact hinv0
    | moving y =>
      by_cases hia : i = a
      · subst hia
        have hy : y = g.pos i := by simpa [NoopPh, hpi] using hna
        subst hy
        have hupd : Function.update g.pos i (g.pos i) = g.pos := Function.update_eq_self _ _
        refine ⟨by simp [hupd, hpa], hla, by simp [NoopPh, Function.update_self],
          by simp [hupd, hb1], by simp [hupd, hopp], by simp [hupd, hle_d],
          by simpa [hupd] using hlb, fun j hja hjb => ?_,
          by simpa [hupd, Function.update_of_ne (Ne.symm hab)] using hphb⟩
        have hjg := hC j hja hjb
        exact ⟨by simp [hupd, hjg.1], hjg.2.1, by simpa [NoopPh, hupd, Function.update_of_ne hja] using hjg.2.2⟩
      · by_cases hib : i = b
        · subst hib; rw [hpi] at hphb
          refine ⟨by simp [Function.update_of_ne hab, hpa], hla,
            by simpa [NoopPh, Function.update_of_ne hab] using hna,
            by simp [Function.update_self, hphb.2.1],
            by simp [Function.update_self, hphb.2.2.1],
            by simp [Function.update_self, hphb.2.2.2],
            Or.inl hbc, fun j hja hjb => ?_, by simp [Function.update_self]⟩
          have hjg := hC j hja hjb
          exact ⟨by simp [Function.update_of_ne hjb, hjg.1], hjg.2.1,
            by simpa [NoopPh, Function.update_of_ne hjb] using hjg.2.2⟩
        · have hig := hC i hia hib
          have hy : y = p₀ i := by simpa [NoopPh, hpi, hig.1] using hig.2.2
          subst hy
          have hupd : Function.update g.pos i (p₀ i) = g.pos := by rw [← hig.1]; exact Function.update_eq_self _ _
          refine ⟨by simp [hupd, hpa], hla, by simpa [NoopPh, hupd, Function.update_of_ne (Ne.symm hia)] using hna,
            by simp [hupd, hb1], by simp [hupd, hopp], by simp [hupd, hle_d],
            by simpa [hupd] using hlb, fun j hja hjb => ?_,
            by simpa [hupd, Function.update_of_ne (Ne.symm hib)] using hphb⟩
          by_cases hji : j = i
          · subst hji; exact ⟨by simp [hupd, hig.1], hig.2.1, by simp [NoopPh, Function.update_self]⟩
          · have hjg := hC j hja hjb
            exact ⟨by simp [hupd, hjg.1], hjg.2.1, by simpa [NoopPh, hupd, Function.update_of_ne hji] using hjg.2.2⟩

open Classical in
theorem PhaseTwo.symOne_to_leader {n : ℕ} (form : PatternRule) (F : Multiset P)
    (hF : 2 < F.card) (hcard : F.card = n)
    {g : ℕ → GS n (Fin 6)} {fr : ℕ → Fin n → Frame} {tr : ℕ → Fin n → ℝ} {ev : ℕ → Ev n P}
    (hrun : OpaqueRun (runRule phaseTwoRule form F) g fr tr ev) (hax : OneAxis fr)
    {p₀ : Config n} {a b k : Fin n} {x x' K0 pa0 : ℝ}
    (hp₀ : Function.Injective p₀) (hab : a ≠ b) (hka : k ≠ a) (hkb : k ≠ b)
    (hx' : x < x') (hC₀ : ∀ j, j ≠ a → j ≠ b → x' ≤ p₀ j 1)
    (hL'_ne : ∃ u, u ≠ a ∧ u ≠ b ∧ p₀ u 1 = x')
    (hK0 : K0 = (∑ j ∈ Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x'), p₀ j 0) /
      ((Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x')).card : ℝ))
    (hk0 : p₀ k 0 = K0) (hk_min : ∀ j, j ≠ a → j ≠ b → p₀ j 0 = K0 → p₀ k 1 ≤ p₀ j 1)
    (hC₀_sym : ∀ j, j ≠ a → j ≠ b → ∃ j', j' ≠ a ∧ j' ≠ b ∧ p₀ j' 0 = 2 * K0 - p₀ j 0 ∧ p₀ j' 1 = p₀ j 1)
    (hfull_a : ∀ j, j ≠ a → j ≠ b → ∀ l, l ≠ a → l ≠ b → l ≠ j → p₀ l ∉ openSegment ℝ !₂[pa0, x] (p₀ j))
    {tS1 : ℕ} (hinv : Sym1Inv (runRule phaseTwoRule form F) p₀ a b x K0 pa0 (g tS1)) :
    ∃ t ≥ tS1, Leader (g t) ∧ PendingNoops (runRule phaseTwoRule form F) (g t) := by
  have hpa0_ne : pa0 ≠ K0 := fun h => by
    have hopp := hinv.2.2.2.2.1; rw [h, sub_self, mul_zero] at hopp; exact lt_irrefl _ hopp
  have hfinish : ∀ t, tS1 ≤ t → Sym1Inv (runRule phaseTwoRule form F) p₀ a b x K0 pa0 (g t) →
      (g t).lt b = symmetry →
      ∃ t' ≥ tS1, Leader (g t') ∧ PendingNoops (runRule phaseTwoRule form F) (g t') := by
    intro t ht hst hbs
    have hb0 : (g t).pos b 0 = 2 * K0 - pa0 := by
      rcases hst.2.2.2.2.2.2.1 with hbc | ⟨_, h0⟩
      · exact absurd (hbc.symm.trans hbs) (by decide)
      · exact h0
    have hpb_eq : (g t).pos b = !₂[2 * K0 - pa0, x] := by
      ext m; fin_cases m <;> [exact hb0; exact hst.2.2.2.1]
    have h23 : Sym23Inv (runRule phaseTwoRule form F) p₀ a b k x K0 pa0 (g t) := by
      refine ⟨hst.1, hpb_eq, fun j hja hjb _ => hst.2.2.2.2.2.2.2.1 j hja hjb,
        by rw [(hst.2.2.2.2.2.2.2.1 k hka hkb).1]; exact hk0,
        by rw [(hst.2.2.2.2.2.2.2.1 k hka hkb).1]; linarith [hC₀ k hka hkb],
        by rw [(hst.2.2.2.2.2.2.2.1 k hka hkb).1],
        (hst.2.2.2.2.2.2.2.1 k hka hkb).2.1, Or.inl hst.2.1, Or.inl hbs, ?_, ?_, ?_⟩
      · have hna := hst.2.2.1
        cases hph : (g t).ph a with
        | idle => trivial
        | moving y => simpa [NoopPh, hph] using hna
        | looked Fr τ cf =>
          have hno : (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr cf a)).1 = (g t).lt a ∧
              Fr.toGlobal (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr cf a)).2 = (g t).pos a := by
            simpa [NoopPh, hph] using hna
          exact ⟨Or.inl hno.1, hno.2⟩
      · have hphb := hst.2.2.2.2.2.2.2.2
        cases hph : (g t).ph b with
        | idle => trivial
        | moving y => rw [hph] at hphb; exact hphb.1 hbs
        | looked Fr τ cf =>
          rw [hph] at hphb
          rcases hphb with ⟨hbc, _, _, _, _⟩ | ⟨h1, _, h3⟩
          · exact absurd (hbc.symm.trans hbs) (by decide)
          · exact ⟨Or.inl (h1.trans hbs.symm), h3⟩
      · have hnk := (hst.2.2.2.2.2.2.2.1 k hka hkb).2.2
        have hpk1 : (g t).pos k 1 = p₀ k 1 := by rw [(hst.2.2.2.2.2.2.2.1 k hka hkb).1]
        cases hph : (g t).ph k with
        | idle => exact Or.inl hpk1
        | moving y => exact Or.inl ⟨by simpa [NoopPh, hph] using hnk, Or.inl hpk1⟩
        | looked Fr τ cf =>
          have hno : (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr cf k)).1 = off ∧
              Fr.toGlobal (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr cf k)).2 = (g t).pos k := by
            simpa [NoopPh, hph, (hst.2.2.2.2.2.2.2.1 k hka hkb).2.1] using hnk
          exact ⟨hno.1, Or.inl ⟨hno.2, Or.inl hpk1⟩⟩
    obtain ⟨t', ht', hl, hn⟩ := symBoth_to_leader form F hF hcard hrun hax hp₀ hab hka hkb hx' hC₀ hpa0_ne hk0 hk_min hC₀_sym hfull_a h23
    exact ⟨t', le_trans ht ht', hl, hn⟩
  by_contra hno
  have hbc : ∀ t, tS1 ≤ t → Sym1Inv (runRule phaseTwoRule form F) p₀ a b x K0 pa0 (g t) → (g t).lt b = candidate := by
    intro t ht hst
    rcases hst.2.2.2.2.2.2.1 with h | ⟨hbs, _⟩
    · exact h
    · exact absurd (hfinish t ht hst hbs) hno
  have hS1 : ∀ m, Sym1Inv (runRule phaseTwoRule form F) p₀ a b x K0 pa0 (g (tS1 + m)) := by
    intro m
    induction m with
    | zero => simpa using hinv
    | succ m ih =>
      rw [show tS1 + (m + 1) = tS1 + m + 1 by omega, hrun.step (tS1 + m)]
      exact step_sym1Inv form F hF hp₀ hab hx' hC₀ hL'_ne hK0 ih (hbc _ (by omega) ih)
        (fr (tS1 + m)) (hax (tS1 + m)) (tr (tS1 + m)) (ev (tS1 + m))
  have hS1' : ∀ t, tS1 ≤ t → Sym1Inv (runRule phaseTwoRule form F) p₀ a b x K0 pa0 (g t) := fun t ht => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht; exact hS1 m
  obtain ⟨lb, cb, hlb_ge, hlb_lt, _, hphb, hevb⟩ := fresh_look_compute hrun b tS1
  have hvb := sym1_view_b form F hF hp₀ hab hx' hC₀ hL'_ne hK0 (hS1' lb hlb_ge) (hbc lb hlb_ge (hS1' lb hlb_ge)) (hax lb b)
  split_ifs at hvb with hlt_d
  · have hdest : (g (cb + 1)).ph b = .moving !₂[2 * K0 - pa0, x] := by
      rw [target_after hrun hphb hevb]; simp only [moveTo, hvb.2]
    obtain ⟨ta, hta, _, _, hpos_ta, hidle_ta⟩ := moving_until_arrive hrun hdest
    obtain ⟨lb2, cb2, hlb2_ge, hlb2_lt, _, hphb2, hevb2⟩ := fresh_look_compute hrun b (ta + 1)
    have hstay_mir : ∀ d, (g (ta + 1 + d)).pos b = !₂[2 * K0 - pa0, x] ∧
        ((g (ta + 1 + d)).ph b = .idle ∨
          ∃ Fr τ cf, (g (ta + 1 + d)).ph b = .looked Fr τ cf ∧
            (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr cf b)).1 = symmetry) := by
      intro d
      induction d with
      | zero => simpa using ⟨hpos_ta, Or.inl hidle_ta⟩
      | succ d ih =>
        obtain ⟨hposd, hphd⟩ := ih
        have hst := hS1' (ta + 1 + d) (by omega)
        have hbc' := hbc (ta + 1 + d) (by omega) hst
        rw [show ta + 1 + (d + 1) = ta + 1 + d + 1 by omega, hrun.step (ta + 1 + d)]
        cases he : ev (ta + 1 + d) with
        | idle => exact ⟨hposd, hphd⟩
        | look i =>
          dsimp [gstep]
          cases hpi : (g (ta + 1 + d)).ph i with
          | looked _ _ _ => exact ⟨hposd, hphd⟩
          | moving _ => exact ⟨hposd, hphd⟩
          | idle =>
            by_cases hib : i = b
            · subst hib
              refine ⟨hposd, Or.inr ⟨fr (ta + 1 + d) i, tr (ta + 1 + d) i, cur (g (ta + 1 + d)),
                by simp [Function.update_self], ?_⟩⟩
              have hv := sym1_view_b form F hF hp₀ hab hx' hC₀ hL'_ne hK0 hst hbc' (hax (ta + 1 + d) i)
              have hnot_lt : ¬ (|(g (ta + 1 + d)).pos i 0 - K0| < |pa0 - K0|) := by
                rw [hposd]; simp only [Matrix.cons_val_zero]
                rw [show 2 * K0 - pa0 - K0 = -(pa0 - K0) by ring, abs_neg]; exact lt_irrefl _
              rw [if_neg hnot_lt] at hv; exact hv.1
            · exact ⟨hposd, by simpa [Function.update_of_ne (Ne.symm hib)] using hphd⟩
        | compute i =>
          dsimp [gstep]
          cases hpi : (g (ta + 1 + d)).ph i with
          | idle => exact ⟨hposd, hphd⟩
          | moving _ => exact ⟨hposd, hphd⟩
          | looked Fr τ cf =>
            by_cases hib : i = b
            · subst hib
              exfalso
              rcases hphd with h | ⟨Fr', τ', cf', h', hsym'⟩
              · rw [h] at hpi; cases hpi
              · rw [hpi] at h'; obtain ⟨rfl, rfl, rfl⟩ := GPh.looked.inj h'
                have hlt1 : (g (ta + 1 + d + 1)).lt i = symmetry := by
                  rw [hrun.step (ta + 1 + d), he]; dsimp [gstep]; rw [hpi]; simp [Function.update_self, hsym']
                exact (by decide : candidate ≠ symmetry) ((hbc (ta + 1 + d + 1) (by omega) (hS1' _ (by omega))).symm.trans hlt1)
            · exact ⟨hposd, by simpa [Function.update_of_ne (Ne.symm hib)] using hphd⟩
        | progress i q =>
          dsimp [gstep]
          cases hpi : (g (ta + 1 + d)).ph i with
          | idle => exact ⟨hposd, hphd⟩
          | looked _ _ _ => exact ⟨hposd, hphd⟩
          | moving y =>
            dsimp only; split_ifs with hq
            · by_cases hib : i = b
              · subst hib; rcases hphd with h | ⟨_, _, _, h, _⟩ <;> rw [h] at hpi <;> cases hpi
              · exact ⟨by simp [Function.update_of_ne (Ne.symm hib), hposd], hphd⟩
            · exact ⟨hposd, hphd⟩
        | arrive i =>
          dsimp [gstep]
          cases hpi : (g (ta + 1 + d)).ph i with
          | idle => exact ⟨hposd, hphd⟩
          | looked _ _ _ => exact ⟨hposd, hphd⟩
          | moving y =>
            by_cases hib : i = b
            · subst hib; rcases hphd with h | ⟨_, _, _, h, _⟩ <;> rw [h] at hpi <;> cases hpi
            · exact ⟨by simp [Function.update_of_ne (Ne.symm hib), hposd],
                by simpa [Function.update_of_ne (Ne.symm hib)] using hphd⟩
    have hvb2 := sym1_view_b form F hF hp₀ hab hx' hC₀ hL'_ne hK0 (hS1' lb2 (by omega)) (hbc lb2 (by omega) (hS1' lb2 (by omega))) (hax lb2 b)
    have hnot_lt : ¬ (|(g lb2).pos b 0 - K0| < |pa0 - K0|) := by
      obtain ⟨dl, hdl⟩ := Nat.exists_eq_add_of_le hlb2_ge
      rw [hdl, (hstay_mir dl).1]; simp only [Matrix.cons_val_zero]
      rw [show 2 * K0 - pa0 - K0 = -(pa0 - K0) by ring, abs_neg]; exact lt_irrefl _
    rw [if_neg hnot_lt] at hvb2
    have hbs2 : (g (cb2 + 1)).lt b = symmetry := by rw [light_after hrun hphb2 hevb2]; exact hvb2.1
    exact (by decide : candidate ≠ symmetry) ((hbc (cb2 + 1) (by omega) (hS1' (cb2 + 1) (by omega))).symm.trans hbs2)
  · have hbs1 : (g (cb + 1)).lt b = symmetry := by rw [light_after hrun hphb hevb]; exact hvb.1
    exact (by decide : candidate ≠ symmetry) ((hbc (cb + 1) (by omega) (hS1' (cb + 1) (by omega))).symm.trans hbs1)


/-! ### 7. Stage C: Candidate Vertical Doubling & Dispatch to Stage A / Stage S -/


open Classical in
theorem PhaseTwo.phaseTwoRule_candidate_cand (F : Multiset P) (v : OView 0) (h : v.ownLight = some candidate)
    (hr' : ∃ q ∈ (show Finset (P × Fin 6) from v.othersLights),
      q.1 ≠ v.own ∧ q.1 1 = v.own 1 ∧ (q.2 = candidate ∨ q.2 = symmetry))
    {q0 : P × Fin 6}
    (huniq : ∀ q ∈ (show Finset (P × Fin 6) from v.othersLights),
      q.1 ≠ v.own → q.1 1 = v.own 1 → (q.2 = candidate ∨ q.2 = symmetry) → q = q0)
    (hq0_cand : q0.2 = candidate)
    (hL' : (nearestRight v).Nonempty) :
    let n := F.card
    let L' := nearestRight v
    let x' := L'.inf' hL' (fun p => p 1)
    let K0 := (∑ p ∈ L', p 0) / (L'.card : ℝ)
    let dr := |v.own 0 - K0|
    let dr' := |q0.1 0 - K0|
    let dir : ℝ := if v.own 0 < q0.1 0 then -1 else 1
    phaseTwoRule F v =
      if 0 ≤ (v.own 0 - K0) * (q0.1 0 - K0) then
        if dr' < dr then
          if strictExtremeView v then (candidate, !₂[v.own 0, (v.own 1 + x') / 2])
          else (candidate, !₂[v.own 0 + dir * dr, v.own 1])
        else (candidate, v.own)
      else
        if dr < dr' then (candidate, v.own)
        else if (show Finset P from v.seen).card = n ∧ strictExtremeView v then
          let C0 := (otherPositions v).erase q0.1
          let Hr := halfNormSet C0 (v.own 1) x' K0 dir
          let Hr' := halfNormSet C0 (v.own 1) x' K0 (-dir)
          if Hr = Hr' then
            if ∃ p ∈ C0, p 0 = K0 then (symmetry, v.own)
            else (candidate, !₂[v.own 0, (v.own 1 + x') / 2])
          else if finsetLexLt Hr Hr' then
            (candidate, !₂[v.own 0, v.own 1 - computeDest2Delta v q0.1 L' hL'])
          else
            (candidate, !₂[v.own 0, (v.own 1 + x') / 2])
        else
          (candidate, !₂[v.own 0 + dir * dr, v.own 1]) := by
  unfold phaseTwoRule stay
  have hc1 : candidate ≠ symmetry := by decide
  have hc2 : candidate ≠ off := by decide
  have hc3 : q0.2 ≠ symmetry := by rw [hq0_cand]; decide
  simp only [h, Option.getD_some, hc1, hc2, ↓reduceIte]
  rw [dif_pos hr', dif_pos hL']
  have hch : Classical.choose hr' = q0 := by
    have hsp := Classical.choose_spec hr'
    exact huniq _ hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2
  rw [hch, if_neg hc3]

open Classical in
/-- Global `computeDest2Delta`: scale-free, flip-invariant version. -/
noncomputable def PhaseTwo.deltaGlob {n : ℕ} (p₀ : Config n) (a b : Fin n) (x x' pr0 pr'0 : ℝ) : ℝ :=
  let L'_g := Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x')
  let H_g := L'_g.filter fun j => (pr0 < pr'0 ∧ pr'0 < p₀ j 0) ∨ (p₀ j 0 < pr'0 ∧ pr'0 < pr0)
  if hH : H_g.Nonempty then
    let ymax := H_g.sup' hH (fun j => |p₀ j 0 - pr'0|)
    (1 / 2 : ℝ) * (x' - x) * |pr'0 - pr0| / ymax
  else x' - x

open Classical in
theorem PhaseTwo.deltaGlob_pos {n : ℕ} (p₀ : Config n) (a b : Fin n) {x x' pr0 pr'0 : ℝ}
    (hx' : x < x') (hne : pr0 ≠ pr'0) : 0 < deltaGlob p₀ a b x x' pr0 pr'0 := by
  unfold deltaGlob; dsimp only
  split_ifs with hH
  · obtain ⟨j₀, hj₀⟩ := hH
    have hj₀' := (Finset.mem_filter.1 hj₀).2
    have hpos_j : 0 < |p₀ j₀ 0 - pr'0| := by
      rcases hj₀' with ⟨_, h⟩ | ⟨h, _⟩
      · exact abs_pos.2 (sub_ne_zero.2 h.ne')
      · exact abs_pos.2 (sub_ne_zero.2 h.ne)
    have hymax := lt_of_lt_of_le hpos_j (Finset.le_sup' (f := fun j => |p₀ j 0 - pr'0|) hj₀)
    have hdiff : 0 < |pr'0 - pr0| := abs_pos.2 (sub_ne_zero.2 hne.symm)
    positivity
  · linarith

open Classical in
theorem PhaseTwo.deltaGlob_leftSafe {n : ℕ} (p₀ : Config n) (w r : Fin n) {x x' pw0 pr0 : ℝ}
    (hx' : x < x') (hne : pw0 ≠ pr0) :
    LeftSafe p₀ w r x x' !₂[pw0, x - deltaGlob p₀ w r x x' pw0 pr0] !₂[pr0, x] := by
  have hdp := deltaGlob_pos p₀ w r hx' hne
  refine ⟨by simp, by simp; linarith, by simp [hne], fun j hjw hjr hj1 hbet => ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hbet ⊢
  set L'_g := Finset.univ.filter (fun j => j ≠ w ∧ j ≠ r ∧ p₀ j 1 = x')
  set H_g := L'_g.filter fun j => (pw0 < pr0 ∧ pr0 < p₀ j 0) ∨ (p₀ j 0 < pr0 ∧ pr0 < pw0)
  have hjH : j ∈ H_g := Finset.mem_filter.2 ⟨by simp [L'_g, hjw, hjr, hj1], hbet⟩
  have hH : H_g.Nonempty := ⟨j, hjH⟩
  have hdg : deltaGlob p₀ w r x x' pw0 pr0 =
      (1 / 2 : ℝ) * (x' - x) * |pr0 - pw0| / H_g.sup' hH (fun j => |p₀ j 0 - pr0|) := by
    unfold deltaGlob; exact dif_pos hH
  rw [show x - (x - deltaGlob p₀ w r x x' pw0 pr0) = deltaGlob p₀ w r x x' pw0 pr0 by ring, hdg]
  have hle : |p₀ j 0 - pr0| ≤ H_g.sup' hH (fun j => |p₀ j 0 - pr0|) :=
    Finset.le_sup' (f := fun j => |p₀ j 0 - pr0|) hjH
  have hpos_j : 0 < |p₀ j 0 - pr0| := by
    rcases hbet with ⟨_, h⟩ | ⟨h, _⟩
    · exact abs_pos.2 (sub_ne_zero.2 h.ne')
    · exact abs_pos.2 (sub_ne_zero.2 h.ne)
  have hymax_pos : 0 < H_g.sup' hH (fun j => |p₀ j 0 - pr0|) := lt_of_lt_of_le hpos_j hle
  have hdiff_pos : 0 < |pr0 - pw0| := abs_pos.2 (sub_ne_zero.2 hne.symm)
  rw [div_mul_eq_mul_div, div_lt_iff₀ hymax_pos]
  have h1 : 0 < (x' - x) * |pr0 - pw0| := mul_pos (sub_pos.2 hx') hdiff_pos
  nlinarith

open Classical in
/-- Helper C3 (Lemma 7 of Bose2021Opaque): there is a uniform bound `M > 0` such that
any candidate on column `x` at distance `> M` from `K0` is strictly extreme in coord 0
and sees every robot in `C₀`. -/
theorem PhaseTwo.exists_fullView_bound {n : ℕ} (p₀ : Config n) (a b : Fin n) (x K0 : ℝ)
    (hxC : ∀ j, j ≠ a → j ≠ b → x < p₀ j 1) :
    ∃ M : ℝ, 0 < M ∧
      (∀ j, j ≠ a → j ≠ b → |p₀ j 0 - K0| < M) ∧
      (∀ pr : P, pr 1 = x → M < |pr 0 - K0| →
        ∀ j, j ≠ a → j ≠ b → ∀ l, l ≠ a → l ≠ b → l ≠ j →
          p₀ l ∉ openSegment ℝ pr (p₀ j)) := by
  have hne_u : (Finset.univ : Finset (Fin n)).Nonempty := ⟨a, Finset.mem_univ a⟩
  set M₀ := (Finset.univ : Finset (Fin n)).sup' hne_u (fun j => |p₀ j 0 - K0|)
  have hne_p : (Finset.univ : Finset (Fin n × Fin n)).Nonempty := ⟨(a, a), Finset.mem_univ _⟩
  set yInt : Fin n × Fin n → ℝ := fun q =>
    if p₀ q.1 1 ≠ p₀ q.2 1 then
      |p₀ q.1 0 + (x - p₀ q.1 1) / (p₀ q.2 1 - p₀ q.1 1) * (p₀ q.2 0 - p₀ q.1 0) - K0|
    else 0
  set M₁ := (Finset.univ : Finset (Fin n × Fin n)).sup' hne_p yInt
  refine ⟨max M₀ M₁ + 1, ?_, ?_, ?_⟩
  · have : 0 ≤ M₀ := le_trans (abs_nonneg _) (Finset.le_sup' (f := fun j => |p₀ j 0 - K0|) (Finset.mem_univ a))
    linarith [le_max_left M₀ M₁]
  · intro j _ _
    have := Finset.le_sup' (f := fun k => |p₀ k 0 - K0|) (Finset.mem_univ j)
    linarith [le_max_left M₀ M₁]
  · intro pr hpr1 hM j hja hjb l _ _ _ hmem
    obtain ⟨β, hβ0, hβ1, hcoord⟩ := openSeg_coord hmem
    have hc0 := hcoord 0
    have hc1 := hcoord 1
    rw [hpr1] at hc1
    have hne1 : p₀ l 1 ≠ p₀ j 1 := by
      intro heq; rw [heq] at hc1
      have : (1 - β) * (p₀ j 1 - x) = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h2
      · linarith
      · linarith [hxC j hja hjb]
    have hpr0_eq : pr 0 = p₀ l 0 + (x - p₀ l 1) / (p₀ j 1 - p₀ l 1) * (p₀ j 0 - p₀ l 0) := by
      have h1 : p₀ j 1 - p₀ l 1 = (1 - β) * (p₀ j 1 - x) := by linarith
      have h2 : x - p₀ l 1 = -β * (p₀ j 1 - x) := by linarith
      have h3 : p₀ j 0 - p₀ l 0 = (1 - β) * (p₀ j 0 - pr 0) := by linarith
      have hne_sub : p₀ j 1 - p₀ l 1 ≠ 0 := sub_ne_zero.2 hne1.symm
      have h4 : pr 0 - p₀ l 0 = -β * (p₀ j 0 - pr 0) := by linarith
      have h5 : (pr 0 - p₀ l 0) * (p₀ j 1 - p₀ l 1) = (x - p₀ l 1) * (p₀ j 0 - p₀ l 0) := by
        rw [h4, h1, h2, h3]; ring
      have h6 : pr 0 - p₀ l 0 = (x - p₀ l 1) / (p₀ j 1 - p₀ l 1) * (p₀ j 0 - p₀ l 0) := by
        rw [div_mul_eq_mul_div, eq_div_iff hne_sub]; exact h5
      linarith
    have hle_M1 : |pr 0 - K0| ≤ M₁ := by
      have h1 : yInt (l, j) ≤ M₁ := Finset.le_sup' (f := yInt) (Finset.mem_univ (l, j))
      have h2 : yInt (l, j) = |pr 0 - K0| := by rw [hpr0_eq]; simp [yInt, hne1]
      linarith
    linarith [le_max_right M₀ M₁]

open Classical in
/-- Helper C4: `halfNormSet` equality implies mirror symmetry of `C₀` across `K0`,
and if `K0` has no robot and `a, b` are equidistant on opposite sides, then `MirrorPaired p₀`. -/
theorem PhaseTwo.halfNormSet_eq_sym {n : ℕ} {p₀ : Config n} {a b : Fin n} {x x' K0 dir : ℝ}
    (hx' : x < x') (hdir : dir = 1 ∨ dir = -1)
    (heq : halfNormSet (((Finset.univ.erase a).erase b).image p₀) x x' K0 dir =
           halfNormSet (((Finset.univ.erase a).erase b).image p₀) x x' K0 (-dir)) :
    ∀ j, j ≠ a → j ≠ b → ∃ j', j' ≠ a ∧ j' ≠ b ∧ p₀ j' 0 = 2 * K0 - p₀ j 0 ∧ p₀ j' 1 = p₀ j 1 := by
  intro j hja hjb
  have hjmem : p₀ j ∈ ((Finset.univ.erase a).erase b).image p₀ :=
    Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hjb, Finset.mem_erase.2 ⟨hja, Finset.mem_univ _⟩⟩)
  have hdx : x' - x ≠ 0 := (sub_pos.2 hx').ne'
  rcases lt_trichotomy ((p₀ j 0 - K0) * dir) 0 with hlt | h0 | hgt
  · have hpos : 0 < (p₀ j 0 - K0) * (-dir) := by linarith
    have hmem : ((p₀ j 1 - x) / (x' - x), (p₀ j 0 - K0) * (-dir) / (x' - x)) ∈
        halfNormSet (((Finset.univ.erase a).erase b).image p₀) x x' K0 (-dir) :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hjmem, hpos⟩)
    rw [← heq] at hmem
    obtain ⟨q, hq, hpair⟩ := Finset.mem_image.1 hmem
    obtain ⟨hqimg, _⟩ := Finset.mem_filter.1 hq
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hqimg
    have hj'b : j' ≠ b := (Finset.mem_erase.1 hj').1
    have hj'a : j' ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hj').2).1
    have hp1 := congrArg Prod.fst hpair
    have hp2 := congrArg Prod.snd hpair
    have h1 : p₀ j' 1 = p₀ j 1 := by
      have := (div_left_inj' hdx).1 hp1; linarith
    have h2 : p₀ j' 0 = 2 * K0 - p₀ j 0 := by
      have := (div_left_inj' hdx).1 hp2
      rcases hdir with rfl | rfl <;> linarith
    exact ⟨j', hj'a, hj'b, h2, h1⟩
  · have hj0 : p₀ j 0 = K0 := by rcases hdir with rfl | rfl <;> linarith
    exact ⟨j, hja, hjb, by linarith, rfl⟩
  · have hmem : ((p₀ j 1 - x) / (x' - x), (p₀ j 0 - K0) * dir / (x' - x)) ∈
        halfNormSet (((Finset.univ.erase a).erase b).image p₀) x x' K0 dir :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hjmem, hgt⟩)
    rw [heq] at hmem
    obtain ⟨q, hq, hpair⟩ := Finset.mem_image.1 hmem
    obtain ⟨hqimg, _⟩ := Finset.mem_filter.1 hq
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hqimg
    have hj'b : j' ≠ b := (Finset.mem_erase.1 hj').1
    have hj'a : j' ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hj').2).1
    have hp1 := congrArg Prod.fst hpair
    have hp2 := congrArg Prod.snd hpair
    have h1 : p₀ j' 1 = p₀ j 1 := by
      have := (div_left_inj' hdx).1 hp1; linarith
    have h2 : p₀ j' 0 = 2 * K0 - p₀ j 0 := by
      have := (div_left_inj' hdx).1 hp2
      rcases hdir with rfl | rfl <;> linarith
    exact ⟨j', hj'a, hj'b, h2, h1⟩

open Classical in
theorem PhaseTwo.mirrorPaired_of_sym_no_K {n : ℕ} {p₀ : Config n} {a b : Fin n} {K0 : ℝ}
    (hp₀ : Function.Injective p₀) (hab : a ≠ b) (h1 : p₀ a 1 = p₀ b 1)
    (hopp : (p₀ a 0 - K0) * (p₀ b 0 - K0) < 0)
    (heq_d : |p₀ a 0 - K0| = |p₀ b 0 - K0|)
    (hC₀_sym : ∀ j, j ≠ a → j ≠ b → ∃ j', j' ≠ a ∧ j' ≠ b ∧ p₀ j' 0 = 2 * K0 - p₀ j 0 ∧ p₀ j' 1 = p₀ j 1)
    (hnoK : ∀ j, j ≠ a → j ≠ b → p₀ j 0 ≠ K0) :
    MirrorPaired p₀ := by
  have hab0 : p₀ b 0 = 2 * K0 - p₀ a 0 := by
    rcases abs_eq_abs.1 heq_d with h | h
    · exfalso; rw [h] at hopp; nlinarith [sq_nonneg (p₀ b 0 - K0)]
    · linarith
  have hneK : ∀ i, p₀ i 0 ≠ K0 := by
    intro i
    by_cases hia : i = a; · subst hia; intro h; rw [h, sub_self, zero_mul] at hopp; exact lt_irrefl _ hopp
    by_cases hib : i = b; · subst hib; intro h; rw [h, sub_self, mul_zero] at hopp; exact lt_irrefl _ hopp
    exact hnoK i hia hib
  have hex : ∀ i, ∃ j, p₀ j = Symmetry.northMirror K0 (p₀ i) := by
    intro i
    by_cases hia : i = a
    · subst hia; refine ⟨b, ?_⟩
      ext m; fin_cases m
      · change p₀ b 0 = 2 * K0 - p₀ i 0; exact hab0
      · change p₀ b 1 = p₀ i 1; exact h1.symm
    · by_cases hib : i = b
      · subst hib; refine ⟨a, ?_⟩
        ext m; fin_cases m
        · change p₀ a 0 = 2 * K0 - p₀ i 0; linarith
        · change p₀ a 1 = p₀ i 1; exact h1
      · obtain ⟨j', _, _, h0, h1'⟩ := hC₀_sym i hia hib
        refine ⟨j', ?_⟩
        ext m; fin_cases m <;> [exact h0; exact h1']
  let f : Fin n → Fin n := fun i => Classical.choose (hex i)
  have hf : ∀ i, p₀ (f i) = Symmetry.northMirror K0 (p₀ i) := fun i => Classical.choose_spec (hex i)
  have hinv : ∀ i, f (f i) = i := fun i => hp₀ (by
    rw [hf (f i), hf i]
    ext m; fin_cases m
    · change 2 * K0 - (2 * K0 - p₀ i 0) = p₀ i 0; ring
    · rfl)
  let σ : Equiv.Perm (Fin n) := ⟨f, f, hinv, hinv⟩
  refine ⟨K0, σ, ?_, hinv, hneK, hf⟩
  intro i hi
  have h0 := congrArg (fun q : P => q 0) (hf i)
  change f i = i at hi
  rw [hi] at h0
  change p₀ i 0 = 2 * K0 - p₀ i 0 at h0
  exact hneK i (by linarith)

open Classical in
/-- Both candidates on column `x` with light `candidate`, all `j ∈ C₀` at `p₀ j` (`≥ x' > x`) with `off`. -/
noncomputable def PhaseTwo.BothCand {n : ℕ} (p₀ : Config n) (a b : Fin n) (x : ℝ) (g : GS n (Fin 6)) : Prop :=
  g.pos a 1 = x ∧ g.pos b 1 = x ∧ g.pos a 0 ≠ g.pos b 0 ∧
  g.lt a = candidate ∧ g.lt b = candidate ∧
  ∀ j, j ≠ a → j ≠ b → g.pos j = p₀ j ∧ g.lt j = off

open Classical in
theorem PhaseTwo.bothCand_inj {n : ℕ} {p₀ : Config n} {a b : Fin n} {x x' : ℝ} {g : GS n (Fin 6)}
    (hp₀ : Function.Injective p₀) (hx' : x < x') (hC₀ : ∀ j, j ≠ a → j ≠ b → x' ≤ p₀ j 1)
    (hbc : BothCand p₀ a b x g) : Function.Injective g.pos := by
  obtain ⟨ha1, hb1, hne0, _, _, hC⟩ := hbc
  intro i j hij
  have h0 := congrArg (fun q : P => q 0) hij
  have h1 := congrArg (fun q : P => q 1) hij
  by_cases hia : i = a
  · subst hia
    by_cases hja : j = i; · exact hja.symm
    by_cases hjb : j = b; · subst hjb; exact absurd h0 hne0
    rw [ha1, (hC j hja hjb).1] at h1; linarith [hC₀ j hja hjb]
  · by_cases hib : i = b
    · subst hib
      by_cases hja : j = a; · subst hja; exact absurd h0.symm hne0
      by_cases hjb : j = i; · exact hjb.symm
      rw [hb1, (hC j hja hjb).1] at h1; linarith [hC₀ j hja hjb]
    · by_cases hja : j = a; · subst hja; rw [ha1, (hC i hia hib).1] at h1; linarith [hC₀ i hia hib]
      by_cases hjb : j = b; · subst hjb; rw [hb1, (hC i hia hib).1] at h1; linarith [hC₀ i hia hib]
      rw [(hC i hia hib).1, (hC j hja hjb).1] at hij; exact hp₀ hij

open Classical in
theorem PhaseTwo.cand_view_C0 {n : ℕ} (form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    {p₀ : Config n} {a b : Fin n} {x x' : ℝ} {g : GS n (Fin 6)}
    (hp₀ : Function.Injective p₀) (hx' : x < x') (hC₀ : ∀ j, j ≠ a → j ≠ b → x' ≤ p₀ j 1)
    (hbc : BothCand p₀ a b x g) {Fr : Frame} (hFr : AxF Fr)
    {j : Fin n} (hja : j ≠ a) (hjb : j ≠ b) :
    runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr (cur g) j) =
      (off, Fr.toLocal (p₀ j)) := by
  obtain ⟨ha1, hb1, hne0, hla, hlb, hC⟩ := hbc
  have hposj : g.pos j = p₀ j := (hC j hja hjb).1
  have hltj : g.lt j = off := (hC j hja hjb).2
  set v := oview .unlimited (opaqueSight n) Fr (cur g) j
  have hown : v.own = Fr.toLocal (p₀ j) := by simp [v, oview, cur, hposj]
  have hlt : v.ownLight = some off := by simp [v, oview, cur, hltj]
  have hnd : v.ownLight ≠ some done := by rw [hlt]; decide
  have hnl : ¬ hasColour v leader := by
    rintro ⟨q, hq, hql⟩; rw [mem_othersLights] at hq
    rcases hq with rfl | ⟨m, _, rfl⟩
    · exact absurd (hltj.symm.trans hql) (by decide)
    · by_cases hma : m = a; · subst hma; exact absurd (hla.symm.trans hql) (by decide)
      by_cases hmb : m = b; · subst hmb; exact absurd (hlb.symm.trans hql) (by decide)
      exact absurd ((hC m hma hmb).2.symm.trans hql) (by decide)
  by_cases hp2 : usePhaseTwo v
  · rw [runRule_r0, dispatch_phaseTwo phaseTwoRule form F hF v hnd hnl hp2]
    have hnsym : ¬ ∃ p ∈ (show Finset (P × Fin 6) from (r0 v).othersLights),
        ∃ q ∈ (show Finset (P × Fin 6) from (r0 v).othersLights),
          p.2 = symmetry ∧ q.2 = symmetry ∧ p.1 ≠ q.1 ∧ p.1 1 = q.1 1 ∧ p.1 1 < (r0 v).own 1 := by
      rintro ⟨p, hp, _, _, hps, _, _, _, _⟩
      change p ∈ (show Finset (P × Fin 6) from v.othersLights) at hp
      rw [mem_othersLights] at hp
      rcases hp with rfl | ⟨m, _, rfl⟩
      · exact absurd (hltj.symm.trans hps) (by decide)
      · by_cases hma : m = a; · subst hma; exact absurd (hla.symm.trans hps) (by decide)
        by_cases hmb : m = b; · subst hmb; exact absurd (hlb.symm.trans hps) (by decide)
        exact absurd ((hC m hma hmb).2.symm.trans hps) (by decide)
    rw [phaseTwoRule_off_no_two F (r0 v) hlt hnsym]
    exact Prod.ext rfl hown
  · rw [runRule_r0, dispatch_phaseOne phaseTwoRule form F hF v hnd hnl hp2]
    have hinj := bothCand_inj hp₀ hx' hC₀ ⟨ha1, hb1, hne0, hla, hlb, hC⟩
    have hnot_both : ¬ (SeesOpaque g.pos j a ∧ SeesOpaque g.pos j b) := by
      rintro ⟨hsa, hsb⟩; apply hp2; right
      refine ⟨(Fr.toLocal (g.pos a), candidate), ?_, (Fr.toLocal (g.pos b), candidate), ?_,
        rfl, rfl, fun h => hne0 (congrArg (fun u : P => u 0) (toLocal_inj Fr h)),
        by rw [loc1 hFr, loc1 hFr, ha1, hb1]⟩
      · rw [mem_othersLights]; exact Or.inr ⟨a, (mem_inSight_unlimited _ j a).2 ⟨Ne.symm hja, hsa⟩, by simp [cur, hla]⟩
      · rw [mem_othersLights]; exact Or.inr ⟨b, (mem_inSight_unlimited _ j b).2 ⟨Ne.symm hjb, hsb⟩, by simp [cur, hlb]⟩
    -- At least one of a, b is NOT seen by j, so the nearest visible robot on the segment to it is in C₀ (off, < j.1)!
    have hex_off : ∃ l, l ≠ j ∧ SeesOpaque g.pos j l ∧ g.pos l 1 < p₀ j 1 ∧ g.lt l = off := by
      have hpick : ∀ c : Fin n, c ≠ j → g.pos c 1 = x → ¬ SeesOpaque g.pos j c →
          ∃ l, l ≠ j ∧ SeesOpaque g.pos j l ∧ g.pos l 1 < p₀ j 1 ∧ g.lt l = off := by
        intro c hcj hc1 hnsee
        obtain ⟨l, hlj, hsee, hseg⟩ := near_visible g.pos hinj j c hcj
        have hlne : g.pos l ≠ g.pos j := fun h => hlj (hinj h)
        obtain ⟨β, hβ0, hβ1, hcoord⟩ := seg_coord hseg hlne
        have hlc : l ≠ c := fun h => hnsee (h ▸ hsee)
        have hβlt : β < 1 := lt_of_le_of_ne hβ1 fun h1 => by
          apply hlc; apply hinj; ext m; have := hcoord m; rw [h1] at this; linarith
        have hl1_lt : g.pos l 1 < p₀ j 1 := by
          have := hcoord 1; rw [hposj, hc1] at this; nlinarith [hC₀ j hja hjb]
        have hl1_gt : x < g.pos l 1 := by
          have := hcoord 1; rw [hposj, hc1] at this; nlinarith [hC₀ j hja hjb]
        have hla' : l ≠ a := fun h => by subst h; linarith
        have hlb' : l ≠ b := fun h => by subst h; linarith
        exact ⟨l, hlj, hsee, hl1_lt, (hC l hla' hlb').2⟩
      by_cases hsa : SeesOpaque g.pos j a
      · exact hpick b (Ne.symm hjb) hb1 (fun hsb => hnot_both ⟨hsa, hsb⟩)
      · exact hpick a (Ne.symm hja) ha1 hsa
    obtain ⟨l, hlj, hsee, hl1, hlo⟩ := hex_off
    have hmem_l : (Fr.toLocal (g.pos l), off) ∈ (show Finset (P × Fin 6) from v.othersLights) := by
      rw [mem_othersLights]; exact Or.inr ⟨l, (mem_inSight_unlimited _ j l).2 ⟨hlj, hsee⟩, by simp [cur, hlo]⟩
    have hseen_l : Fr.toLocal (g.pos l) ∈ otherPositions v := by
      refine Finset.mem_erase.2 ⟨?_, ?_⟩
      · rw [hown]; intro heq; exact hlj (hinj (by rw [hposj]; exact toLocal_inj Fr heq))
      · rw [mem_seen]; exact Or.inr ⟨l, (mem_inSight_unlimited _ j l).2 ⟨hlj, hsee⟩, rfl⟩
    have hlt_l : (Fr.toLocal (g.pos l)) 1 < v.own 1 := by rw [hown, loc1_lt_iff hFr]; exact hl1
    have := phaseOne_stay_of_left_off (r0 v) hlt _ hmem_l hseen_l hlt_l rfl
    simpa [r0, hown] using this

open Classical in
theorem PhaseTwo.computeDest2Delta_scale {n : ℕ} {p₀ : Config n} {r r' : Fin n} {x x' : ℝ}
    {Fr : Frame} (hFr : AxF Fr) {v : OView 0} {pr pr' : P}
    (hown : v.own = Fr.toLocal pr) (hr1 : pr 1 = x)
    (hL'_ne : ∃ u, u ≠ r ∧ u ≠ r' ∧ p₀ u 1 = x')
    (hL' : (nearestRight v).Nonempty)
    (hnr : nearestRight v =
      (Finset.univ.filter (fun j => j ≠ r ∧ j ≠ r' ∧ p₀ j 1 = x')).image (fun j => Fr.toLocal (p₀ j)))
    (hx'_loc : (nearestRight v).inf' hL' (fun p => p 1) = Fr.scale * (x' - Fr.origin 1)) :
    computeDest2Delta v (Fr.toLocal pr') (nearestRight v) hL' =
      Fr.scale * deltaGlob p₀ r r' x x' (pr 0) (pr' 0) := by
  unfold computeDest2Delta deltaGlob
  dsimp only; rw [hx'_loc]
  have hdLL : Fr.scale * (x' - Fr.origin 1) - v.own 1 = Fr.scale * (x' - x) := by
    rw [hown, loc1 hFr, hr1]; ring
  rw [hdLL]
  set L'_g := Finset.univ.filter (fun j => j ≠ r ∧ j ≠ r' ∧ p₀ j 1 = x')
  set H_g := L'_g.filter fun j => (pr 0 < pr' 0 ∧ pr' 0 < p₀ j 0) ∨ (p₀ j 0 < pr' 0 ∧ pr' 0 < pr 0)
  have hH_eq : (nearestRight v).filter (fun p =>
      (v.own 0 < (Fr.toLocal pr') 0 ∧ (Fr.toLocal pr') 0 < p 0) ∨
      (p 0 < (Fr.toLocal pr') 0 ∧ (Fr.toLocal pr') 0 < v.own 0)) =
      H_g.image (fun j => Fr.toLocal (p₀ j)) := by
    ext q; rw [hnr]; simp only [H_g, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hbet⟩
      refine ⟨j, ⟨hj, ?_⟩, rfl⟩
      rw [hown, loc0 hFr, loc0 hFr, loc0 hFr] at hbet
      rcases axF_sign hFr with hs | hs <;> rw [hs] at hbet
      · rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by nlinarith [Fr.scale_pos], by nlinarith [Fr.scale_pos]⟩
        · exact Or.inr ⟨by nlinarith [Fr.scale_pos], by nlinarith [Fr.scale_pos]⟩
      · rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨by nlinarith [Fr.scale_pos], by nlinarith [Fr.scale_pos]⟩
        · exact Or.inl ⟨by nlinarith [Fr.scale_pos], by nlinarith [Fr.scale_pos]⟩
    · rintro ⟨j, ⟨hj, hbet⟩, rfl⟩
      refine ⟨⟨j, hj, rfl⟩, ?_⟩
      rw [hown, loc0 hFr, loc0 hFr, loc0 hFr]
      rcases axF_sign hFr with hs | hs <;> rw [hs]
      · rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by nlinarith [Fr.scale_pos], by nlinarith [Fr.scale_pos]⟩
        · exact Or.inr ⟨by nlinarith [Fr.scale_pos], by nlinarith [Fr.scale_pos]⟩
      · rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨by nlinarith [Fr.scale_pos], by nlinarith [Fr.scale_pos]⟩
        · exact Or.inl ⟨by nlinarith [Fr.scale_pos], by nlinarith [Fr.scale_pos]⟩
  rw [hH_eq]
  by_cases hHne : H_g.Nonempty
  · rw [dif_pos (hHne.image _), dif_pos hHne]
    have hsup : (H_g.image (fun j => Fr.toLocal (p₀ j))).sup' (hHne.image _)
        (fun p => |p 0 - (Fr.toLocal pr') 0|) =
        Fr.scale * H_g.sup' hHne (fun j => |p₀ j 0 - pr' 0|) := by
      apply le_antisymm
      · rw [Finset.sup'_le_iff]; intro q hq
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hq
        have hdist : |(Fr.toLocal (p₀ j)) 0 - (Fr.toLocal pr') 0| = Fr.scale * |p₀ j 0 - pr' 0| := by
          rw [loc0_sub hFr, abs_mul, abs_mul, abs_of_pos Fr.scale_pos]
          rcases axF_sign hFr with hs | hs <;> simp [hs]
        rw [hdist]
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun j => |p₀ j 0 - pr' 0|) hj) Fr.scale_pos.le
      · rw [mul_comm Fr.scale, ← le_div_iff₀ Fr.scale_pos, Finset.sup'_le_iff]; intro j hj
        rw [le_div_iff₀ Fr.scale_pos, mul_comm]
        have hdist : |(Fr.toLocal (p₀ j)) 0 - (Fr.toLocal pr') 0| = Fr.scale * |p₀ j 0 - pr' 0| := by
          rw [loc0_sub hFr, abs_mul, abs_mul, abs_of_pos Fr.scale_pos]
          rcases axF_sign hFr with hs | hs <;> simp [hs]
        rw [← hdist]
        exact Finset.le_sup' (f := fun p : P => |p 0 - (Fr.toLocal pr') 0|)
          (Finset.mem_image_of_mem (fun j => Fr.toLocal (p₀ j)) hj)
    have hdiff : |(Fr.toLocal pr') 0 - v.own 0| = Fr.scale * |pr' 0 - pr 0| := by
      rw [hown, loc0_sub hFr, abs_mul, abs_mul, abs_of_pos Fr.scale_pos]
      rcases axF_sign hFr with hs | hs <;> simp [hs]
    rw [hsup, hdiff]; field_simp [Fr.scale_pos.ne']
  · rw [dif_neg (fun h => hHne (Finset.image_nonempty.1 h)), dif_neg hHne]

open Classical in
/-- Frame-invariant evaluation of `runRule phaseTwoRule form F` for candidate `r`
when `r` and `r'` are both on column `x` with light `candidate`. -/
theorem PhaseTwo.cand_view_r {n : ℕ} (form : PatternRule) (F : Multiset P) (hF : 2 < F.card) (hcard : F.card = n)
    {p₀ : Config n} {r r' : Fin n} {x x' K0 : ℝ} {g : GS n (Fin 6)}
    (hp₀ : Function.Injective p₀) (hrr' : r ≠ r') (hx' : x < x')
    (hC₀ : ∀ j, j ≠ r → j ≠ r' → x' ≤ p₀ j 1)
    (hL'_ne : ∃ u, u ≠ r ∧ u ≠ r' ∧ p₀ u 1 = x')
    (hK0 : K0 = (∑ j ∈ Finset.univ.filter (fun j => j ≠ r ∧ j ≠ r' ∧ p₀ j 1 = x'), p₀ j 0) /
      ((Finset.univ.filter (fun j => j ≠ r ∧ j ≠ r' ∧ p₀ j 1 = x')).card : ℝ))
    (hbc : BothCand p₀ r r' x g) {Fr : Frame} (hFr : AxF Fr) :
    let dr := |g.pos r 0 - K0|
    let dr' := |g.pos r' 0 - K0|
    let dir : ℝ := if g.pos r 0 < g.pos r' 0 then -1 else 1
    let Ext := (∀ j, j ≠ r → g.pos r 0 < g.pos j 0) ∨ (∀ j, j ≠ r → g.pos j 0 < g.pos r 0)
    let Full := ∀ j, j ≠ r → SeesOpaque g.pos r j
    let C0_g := ((Finset.univ.erase r).erase r').image p₀
    let Hr := halfNormSet C0_g x x' K0 dir
    let Hr' := halfNormSet C0_g x x' K0 (-dir)
    let out := runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr (cur g) r)
    if 0 ≤ (g.pos r 0 - K0) * (g.pos r' 0 - K0) then
      if dr' < dr then
        if Ext then out.1 = candidate ∧ Fr.toGlobal out.2 = !₂[g.pos r 0, (x + x') / 2]
        else out.1 = candidate ∧ Fr.toGlobal out.2 = !₂[g.pos r 0 + dir * dr, x]
      else out.1 = candidate ∧ Fr.toGlobal out.2 = g.pos r
    else
      if dr < dr' then out.1 = candidate ∧ Fr.toGlobal out.2 = g.pos r
      else if Full ∧ Ext then
        if Hr = Hr' then
          if ∃ j, j ≠ r ∧ j ≠ r' ∧ p₀ j 0 = K0 then out.1 = symmetry ∧ Fr.toGlobal out.2 = g.pos r
          else out.1 = candidate ∧ Fr.toGlobal out.2 = !₂[g.pos r 0, (x + x') / 2]
        else if finsetLexLt Hr Hr' then
          out.1 = candidate ∧ Fr.toGlobal out.2 = !₂[g.pos r 0, x - deltaGlob p₀ r r' x x' (g.pos r 0) (g.pos r' 0)]
        else
          out.1 = candidate ∧ Fr.toGlobal out.2 = !₂[g.pos r 0, (x + x') / 2]
      else
        out.1 = candidate ∧ Fr.toGlobal out.2 = !₂[g.pos r 0 + dir * dr, x] := by
  obtain ⟨hr1, hr'1, hne0, hlr, hlr', hC⟩ := hbc
  have hinj := bothCand_inj hp₀ hx' hC₀ ⟨hr1, hr'1, hne0, hlr, hlr', hC⟩
  set v := oview .unlimited (opaqueSight n) Fr (cur g) r
  have hown : v.own = Fr.toLocal (g.pos r) := rfl
  have hlt : v.ownLight = some candidate := by simp [v, oview, cur, hlr]
  have hnd : v.ownLight ≠ some done := by rw [hlt]; decide
  have hnl : ¬ hasColour v leader := by
    rintro ⟨q, hq, hql⟩; rw [mem_othersLights] at hq
    rcases hq with rfl | ⟨m, _, rfl⟩
    · exact absurd (hlr.symm.trans hql) (by decide)
    · by_cases hmr : m = r; · subst hmr; exact absurd (hlr.symm.trans hql) (by decide)
      by_cases hmr' : m = r'; · subst hmr'; exact absurd (hlr'.symm.trans hql) (by decide)
      exact absurd ((hC m hmr hmr').2.symm.trans hql) (by decide)
  have hsee_r' : SeesOpaque g.pos r r' := by
    intro l hl1 hl2 hmem
    obtain ⟨β, hβ0, hβ1, hcoord⟩ := openSeg_coord hmem
    have hc1 := hcoord 1; rw [hr1, hr'1, (hC l hl1 hl2).1] at hc1
    linarith [hC₀ l hl1 hl2]
  have hmem_r' : (Fr.toLocal (g.pos r'), candidate) ∈ (show Finset (P × Fin 6) from v.othersLights) := by
    rw [mem_othersLights]
    exact Or.inr ⟨r', (mem_inSight_unlimited _ r r').2 ⟨Ne.symm hrr', hsee_r'⟩, by simp [cur, hlr']⟩
  have hmem_self : (Fr.toLocal (g.pos r), candidate) ∈ (show Finset (P × Fin 6) from v.othersLights) := by
    rw [mem_othersLights]; exact Or.inl (by simp [cur, hlr])
  have hp2 : usePhaseTwo v := Or.inr ⟨_, hmem_self, _, hmem_r', rfl, rfl,
    fun h => hne0 (congrArg (fun u : P => u 0) (toLocal_inj Fr h)),
    by rw [loc1 hFr, loc1 hFr, hr1, hr'1]⟩
  rw [runRule_r0, dispatch_phaseTwo phaseTwoRule form F hF v hnd hnl hp2]
  have hnr : nearestRight (r0 v) =
      (Finset.univ.filter (fun j => j ≠ r ∧ j ≠ r' ∧ p₀ j 1 = x')).image (fun j => Fr.toLocal (p₀ j)) :=
    col_L'_eq hp₀ hx' hC₀ (by simp [cur, hr1]) (by simp [cur, hr'1]) (fun j h1 h2 => by simp [cur, (hC j h1 h2).1]) hL'_ne hFr (Or.inl rfl)
  have hL'_nonempty : (nearestRight (r0 v)).Nonempty := by
    rw [hnr]; obtain ⟨u, hu1, hu2, hu3⟩ := hL'_ne
    exact ⟨Fr.toLocal (p₀ u), Finset.mem_image_of_mem _ (by simp [hu1, hu2, hu3])⟩
  have hr'_ex : ∃ q ∈ (show Finset (P × Fin 6) from (r0 v).othersLights),
      q.1 ≠ (r0 v).own ∧ q.1 1 = (r0 v).own 1 ∧ (q.2 = candidate ∨ q.2 = symmetry) := by
    refine ⟨(Fr.toLocal (g.pos r'), candidate), hmem_r', ?_, ?_, Or.inl rfl⟩
    · intro h; exact hne0 (congrArg (fun u : P => u 0) (toLocal_inj Fr h)).symm
    · rw [show (r0 v).own = Fr.toLocal (g.pos r) from hown, loc1 hFr, loc1 hFr, hr1, hr'1]
  have huniq : ∀ q ∈ (show Finset (P × Fin 6) from (r0 v).othersLights),
      q.1 ≠ (r0 v).own → q.1 1 = (r0 v).own 1 → (q.2 = candidate ∨ q.2 = symmetry) →
      q = (Fr.toLocal (g.pos r'), candidate) := by
    intro q hq hne _ hcs
    change q ∈ (show Finset (P × Fin 6) from v.othersLights) at hq
    rw [mem_othersLights] at hq
    rcases hq with rfl | ⟨m, _, rfl⟩
    · exact absurd rfl hne
    · by_cases hmr : m = r; · subst hmr; exact absurd rfl hne
      by_cases hmr' : m = r'; · subst hmr'; simp [cur, hlr']
      exfalso; rcases hcs with hc | hs
      · exact absurd ((hC m hmr hmr').2.symm.trans hc) (by decide)
      · exact absurd ((hC m hmr hmr').2.symm.trans hs) (by decide)
  rw [phaseTwoRule_candidate_cand F (r0 v) hlt hr'_ex huniq rfl hL'_nonempty]
  -- Local coordinates of x', K0, dr, dr', dir:
  have hx'_loc : (nearestRight (r0 v)).inf' hL'_nonempty (fun p => p 1) = Fr.scale * (x' - Fr.origin 1) := by
    apply le_antisymm
    · obtain ⟨u, hu1, hu2, hu3⟩ := hL'_ne
      have hmem : Fr.toLocal (p₀ u) ∈ nearestRight (r0 v) := by
        rw [hnr]; exact Finset.mem_image_of_mem _ (by simp [hu1, hu2, hu3])
      have := Finset.inf'_le (fun p : P => p 1) hmem
      rwa [loc1 hFr, hu3] at this
    · rw [Finset.le_inf'_iff]; intro q hq
      rw [hnr, Finset.mem_image] at hq
      obtain ⟨j, hj, rfl⟩ := hq
      rw [loc1 hFr, (Finset.mem_filter.1 hj).2.2.2]
  have hK0_loc : (∑ p ∈ nearestRight (r0 v), p 0) / ((nearestRight (r0 v)).card : ℝ) =
      Fr.scale * (Fr.R 0 0 * (K0 - Fr.origin 0)) := by
    rw [hnr]; exact col_K0_loc hp₀ hL'_ne hK0 hFr
  have hsub_r : (r0 v).own 0 - Fr.scale * (Fr.R 0 0 * (K0 - Fr.origin 0)) =
      Fr.scale * (Fr.R 0 0 * (g.pos r 0 - K0)) := by
    rw [show (r0 v).own = Fr.toLocal (g.pos r) from hown, loc0 hFr]; ring
  have hsub_r' : (Fr.toLocal (g.pos r')) 0 - Fr.scale * (Fr.R 0 0 * (K0 - Fr.origin 0)) =
      Fr.scale * (Fr.R 0 0 * (g.pos r' 0 - K0)) := by
    rw [loc0 hFr]; ring
  have hdr_loc : |(r0 v).own 0 - Fr.scale * (Fr.R 0 0 * (K0 - Fr.origin 0))| = Fr.scale * |g.pos r 0 - K0| := by
    rw [hsub_r, abs_mul, abs_mul, abs_of_pos Fr.scale_pos]
    rcases axF_sign hFr with hs | hs <;> simp [hs]
  have hdr'_loc : |(Fr.toLocal (g.pos r')) 0 - Fr.scale * (Fr.R 0 0 * (K0 - Fr.origin 0))| = Fr.scale * |g.pos r' 0 - K0| := by
    rw [hsub_r', abs_mul, abs_mul, abs_of_pos Fr.scale_pos]
    rcases axF_sign hFr with hs | hs <;> simp [hs]
  have hdir_loc : (if (r0 v).own 0 < (Fr.toLocal (g.pos r')) 0 then (-1 : ℝ) else 1) =
      Fr.R 0 0 * (if g.pos r 0 < g.pos r' 0 then (-1 : ℝ) else 1) := by
    rw [show (r0 v).own = Fr.toLocal (g.pos r) from hown, loc0 hFr, loc0 hFr]
    rcases axF_sign hFr with hs | hs
    · rw [hs]; simp only [one_mul]
      by_cases hlt' : g.pos r 0 < g.pos r' 0
      · rw [if_pos hlt', if_pos (by nlinarith [Fr.scale_pos])]
      · rw [if_neg hlt', if_neg (by nlinarith [Fr.scale_pos])]
    · rw [hs]
      by_cases hlt' : g.pos r 0 < g.pos r' 0
      · rw [if_pos hlt', if_neg (by nlinarith [Fr.scale_pos])]; ring
      · have hgt : g.pos r' 0 < g.pos r 0 := lt_of_le_of_ne (le_of_not_gt hlt') hne0.symm
        rw [if_neg hlt', if_pos (by nlinarith [Fr.scale_pos])]; ring
  have hprod_iff : (0 ≤ ((r0 v).own 0 - Fr.scale * (Fr.R 0 0 * (K0 - Fr.origin 0))) *
      ((Fr.toLocal (g.pos r')) 0 - Fr.scale * (Fr.R 0 0 * (K0 - Fr.origin 0)))) ↔
      0 ≤ (g.pos r 0 - K0) * (g.pos r' 0 - K0) := by
    rw [hsub_r, hsub_r']
    have hsq : Fr.R 0 0 * Fr.R 0 0 = 1 := by rcases axF_sign hFr with hs | hs <;> rw [hs] <;> norm_num
    have e : Fr.scale * (Fr.R 0 0 * (g.pos r 0 - K0)) * (Fr.scale * (Fr.R 0 0 * (g.pos r' 0 - K0))) =
        (Fr.scale * Fr.scale) * ((g.pos r 0 - K0) * (g.pos r' 0 - K0)) := by
      calc _ = (Fr.scale * Fr.scale) * (Fr.R 0 0 * Fr.R 0 0) * ((g.pos r 0 - K0) * (g.pos r' 0 - K0)) := by ring
        _ = _ := by rw [hsq]; ring
    rw [e]
    exact mul_nonneg_iff_of_pos_left (mul_pos Fr.scale_pos Fr.scale_pos)
  have hext_iff : strictExtremeView (r0 v) ↔
      ((∀ j, j ≠ r → g.pos r 0 < g.pos j 0) ∨ (∀ j, j ≠ r → g.pos j 0 < g.pos r 0)) := by
    constructor
    · intro h; exact extreme_of_view_extreme g.pos hinj r Fr hFr g.lt h
    · intro h
      have hmem : ∀ q ∈ otherPositions v, ∃ m, m ≠ r ∧ q = Fr.toLocal (g.pos m) := by
        intro q hq
        have hqs := (Finset.mem_erase.1 hq).2
        have hqn := (Finset.mem_erase.1 hq).1
        rw [mem_seen] at hqs
        rcases hqs with rfl | ⟨m, hmin, rfl⟩
        · exact absurd rfl hqn
        · exact ⟨m, ((mem_inSight_unlimited _ r m).1 hmin).1, rfl⟩
      rcases axF_sign hFr with hs | hs
      · rcases h with h1 | h2
        · left; intro q hq; obtain ⟨m, hmr, rfl⟩ := hmem q hq
          rw [show (r0 v).own = Fr.toLocal (g.pos r) from hown, loc0 hFr, loc0 hFr, hs]
          nlinarith [Fr.scale_pos, h1 m hmr]
        · right; intro q hq; obtain ⟨m, hmr, rfl⟩ := hmem q hq
          rw [show (r0 v).own = Fr.toLocal (g.pos r) from hown, loc0 hFr, loc0 hFr, hs]
          nlinarith [Fr.scale_pos, h2 m hmr]
      · rcases h with h1 | h2
        · right; intro q hq; obtain ⟨m, hmr, rfl⟩ := hmem q hq
          rw [show (r0 v).own = Fr.toLocal (g.pos r) from hown, loc0 hFr, loc0 hFr, hs]
          nlinarith [Fr.scale_pos, h1 m hmr]
        · left; intro q hq; obtain ⟨m, hmr, rfl⟩ := hmem q hq
          rw [show (r0 v).own = Fr.toLocal (g.pos r) from hown, loc0 hFr, loc0 hFr, hs]
          nlinarith [Fr.scale_pos, h2 m hmr]
  have hfull_iff : (show Finset P from (r0 v).seen).card = F.card ↔ ∀ j, j ≠ r → SeesOpaque g.pos r j := by
    have hsub : (show Finset P from v.seen) ⊆ Finset.univ.image (fun j => Fr.toLocal (g.pos j)) := by
      intro q hq; rw [mem_seen] at hq
      rcases hq with rfl | ⟨m, _, rfl⟩
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ m)
    have hcard_all : (Finset.univ.image (fun j => Fr.toLocal (g.pos j))).card = n := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => hinj (toLocal_inj Fr h)), Finset.card_univ, Fintype.card_fin]
    rw [show (show Finset P from (r0 v).seen) = (show Finset P from v.seen) from rfl, hcard]
    constructor
    · intro hcard_eq j hjr
      have heq_set : (show Finset P from v.seen) = Finset.univ.image (fun k => Fr.toLocal (g.pos k)) :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hjmem : Fr.toLocal (g.pos j) ∈ (show Finset P from v.seen) := by
        rw [heq_set]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      rw [mem_seen] at hjmem
      rcases hjmem with h | ⟨m, hmin, hm⟩
      · exact absurd (hinj (toLocal_inj Fr h)) hjr
      · have heqm : m = j := hinj (toLocal_inj Fr hm).symm
        subst heqm; exact ((mem_inSight_unlimited _ r m).1 hmin).2
    · intro hall
      have heq_set : (show Finset P from v.seen) = Finset.univ.image (fun k => Fr.toLocal (g.pos k)) := by
        apply Finset.Subset.antisymm hsub
        intro q hq; obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hq
        rw [mem_seen]
        by_cases hmr : m = r
        · subst hmr; exact Or.inl rfl
        · exact Or.inr ⟨m, (mem_inSight_unlimited _ r m).2 ⟨hmr, hall m hmr⟩, rfl⟩
      rw [heq_set, hcard_all]
  have hglob_right : Fr.toGlobal !₂[(r0 v).own 0, ((r0 v).own 1 + Fr.scale * (x' - Fr.origin 1)) / 2] =
      !₂[g.pos r 0, (x + x') / 2] := by
    ext m; fin_cases m
    · change (Fr.toGlobal _).ofLp 0 = g.pos r 0
      rw [glob0 hFr]; simp only [Matrix.cons_val_zero]
      rw [show (r0 v).own = Fr.toLocal (g.pos r) from hown, loc0 hFr]
      rcases axF_sign hFr with hs | hs <;> rw [hs] <;> field_simp [Fr.scale_pos.ne'] <;> ring
    · change (Fr.toGlobal _).ofLp 1 = (x + x') / 2
      rw [glob1 hFr]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show (r0 v).own = Fr.toLocal (g.pos r) from hown, loc1 hFr, hr1]
      field_simp [Fr.scale_pos.ne']; ring
  have hglob_vert : Fr.toGlobal !₂[(r0 v).own 0 +
      (Fr.R 0 0 * (if g.pos r 0 < g.pos r' 0 then (-1 : ℝ) else 1)) * (Fr.scale * |g.pos r 0 - K0|), (r0 v).own 1] =
      !₂[g.pos r 0 + (if g.pos r 0 < g.pos r' 0 then (-1 : ℝ) else 1) * |g.pos r 0 - K0|, x] := by
    set d := if g.pos r 0 < g.pos r' 0 then (-1 : ℝ) else 1
    ext m; fin_cases m
    · change (Fr.toGlobal _).ofLp 0 = g.pos r 0 + d * |g.pos r 0 - K0|
      rw [glob0 hFr]; simp only [Matrix.cons_val_zero]
      rw [show (r0 v).own = Fr.toLocal (g.pos r) from hown, loc0 hFr]
      have hs' := Fr.scale_pos.ne'
      rcases axF_sign hFr with hs | hs
      · rw [hs]; field_simp [hs']; ring
      · rw [hs]; field_simp [hs']; ring
    · change (Fr.toGlobal _).ofLp 1 = x
      rw [glob1 hFr]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show (r0 v).own = Fr.toLocal (g.pos r) from hown, loc1 hFr, hr1]
      field_simp [Fr.scale_pos.ne']; ring
  dsimp only
  rw [hx'_loc, hK0_loc, hdr_loc, hdr'_loc, hdir_loc]
  by_cases hsame : 0 ≤ (g.pos r 0 - K0) * (g.pos r' 0 - K0)
  · rw [if_pos hsame, if_pos (hprod_iff.2 hsame)]
    by_cases hfar : |g.pos r' 0 - K0| < |g.pos r 0 - K0|
    · have hfar' : Fr.scale * |g.pos r' 0 - K0| < Fr.scale * |g.pos r 0 - K0| :=
        mul_lt_mul_of_pos_left hfar Fr.scale_pos
      rw [if_pos hfar, if_pos hfar']
      by_cases hext : (∀ j, j ≠ r → g.pos r 0 < g.pos j 0) ∨ (∀ j, j ≠ r → g.pos j 0 < g.pos r 0)
      · rw [if_pos hext, if_pos (hext_iff.2 hext)]; exact ⟨rfl, hglob_right⟩
      · rw [if_neg hext, if_neg (fun h => hext (hext_iff.1 h))]; exact ⟨rfl, hglob_vert⟩
    · have hfar' : ¬ (Fr.scale * |g.pos r' 0 - K0| < Fr.scale * |g.pos r 0 - K0|) :=
        fun h => hfar ((mul_lt_mul_iff_right₀ Fr.scale_pos).1 h)
      rw [if_neg hfar, if_neg hfar']
      exact ⟨rfl, by rw [show (r0 v).own = Fr.toLocal (g.pos r) from hown, Fr.toGlobal_toLocal]⟩
  · rw [if_neg hsame, if_neg (fun h => hsame (hprod_iff.1 h))]
    by_cases hclose : |g.pos r 0 - K0| < |g.pos r' 0 - K0|
    · have hclose' : Fr.scale * |g.pos r 0 - K0| < Fr.scale * |g.pos r' 0 - K0| :=
        mul_lt_mul_of_pos_left hclose Fr.scale_pos
      rw [if_pos hclose, if_pos hclose']
      exact ⟨rfl, by rw [show (r0 v).own = Fr.toLocal (g.pos r) from hown, Fr.toGlobal_toLocal]⟩
    · have hclose' : ¬ (Fr.scale * |g.pos r 0 - K0| < Fr.scale * |g.pos r' 0 - K0|) :=
        fun h => hclose ((mul_lt_mul_iff_right₀ Fr.scale_pos).1 h)
      rw [if_neg hclose, if_neg hclose']
      by_cases hfe : (∀ j, j ≠ r → SeesOpaque g.pos r j) ∧
          ((∀ j, j ≠ r → g.pos r 0 < g.pos j 0) ∨ (∀ j, j ≠ r → g.pos j 0 < g.pos r 0))
      · have hfe' : (show Finset P from (r0 v).seen).card = F.card ∧ strictExtremeView (r0 v) :=
          ⟨hfull_iff.2 hfe.1, hext_iff.2 hfe.2⟩
        rw [if_pos hfe, if_pos hfe']
        have hC0_eq : (otherPositions (r0 v)).erase (Fr.toLocal (g.pos r')) =
            (((Finset.univ.erase r).erase r').image p₀).image Fr.toLocal := by
          ext q; simp only [otherPositions, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, and_true]
          constructor
          · rintro ⟨hqr', hqr, hqs⟩
            change q ∈ (show Finset P from v.seen) at hqs; rw [mem_seen] at hqs
            rcases hqs with rfl | ⟨m, hmin, rfl⟩
            · exact absurd rfl hqr
            · have hmr : m ≠ r := ((mem_inSight_unlimited _ r m).1 hmin).1
              have hmr' : m ≠ r' := fun h => hqr' (by subst h; rfl)
              exact ⟨p₀ m, ⟨m, ⟨hmr', hmr⟩, rfl⟩, by simp [cur, (hC m hmr hmr').1]⟩
          · rintro ⟨p, ⟨m, ⟨hmr', hmr⟩, rfl⟩, rfl⟩
            refine ⟨fun h => hmr' (hinj (by rw [(hC m hmr hmr').1]; exact toLocal_inj Fr h)),
              fun h => hmr (hinj (by rw [(hC m hmr hmr').1]; exact toLocal_inj Fr h)), ?_⟩
            change _ ∈ (show Finset P from v.seen); rw [mem_seen]
            exact Or.inr ⟨m, (mem_inSight_unlimited _ r m).2 ⟨hmr, hfe.1 m hmr⟩, by simp [cur, (hC m hmr hmr').1]⟩
        have hHN_eq : ∀ d : ℝ,
            halfNormSet ((otherPositions (r0 v)).erase (Fr.toLocal (g.pos r')))
              ((r0 v).own 1) (Fr.scale * (x' - Fr.origin 1))
              (Fr.scale * (Fr.R 0 0 * (K0 - Fr.origin 0))) (Fr.R 0 0 * d) =
            halfNormSet (((Finset.univ.erase r).erase r').image p₀) x x' K0 d := by
          intro d
          rw [hC0_eq]; unfold halfNormSet
          have hdx_loc : Fr.scale * (x' - Fr.origin 1) - (r0 v).own 1 = Fr.scale * (x' - x) := by
            rw [show (r0 v).own = Fr.toLocal (g.pos r) from hown, loc1 hFr, hr1]; ring
          have hsq : Fr.R 0 0 * Fr.R 0 0 = 1 := by rcases axF_sign hFr with hs | hs <;> rw [hs] <;> norm_num
          ext z; simp only [Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨q, ⟨⟨p, hp, rfl⟩, hpos⟩, rfl⟩
            have h0 : ((Fr.toLocal p) 0 - Fr.scale * (Fr.R 0 0 * (K0 - Fr.origin 0))) * (Fr.R 0 0 * d) =
                Fr.scale * ((p 0 - K0) * d) := by
              rw [loc0 hFr]
              calc _ = Fr.scale * (Fr.R 0 0 * Fr.R 0 0) * ((p 0 - K0) * d) := by ring
                _ = _ := by rw [hsq]; ring
            have h1 : (Fr.toLocal p) 1 - (r0 v).own 1 = Fr.scale * (p 1 - x) := by
              rw [show (r0 v).own = Fr.toLocal (g.pos r) from hown, loc1 hFr, loc1 hFr, hr1]; ring
            refine ⟨p, ⟨hp, by rw [h0] at hpos; exact (mul_pos_iff_of_pos_left Fr.scale_pos).1 hpos⟩, ?_⟩
            rw [h1, h0, hdx_loc, mul_div_mul_left _ _ Fr.scale_pos.ne', mul_div_mul_left _ _ Fr.scale_pos.ne']
          · rintro ⟨p, ⟨hp, hpos⟩, rfl⟩
            have h0 : ((Fr.toLocal p) 0 - Fr.scale * (Fr.R 0 0 * (K0 - Fr.origin 0))) * (Fr.R 0 0 * d) =
                Fr.scale * ((p 0 - K0) * d) := by
              rw [loc0 hFr]
              calc _ = Fr.scale * (Fr.R 0 0 * Fr.R 0 0) * ((p 0 - K0) * d) := by ring
                _ = _ := by rw [hsq]; ring
            have h1 : (Fr.toLocal p) 1 - (r0 v).own 1 = Fr.scale * (p 1 - x) := by
              rw [show (r0 v).own = Fr.toLocal (g.pos r) from hown, loc1 hFr, loc1 hFr, hr1]; ring
            refine ⟨Fr.toLocal p, ⟨⟨p, hp, rfl⟩, by rw [h0]; exact mul_pos Fr.scale_pos hpos⟩, ?_⟩
            rw [h1, h0, hdx_loc, mul_div_mul_left _ _ Fr.scale_pos.ne', mul_div_mul_left _ _ Fr.scale_pos.ne']
        have hHN1 := hHN_eq (if g.pos r 0 < g.pos r' 0 then (-1 : ℝ) else 1)
        have hHN2 : halfNormSet ((otherPositions (r0 v)).erase (Fr.toLocal (g.pos r')))
            ((r0 v).own 1) (Fr.scale * (x' - Fr.origin 1))
            (Fr.scale * (Fr.R 0 0 * (K0 - Fr.origin 0))) (-(Fr.R 0 0 * (if g.pos r 0 < g.pos r' 0 then (-1 : ℝ) else 1))) =
            halfNormSet (((Finset.univ.erase r).erase r').image p₀) x x' K0 (-(if g.pos r 0 < g.pos r' 0 then (-1 : ℝ) else 1)) := by
          rw [show -(Fr.R 0 0 * (if g.pos r 0 < g.pos r' 0 then (-1 : ℝ) else 1)) =
            Fr.R 0 0 * (-(if g.pos r 0 < g.pos r' 0 then (-1 : ℝ) else 1)) by ring]
          exact hHN_eq _
        rw [hHN1, hHN2]
        by_cases hH : halfNormSet (((Finset.univ.erase r).erase r').image p₀) x x' K0 (if g.pos r 0 < g.pos r' 0 then (-1 : ℝ) else 1) =
            halfNormSet (((Finset.univ.erase r).erase r').image p₀) x x' K0 (-(if g.pos r 0 < g.pos r' 0 then (-1 : ℝ) else 1))
        · rw [if_pos hH, if_pos hH]
          have hexK_iff : (∃ p ∈ (otherPositions (r0 v)).erase (Fr.toLocal (g.pos r')),
              p 0 = Fr.scale * (Fr.R 0 0 * (K0 - Fr.origin 0))) ↔
              ∃ j, j ≠ r ∧ j ≠ r' ∧ p₀ j 0 = K0 := by
            rw [hC0_eq]; constructor
            · rintro ⟨q, hq, hq0⟩
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
              have hjr' := (Finset.mem_erase.1 hj).1
              have hjr := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
              rw [loc0 hFr] at hq0
              have h2 := mul_left_cancel₀ Fr.scale_pos.ne' hq0
              exact ⟨j, hjr, hjr', by rcases axF_sign hFr with hs | hs <;> rw [hs] at h2 <;> linarith⟩
            · rintro ⟨j, hjr, hjr', hj0⟩
              refine ⟨Fr.toLocal (p₀ j), Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
                (Finset.mem_erase.2 ⟨hjr', Finset.mem_erase.2 ⟨hjr, Finset.mem_univ _⟩⟩)), ?_⟩
              rw [loc0 hFr, hj0]
          by_cases hexK : ∃ j, j ≠ r ∧ j ≠ r' ∧ p₀ j 0 = K0
          · rw [if_pos hexK, if_pos (hexK_iff.2 hexK)]
            exact ⟨rfl, by rw [show (r0 v).own = Fr.toLocal (g.pos r) from hown, Fr.toGlobal_toLocal]⟩
          · rw [if_neg hexK, if_neg (fun h => hexK (hexK_iff.1 h))]
            exact ⟨rfl, hglob_right⟩
        · rw [if_neg hH, if_neg hH]
          by_cases hlex : finsetLexLt (halfNormSet (((Finset.univ.erase r).erase r').image p₀) x x' K0 (if g.pos r 0 < g.pos r' 0 then (-1 : ℝ) else 1))
              (halfNormSet (((Finset.univ.erase r).erase r').image p₀) x x' K0 (-(if g.pos r 0 < g.pos r' 0 then (-1 : ℝ) else 1)))
          · rw [if_pos hlex, if_pos hlex]
            refine ⟨rfl, ?_⟩
            have hdelta_eq : computeDest2Delta (r0 v) (Fr.toLocal (g.pos r')) (nearestRight (r0 v)) hL'_nonempty =
                Fr.scale * deltaGlob p₀ r r' x x' (g.pos r 0) (g.pos r' 0) :=
              computeDest2Delta_scale hFr hown hr1 hL'_ne hL'_nonempty hnr hx'_loc
            rw [hdelta_eq]
            ext m; fin_cases m
            · change (Fr.toGlobal _).ofLp 0 = g.pos r 0
              rw [glob0 hFr]; simp only [Matrix.cons_val_zero]
              rw [show (r0 v).own = Fr.toLocal (g.pos r) from hown, loc0 hFr]
              rcases axF_sign hFr with hs | hs <;> rw [hs] <;> field_simp [Fr.scale_pos.ne'] <;> ring
            · change (Fr.toGlobal _).ofLp 1 = x - deltaGlob p₀ r r' x x' (g.pos r 0) (g.pos r' 0)
              rw [glob1 hFr]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
              rw [show (r0 v).own = Fr.toLocal (g.pos r) from hown, loc1 hFr, hr1]
              field_simp [Fr.scale_pos.ne']; ring
          · rw [if_neg hlex, if_neg hlex]; exact ⟨rfl, hglob_right⟩
      · rw [if_neg hfe, if_neg (fun h => hfe ⟨hfull_iff.1 h.1, hext_iff.1 h.2⟩)]
        exact ⟨rfl, hglob_vert⟩

/-! #### Regime 1: `|p₀ b 0 - K0| < |p₀ a 0 - K0|` and `a` never moves left (same side, OR opp side with `H_a = H_b`) -/

open Classical in
/-- Helper: moving vertically along column `x` away from `r'` doubles `|r 0 - K0|` when `|r' 0 - K0| ≤ |r 0 - K0|`. -/
theorem PhaseTwo.vert_double_arith {r0 r'0 K0 : ℝ} (hne : r0 ≠ r'0) (hle : |r'0 - K0| ≤ |r0 - K0|) :
    let dir : ℝ := if r0 < r'0 then -1 else 1
    let y0 := r0 + dir * |r0 - K0|
    (y0 - K0) * (r0 - K0) > 0 ∧ |y0 - K0| = 2 * |r0 - K0| ∧
    AwayFrom r'0 r0 y0 ∧ AwayFrom K0 r0 y0 := by
  have hr0_ne : r0 ≠ K0 := by
    intro h; rw [h, sub_self, abs_zero] at hle
    have : r'0 = K0 := sub_eq_zero.1 (abs_nonpos_iff.1 hle)
    exact hne (h.trans this.symm)
  dsimp only
  by_cases hlt : r0 < r'0
  · rw [if_pos hlt]
    have hr0_lt : r0 < K0 := by
      by_contra hge; push_neg at hge
      have h1 : 0 ≤ r0 - K0 := sub_nonneg.2 hge
      have h2 : r0 - K0 < r'0 - K0 := sub_lt_sub_right hlt K0
      rw [abs_of_nonneg h1, abs_of_pos (by linarith)] at hle; linarith
    rw [abs_of_neg (sub_neg.2 hr0_lt)]
    have hy : r0 + -1 * -(r0 - K0) - K0 = 2 * (r0 - K0) := by ring
    refine ⟨by rw [hy]; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 hr0_lt.ne)],
      by rw [hy, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_neg (sub_neg.2 hr0_lt)],
      Or.inr (Or.inl ⟨hlt, by linarith⟩), Or.inr (Or.inl ⟨hr0_lt, by linarith⟩)⟩
  · rw [if_neg hlt]
    have hgt : r'0 < r0 := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
    have hr0_gt : K0 < r0 := by
      by_contra hle'; push_neg at hle'
      have h1 : r0 - K0 ≤ 0 := sub_nonpos.2 hle'
      have h2 : r'0 - K0 < r0 - K0 := sub_lt_sub_right hgt K0
      rw [abs_of_nonpos h1, abs_of_neg (by linarith)] at hle; linarith
    rw [abs_of_pos (sub_pos.2 hr0_gt)]
    have hy : r0 + 1 * (r0 - K0) - K0 = 2 * (r0 - K0) := by ring
    refine ⟨by rw [hy]; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 hr0_gt.ne')],
      by rw [hy, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (sub_pos.2 hr0_gt)],
      Or.inl ⟨hgt, by linarith⟩, Or.inl ⟨hr0_gt, by linarith⟩⟩

open Classical in
theorem PhaseTwo.awayFrom_trans {K0 u v w : ℝ} (h1 : AwayFrom K0 u v) (h2 : AwayFrom K0 v w) :
    AwayFrom K0 u w := by
  rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | rfl
  · rcases h2 with ⟨_, b2⟩ | ⟨b1, _⟩ | rfl <;> [exact Or.inl ⟨a1, le_trans a2 b2⟩; linarith; exact Or.inl ⟨a1, a2⟩]
  · rcases h2 with ⟨b1, _⟩ | ⟨_, b2⟩ | rfl <;> [linarith; exact Or.inr (Or.inl ⟨a1, le_trans b2 a2⟩); exact Or.inr (Or.inl ⟨a1, a2⟩)]
  · exact h2

open Classical in
noncomputable def PhaseTwo.Reg1Inv {n : ℕ} (rule : Rule n) (p₀ : Config n) (a b : Fin n)
    (x x' K0 : ℝ) (g : GS n (Fin 6)) : Prop :=
  g.pos b = p₀ b ∧ g.lt b = candidate ∧ NoopPh rule g b ∧
  (∀ j, j ≠ a → j ≠ b → g.pos j = p₀ j ∧ g.lt j = off ∧ NoopPh rule g j) ∧
  g.pos a 1 = x ∧ g.lt a = candidate ∧
  AwayFrom K0 (p₀ a 0) (g.pos a 0) ∧
  (match g.ph a with
    | .idle => True
    | .moving y =>
        (y 1 = x ∧ AwayFrom K0 (g.pos a 0) (y 0)) ∨
        (y = !₂[g.pos a 0, (x + x') / 2] ∧ ExtremeR p₀ b a (p₀ b) (g.pos a))
    | .looked Fr _ cf =>
        let out := rule (oview .unlimited (opaqueSight n) Fr cf a)
        (out.1 = candidate ∧
          (((Fr.toGlobal out.2) 1 = x ∧ AwayFrom K0 (g.pos a 0) ((Fr.toGlobal out.2) 0)) ∨
           (Fr.toGlobal out.2 = !₂[g.pos a 0, (x + x') / 2] ∧ ExtremeR p₀ b a (p₀ b) (g.pos a)))) ∨
        (out.1 = symmetry ∧ Fr.toGlobal out.2 = g.pos a ∧
          (p₀ a 0 - K0) * (p₀ b 0 - K0) < 0 ∧
          (∃ k, k ≠ a ∧ k ≠ b ∧ p₀ k 0 = K0) ∧
          (∀ j, j ≠ a → j ≠ b → ∀ l, l ≠ a → l ≠ b → l ≠ j → p₀ l ∉ openSegment ℝ (g.pos a) (p₀ j))))

open Classical in
theorem PhaseTwo.awayFrom_K0_dist {K0 u v : ℝ} (h : AwayFrom K0 u v) :
    |u - K0| ≤ |v - K0| ∧ (u ≠ K0 → (v - K0) * (u - K0) > 0) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl
  · rw [abs_of_pos (sub_pos.2 h1), abs_of_pos (sub_pos.2 (lt_of_lt_of_le h1 h2))]
    exact ⟨by linarith, fun _ => mul_pos (sub_pos.2 (lt_of_lt_of_le h1 h2)) (sub_pos.2 h1)⟩
  · rw [abs_of_neg (sub_neg.2 h1), abs_of_neg (sub_neg.2 (lt_of_le_of_lt h2 h1))]
    exact ⟨by linarith, fun _ => mul_pos_of_neg_of_neg (sub_neg.2 (lt_of_le_of_lt h2 h1)) (sub_neg.2 h1)⟩
  · exact ⟨le_rfl, fun hne => by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 hne)]⟩

open Classical in
theorem PhaseTwo.regime1_to_leader {n : ℕ} (form : PatternRule) (F : Multiset P)
    (hF : 2 < F.card) (hcard : F.card = n)
    {g : ℕ → GS n (Fin 6)} {fr : ℕ → Fin n → Frame} {tr : ℕ → Fin n → ℝ} {ev : ℕ → Ev n P}
    (hrun : OpaqueRun (runRule phaseTwoRule form F) g fr tr ev) (hax : OneAxis fr)
    {p₀ : Config n} {a b : Fin n} {x x' K0 : ℝ}
    (hp₀ : Function.Injective p₀) (hab : a ≠ b) (hx' : x < x')
    (ha1 : p₀ a 1 = x) (hb1 : p₀ b 1 = x)
    (hC₀ : ∀ j, j ≠ a → j ≠ b → x' ≤ p₀ j 1)
    (hL'_ne : ∃ u, u ≠ a ∧ u ≠ b ∧ p₀ u 1 = x')
    (hK0 : K0 = (∑ j ∈ Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x'), p₀ j 0) /
      ((Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x')).card : ℝ))
    (hfar0 : |p₀ b 0 - K0| < |p₀ a 0 - K0|)
    (hcase : 0 ≤ (p₀ a 0 - K0) * (p₀ b 0 - K0) ∨
      halfNormSet (((Finset.univ.erase a).erase b).image p₀) x x' K0 (if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1) =
      halfNormSet (((Finset.univ.erase a).erase b).image p₀) x x' K0 (-(if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1)))
    {t₀ : ℕ} (hinv0 : Reg1Inv (runRule phaseTwoRule form F) p₀ a b x x' K0 (g t₀)) :
    ∃ t ≥ t₀, Leader (g t) ∧ PendingNoops (runRule phaseTwoRule form F) (g t) := by
  have ha0_ne : p₀ a 0 ≠ K0 := fun h => by rw [h, sub_self, abs_zero] at hfar0; linarith [abs_nonneg (p₀ b 0 - K0)]
  have hba_ne : b ≠ a := Ne.symm hab
  have hC₀_ba : ∀ j, j ≠ b → j ≠ a → x' ≤ p₀ j 1 := fun j h1 h2 => hC₀ j h2 h1
  have hL'_ba : ∃ u, u ≠ b ∧ u ≠ a ∧ p₀ u 1 = x' := by obtain ⟨u, h1, h2, h3⟩ := hL'_ne; exact ⟨u, h2, h1, h3⟩
  have hK0_ba : K0 = (∑ j ∈ Finset.univ.filter (fun j => j ≠ b ∧ j ≠ a ∧ p₀ j 1 = x'), p₀ j 0) /
      ((Finset.univ.filter (fun j => j ≠ b ∧ j ≠ a ∧ p₀ j 1 = x')).card : ℝ) := by
    have hfilt : Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x') =
        Finset.univ.filter (fun j => j ≠ b ∧ j ≠ a ∧ p₀ j 1 = x') := by
      ext j; simp [and_left_comm, and_comm]
    rw [hK0, hfilt]
  have hdir_eq : ∀ pa0 : ℝ, AwayFrom K0 (p₀ a 0) pa0 →
      (if pa0 < p₀ b 0 then (-1 : ℝ) else 1) = (if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1) := by
    intro pa0 haw
    have ⟨hd, hsgn⟩ := awayFrom_K0_dist haw
    have hs := hsgn ha0_ne
    by_cases hlt : p₀ a 0 < p₀ b 0
    · rw [if_pos hlt, if_pos]
      have ha_lt : p₀ a 0 < K0 := by
        by_contra hge; push_neg at hge
        rw [abs_of_nonneg (sub_nonneg.2 hge), abs_of_pos (by linarith)] at hfar0; linarith
      have : pa0 ≤ p₀ a 0 := by rcases haw with ⟨h1, _⟩ | ⟨_, h2⟩ | rfl <;> linarith
      linarith
    · rw [if_neg hlt, if_neg]
      have hgt : p₀ b 0 < p₀ a 0 := lt_of_le_of_ne (le_of_not_gt hlt) (fun h => by rw [h] at hfar0; exact lt_irrefl _ hfar0)
      have ha_gt : K0 < p₀ a 0 := by
        by_contra hle; push_neg at hle
        rw [abs_of_nonpos (sub_nonpos.2 hle), abs_of_neg (by linarith)] at hfar0; linarith
      have : p₀ a 0 ≤ pa0 := by rcases haw with ⟨_, h2⟩ | ⟨h1, _⟩ | rfl <;> linarith
      linarith
  have hsame_iff : ∀ pa0 : ℝ, AwayFrom K0 (p₀ a 0) pa0 →
      (0 ≤ (pa0 - K0) * (p₀ b 0 - K0) ↔ 0 ≤ (p₀ a 0 - K0) * (p₀ b 0 - K0)) := by
    intro pa0 haw
    have hs := (awayFrom_K0_dist haw).2 ha0_ne
    constructor <;> intro h
    · have : 0 ≤ (pa0 - K0) * (p₀ a 0 - K0) * ((p₀ a 0 - K0) * (p₀ b 0 - K0)) := by
        have e : (pa0 - K0) * (p₀ a 0 - K0) * ((p₀ a 0 - K0) * (p₀ b 0 - K0)) =
            ((p₀ a 0 - K0) ^ 2) * ((pa0 - K0) * (p₀ b 0 - K0)) := by ring
        rw [e]; exact mul_nonneg (sq_nonneg _) h
      exact (mul_nonneg_iff_of_pos_left hs).1 this
    · have : 0 ≤ (p₀ a 0 - K0) * (pa0 - K0) * ((pa0 - K0) * (p₀ b 0 - K0)) := by
        have e : (p₀ a 0 - K0) * (pa0 - K0) * ((pa0 - K0) * (p₀ b 0 - K0)) =
            ((pa0 - K0) ^ 2) * ((p₀ a 0 - K0) * (p₀ b 0 - K0)) := by ring
        rw [e]; exact mul_nonneg (sq_nonneg _) h
      exact (mul_nonneg_iff_of_pos_left (by linarith)).1 this
  have hview_b_stay : ∀ st : GS n (Fin 6), Reg1Inv (runRule phaseTwoRule form F) p₀ a b x x' K0 st →
      ∀ Fr, AxF Fr →
        runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr (cur st) b) =
          (candidate, Fr.toLocal (p₀ b)) := by
    intro st hst Fr hFr
    obtain ⟨hpb, hlb, _, hC, ha1s, hlas, haw, _⟩ := hst
    have ⟨hd, _⟩ := awayFrom_K0_dist haw
    have hfar : |p₀ b 0 - K0| < |st.pos a 0 - K0| := lt_of_lt_of_le hfar0 hd
    have hne0 : st.pos b 0 ≠ st.pos a 0 := fun h => by rw [hpb] at h; rw [h] at hfar; exact lt_irrefl _ hfar
    have hbc : BothCand p₀ b a x st := ⟨by rw [hpb]; exact hb1, ha1s, hne0, hlb, hlas, fun j h1 h2 => ⟨(hC j h2 h1).1, (hC j h2 h1).2.1⟩⟩
    have hv := cand_view_r form F hF hcard hp₀ hba_ne hx' hC₀_ba hL'_ba hK0_ba hbc hFr
    rw [hpb] at hv
    by_cases h1 : 0 ≤ (p₀ b 0 - K0) * (st.pos a 0 - K0)
    · rw [if_pos h1, if_neg (not_lt_of_gt hfar)] at hv
      exact Prod.ext hv.1 (by rw [← hv.2, Fr.toLocal_toGlobal])
    · rw [if_neg h1, if_pos hfar] at hv
      exact Prod.ext hv.1 (by rw [← hv.2, Fr.toLocal_toGlobal])
  -- By contradiction: assume no Leader+PendingNoops is reached from t₀!
  by_contra hno
  -- Step function: either stays in Reg1Inv, or exits into ResetInv (a moves right) or Sym1Inv (a sets symmetry)!
  have hstep_or_exit : ∀ s, t₀ ≤ s → Reg1Inv (runRule phaseTwoRule form F) p₀ a b x x' K0 (g s) →
      Reg1Inv (runRule phaseTwoRule form F) p₀ a b x x' K0 (g (s + 1)) := by
    intro s hs hst
    obtain ⟨hpb, hlb, hnb, hC, ha1s, hlas, haw, hpha⟩ := hst
    have hst0 : Reg1Inv (runRule phaseTwoRule form F) p₀ a b x x' K0 (g s) :=
      ⟨hpb, hlb, hnb, hC, ha1s, hlas, haw, hpha⟩
    have ⟨hd, _⟩ := awayFrom_K0_dist haw
    have hfar : |p₀ b 0 - K0| < |(g s).pos a 0 - K0| := lt_of_lt_of_le hfar0 hd
    have hne0 : (g s).pos a 0 ≠ (g s).pos b 0 := fun h => by rw [h, hpb] at hfar; exact lt_irrefl _ hfar
    have hbc : BothCand p₀ a b x (g s) := ⟨ha1s, by rw [hpb]; exact hb1, hne0, hlas, hlb, fun j h1 h2 => ⟨(hC j h1 h2).1, (hC j h1 h2).2.1⟩⟩
    rw [hrun.step s]
    cases he : ev s with
    | idle => exact hst0
    | look i =>
      dsimp [gstep]
      cases hpi : (g s).ph i with
      | looked _ _ _ => exact hst0
      | moving _ => exact hst0
      | idle =>
        by_cases hia : i = a
        · subst hia
          refine ⟨hpb, hlb, by simpa [NoopPh, Function.update_of_ne hba_ne] using hnb,
            fun j hja hjb => ⟨(hC j hja hjb).1, (hC j hja hjb).2.1, by simpa [NoopPh, Function.update_of_ne hja] using (hC j hja hjb).2.2⟩,
            ha1s, hlas, haw, ?_⟩
          simp only [Function.update_self]
          have hv := cand_view_r form F hF hcard hp₀ hab hx' hC₀ hL'_ne hK0 hbc (hax s i)
          rw [hpb] at hv
          by_cases hsame : 0 ≤ ((g s).pos i 0 - K0) * (p₀ b 0 - K0)
          · rw [if_pos hsame, if_pos hfar] at hv
            by_cases hext : (∀ j, j ≠ i → (g s).pos i 0 < (g s).pos j 0) ∨ (∀ j, j ≠ i → (g s).pos j 0 < (g s).pos i 0)
            · rw [if_pos hext] at hv
              left; refine ⟨hv.1, Or.inr ⟨hv.2, ?_⟩⟩
              rcases hext with h1 | h2
              · left; exact ⟨fun j hjb hji => by rw [← (hC j hji hjb).1]; exact h1 j hji, by rw [← hpb]; exact h1 b hba_ne⟩
              · right; exact ⟨fun j hjb hji => by rw [← (hC j hji hjb).1]; exact h2 j hji, by rw [← hpb]; exact h2 b hba_ne⟩
            · rw [if_neg hext] at hv
              have hvda := vert_double_arith (r0 := (g s).pos i 0) (r'0 := p₀ b 0) (K0 := K0) (by rwa [← hpb]) hfar.le
              left; exact ⟨hv.1, Or.inl ⟨by rw [hv.2]; simp, by rw [hv.2]; simp only [Matrix.cons_val_zero]; exact hvda.2.2.2⟩⟩
          · rw [if_neg hsame, if_neg (not_lt_of_gt hfar)] at hv
            have hnot_same0 : (p₀ i 0 - K0) * (p₀ b 0 - K0) < 0 := lt_of_not_ge (fun h => hsame ((hsame_iff _ haw).2 h))
            have hH_eq := hcase.resolve_left (not_le_of_gt hnot_same0)
            rw [← hdir_eq _ haw] at hH_eq
            by_cases hfe : (∀ j, j ≠ i → SeesOpaque (g s).pos i j) ∧
                ((∀ j, j ≠ i → (g s).pos i 0 < (g s).pos j 0) ∨ (∀ j, j ≠ i → (g s).pos j 0 < (g s).pos i 0))
            · rw [if_pos hfe, if_pos hH_eq] at hv
              by_cases hexK : ∃ j, j ≠ i ∧ j ≠ b ∧ p₀ j 0 = K0
              · rw [if_pos hexK] at hv
                right; refine ⟨hv.1, hv.2, hnot_same0, hexK, fun j hji hjb l hli hlb' hlj hmem => ?_⟩
                exact hfe.1 j hji l hli hlj (by rw [(hC l hli hlb').1, (hC j hji hjb).1]; exact hmem)
              · rw [if_neg hexK] at hv
                left; refine ⟨hv.1, Or.inr ⟨hv.2, ?_⟩⟩
                rcases hfe.2 with h1 | h2
                · left; exact ⟨fun j hjb hji => by rw [← (hC j hji hjb).1]; exact h1 j hji, by rw [← hpb]; exact h1 b hba_ne⟩
                · right; exact ⟨fun j hjb hji => by rw [← (hC j hji hjb).1]; exact h2 j hji, by rw [← hpb]; exact h2 b hba_ne⟩
            · rw [if_neg hfe] at hv
              have hvda := vert_double_arith (r0 := (g s).pos i 0) (r'0 := p₀ b 0) (K0 := K0) (by rwa [← hpb]) hfar.le
              left; exact ⟨hv.1, Or.inl ⟨by rw [hv.2]; simp, by rw [hv.2]; simp only [Matrix.cons_val_zero]; exact hvda.2.2.2⟩⟩
        · by_cases hib : i = b
          · subst hib
            refine ⟨hpb, hlb, ?_, fun j hja hjb => ⟨(hC j hja hjb).1, (hC j hja hjb).2.1, by simpa [NoopPh, Function.update_of_ne hjb] using (hC j hja hjb).2.2⟩,
              ha1s, hlas, haw, by simpa [Function.update_of_ne hab] using hpha⟩
            simp only [NoopPh, Function.update_self, hlb, hpb]
            rw [hview_b_stay (g s) hst0 (fr s i) (hax s i)]
            exact ⟨rfl, (fr s i).toGlobal_toLocal _⟩
          · refine ⟨hpb, hlb, by simpa [NoopPh, Function.update_of_ne (Ne.symm hib)] using hnb,
              fun j hja hjb => ?_, ha1s, hlas, haw, by simpa [Function.update_of_ne (Ne.symm hia)] using hpha⟩
            by_cases hji : j = i
            · subst hji
              refine ⟨(hC j hja hjb).1, (hC j hja hjb).2.1, ?_⟩
              simp only [NoopPh, Function.update_self, (hC j hja hjb).1, (hC j hja hjb).2.1]
              rw [cand_view_C0 form F hF hp₀ hx' hC₀ hbc (hax s j) hja hjb]
              exact ⟨rfl, (fr s j).toGlobal_toLocal _⟩
            · exact ⟨(hC j hja hjb).1, (hC j hja hjb).2.1, by simpa [NoopPh, Function.update_of_ne hji] using (hC j hja hjb).2.2⟩
    | compute i =>
      dsimp [gstep]
      cases hpi : (g s).ph i with
      | idle => exact hst0
      | moving _ => exact hst0
      | looked Fr τ cf =>
        by_cases hia : i = a
        · subst hia; rw [hpi] at hpha
          rcases hpha with ⟨h1, h2⟩ | ⟨h1, h2, hopp0, hexK, hfull⟩
          · refine ⟨hpb, by simp [Function.update_of_ne hba_ne, hlb],
              by simpa [NoopPh, Function.update_of_ne hba_ne] using hnb,
              fun j hja hjb => ⟨(hC j hja hjb).1, by simp [Function.update_of_ne hja, (hC j hja hjb).2.1],
                by simpa [NoopPh, Function.update_of_ne hja] using (hC j hja hjb).2.2⟩,
              ha1s, by simp [Function.update_self, h1], haw, by simp only [Function.update_self, moveTo]; exact h2⟩
          · -- a just set light symmetry! Enter Sym1Inv → symOne_to_leader → contradiction with hno!
            exfalso; apply hno
            have hH_eq := hcase.resolve_left (not_le_of_gt hopp0)
            have hC₀_sym := halfNormSet_eq_sym hx' (by split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]) hH_eq
            obtain ⟨k, hki, hkb, hk0⟩ := hexK
            set S_K := Finset.univ.filter (fun j => j ≠ i ∧ j ≠ b ∧ p₀ j 0 = K0)
            have hSK_ne : S_K.Nonempty := ⟨k, by simp [S_K, hki, hkb, hk0]⟩
            obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := S_K.exists_min_image (fun j => p₀ j 1) hSK_ne
            have hk₀' := (Finset.mem_filter.1 hk₀_mem).2
            have hpa_eq : (g s).pos i = !₂[(g s).pos i 0, x] := by ext m; fin_cases m <;> [rfl; exact ha1s]
            have hs1 : Sym1Inv (runRule phaseTwoRule form F) p₀ i b x K0 ((g s).pos i 0) (g (s + 1)) := by
              rw [hrun.step s, he]; dsimp [gstep]; rw [hpi]
              refine ⟨hpa_eq, by simp [Function.update_self, h1],
                by simp [NoopPh, Function.update_self, moveTo, h2],
                by rw [hpb]; exact hb1,
                by rw [hpb]; exact lt_of_not_ge (fun h => not_le_of_gt hopp0 ((hsame_iff _ haw).1 (by linarith))),
                by rw [hpb]; exact hfar.le,
                Or.inl (by simp [Function.update_of_ne hba_ne, hlb]),
                fun j hji hjb => ⟨(hC j hji hjb).1, by simp [Function.update_of_ne hji, (hC j hji hjb).2.1],
                  by simpa [NoopPh, Function.update_of_ne hji] using (hC j hji hjb).2.2⟩,
                ?_⟩
              simp only [Function.update_of_ne hba_ne]
              cases hpb_eq : (g s).ph b with
              | idle => trivial
              | moving y =>
                have hy : y = p₀ b := by simpa [NoopPh, hpb_eq, hpb] using hnb
                subst hy
                refine ⟨fun h => absurd (hlb.symm.trans h) (by decide), hb1,
                  lt_of_not_ge (fun h => not_le_of_gt hopp0 ((hsame_iff _ haw).1 (by linarith))), hfar.le⟩
              | looked Fr' τ' cf' =>
                have hno_b : (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr' cf' b)).1 = candidate ∧
                    Fr'.toGlobal (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr' cf' b)).2 = p₀ b := by
                  simpa [NoopPh, hpb_eq, hpb, hlb] using hnb
                left; exact ⟨hlb, hno_b.1, by rw [hno_b.2]; exact hb1,
                  by rw [hno_b.2]; exact lt_of_not_ge (fun h => not_le_of_gt hopp0 ((hsame_iff _ haw).1 (by linarith))),
                  by rw [hno_b.2]; exact hfar.le⟩
            have hfull' : ∀ j, j ≠ i → j ≠ b → ∀ l, l ≠ i → l ≠ b → l ≠ j →
                p₀ l ∉ openSegment ℝ !₂[(g s).pos i 0, x] (p₀ j) := by
              rw [← hpa_eq]; exact hfull
            obtain ⟨t', ht', hl, hn⟩ := symOne_to_leader form F hF hcard hrun hax hp₀ hab hk₀'.1 hk₀'.2.1
              hx' hC₀ hL'_ne hK0 hk₀'.2.2 (fun j hj1 hj2 hj0 => hk₀_min j (by simp [S_K, hj1, hj2, hj0]))
              hC₀_sym hfull' hs1
            exact ⟨t', by omega, hl, hn⟩
        · by_cases hib : i = b
          · subst hib
            have hno_b : (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr cf i)).1 = candidate ∧
                Fr.toGlobal (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr cf i)).2 = p₀ i := by
              simpa [NoopPh, hpi, hpb, hlb] using hnb
            refine ⟨hpb, by simp [Function.update_self, hno_b.1],
              by simp [NoopPh, Function.update_self, moveTo, hno_b.2, hpb],
              fun j hja hjb => ⟨(hC j hja hjb).1, by simp [Function.update_of_ne hjb, (hC j hja hjb).2.1],
                by simpa [NoopPh, Function.update_of_ne hjb] using (hC j hja hjb).2.2⟩,
              ha1s, by simp [Function.update_of_ne hab, hlas], haw,
              by simpa [Function.update_of_ne hab] using hpha⟩
          · have hig := hC i hia hib
            have hno_i : (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr cf i)).1 = off ∧
                Fr.toGlobal (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr cf i)).2 = p₀ i := by
              simpa [NoopPh, hpi, hig.1, hig.2.1] using hig.2.2
            refine ⟨hpb, by simp [Function.update_of_ne (Ne.symm hib), hlb],
              by simpa [NoopPh, Function.update_of_ne (Ne.symm hib)] using hnb,
              fun j hja hjb => ?_, ha1s, by simp [Function.update_of_ne (Ne.symm hia), hlas], haw,
              by simpa [Function.update_of_ne (Ne.symm hia)] using hpha⟩
            by_cases hji : j = i
            · subst hji; exact ⟨hig.1, by simp [Function.update_self, hno_i.1],
                by simp [NoopPh, Function.update_self, moveTo, hno_i.2, hig.1]⟩
            · exact ⟨(hC j hja hjb).1, by simp [Function.update_of_ne hji, (hC j hja hjb).2.1],
                by simpa [NoopPh, Function.update_of_ne hji] using (hC j hja hjb).2.2⟩
    | progress i q =>
      dsimp [gstep]
      cases hpi : (g s).ph i with
      | idle => exact hst0
      | looked _ _ _ => exact hst0
      | moving y =>
        dsimp only; split_ifs with hq
        · by_cases hia : i = a
          · subst hia; rw [hpi] at hpha
            rcases hpha with ⟨hy1, haw_y⟩ | ⟨rfl, hext_a⟩
            · obtain ⟨α, β, hα, hβ, hab', rfl⟩ := hq
              have hq1 : ((α • (g s).pos i + β • y) : P) 1 = x := by
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha1s, hy1]; rw [← add_mul, hab', one_mul]
              obtain ⟨haw1, haw2⟩ := awayFrom_seg haw_y α β hα hβ hab'
                (by change ((α • (g s).pos i + β • y) : P) 0 = α * (g s).pos i 0 + β * y 0; simp)
              have haw_trans : AwayFrom K0 (p₀ i 0) (((α • (g s).pos i + β • y) : P) 0) :=
                awayFrom_trans haw haw1
              refine ⟨by simp [Function.update_of_ne hba_ne, hpb], hlb,
                by simpa [NoopPh, Function.update_of_ne hba_ne] using hnb,
                fun j hja hjb => ⟨by simp [Function.update_of_ne hja, (hC j hja hjb).1], (hC j hja hjb).2.1,
                  by simpa [NoopPh, Function.update_of_ne hja] using (hC j hja hjb).2.2⟩,
                by simp only [Function.update_self, hq1], hlas, by simp only [Function.update_self]; exact haw_trans,
                by rw [hpi]; simp only [Function.update_self]; exact Or.inl ⟨hy1, haw2⟩⟩
            · -- a is progressing right to !₂[g.pos a 0, (x+x')/2]!
              -- If q 1 = x, then q = g.pos a (unchanged); if q 1 > x, ResetInv holds → stageA_to_leader → contradiction!
              obtain ⟨α, β, hα, hβ, hab', rfl⟩ := hq
              have hq0 : ((α • (g s).pos i + β • !₂[(g s).pos i 0, (x + x') / 2]) : P) 0 = (g s).pos i 0 := by
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; rw [← add_mul, hab', one_mul]
              have hq1_ge : x ≤ ((α • (g s).pos i + β • !₂[(g s).pos i 0, (x + x') / 2]) : P) 1 := by
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha1s, Matrix.cons_val_one, Matrix.cons_val_fin_one]
                have : α * x + β * x = x := by rw [← add_mul, hab', one_mul]
                nlinarith
              have hq1_le : ((α • (g s).pos i + β • !₂[(g s).pos i 0, (x + x') / 2]) : P) 1 ≤ (x + x') / 2 := by
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha1s, Matrix.cons_val_one, Matrix.cons_val_fin_one]
                have : α * ((x + x') / 2) + β * ((x + x') / 2) = (x + x') / 2 := by rw [← add_mul, hab', one_mul]
                nlinarith
              rcases eq_or_lt_of_le hq1_ge with hq1_eq | hq1_gt
              · have hq_eq : (α • (g s).pos i + β • !₂[(g s).pos i 0, (x + x') / 2] : P) = (g s).pos i := by
                  ext m; fin_cases m <;> [exact hq0; exact hq1_eq.symm.trans ha1s.symm]
                have hupd : Function.update (g s).pos i (α • (g s).pos i + β • !₂[(g s).pos i 0, (x + x') / 2]) = (g s).pos := by
                  rw [hq_eq]; exact Function.update_eq_self _ _
                simp only [hupd]; exact hst0
              · exfalso; apply hno
                have hres : ResetInv (runRule phaseTwoRule form F) p₀ b i x x' (g (s + 1)) := by
                  rw [hrun.step s, he]; dsimp [gstep]; rw [hpi]; dsimp only
                  rw [if_pos ⟨α, β, hα, hβ, hab', rfl⟩]
                  have hext_q : ExtremeR p₀ b i (p₀ b) (α • (g s).pos i + β • !₂[(g s).pos i 0, (x + x') / 2]) := by
                    rcases hext_a with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · left; exact ⟨fun j hj1 hj2 => by rw [hq0]; exact h1 j hj1 hj2, by rw [hq0]; exact h2⟩
                    · right; exact ⟨fun j hj1 hj2 => by rw [hq0]; exact h1 j hj1 hj2, by rw [hq0]; exact h2⟩
                  refine ⟨⟨by simp only [Function.update_self, Function.update_of_ne hba_ne, hpb, hb1]; exact hq1_gt,
                    by simp [Function.update_of_ne hba_ne, hpb, hb1],
                    by simp only [Function.update_self]; exact hq1_ge,
                    by simp only [Function.update_self]; exact hq1_le,
                    Or.inl (by simp only [Function.update_self, Function.update_of_ne hba_ne, hpb]; exact hext_q)⟩,
                    fun j hj1 hj2 => ⟨by simp [Function.update_of_ne hj2, (hC j hj2 hj1).1], (hC j hj2 hj1).2.1,
                      by simpa [NoopPh, Function.update_of_ne hj2] using (hC j hj2 hj1).2.2⟩,
                    Or.inl hlb, Or.inl hlas, fun h => absurd (hlas.symm.trans h) (by decide), ?_, ?_⟩
                  · simp only [PhW, Function.update_of_ne hba_ne]
                    cases hpb_eq : (g s).ph b with
                    | idle => trivial
                    | moving yb =>
                      have hyb : yb = p₀ b := by simpa [NoopPh, hpb_eq, hpb] using hnb
                      exact ⟨fun _ => by rw [hyb, hpb], Or.inl (by rw [hyb, hpb])⟩
                    | looked Fr' τ' cf' =>
                      have hno_b : (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr' cf' b)).1 = candidate ∧
                          Fr'.toGlobal (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr' cf' b)).2 = p₀ b := by
                        simpa [NoopPh, hpb_eq, hpb, hlb] using hnb
                      exact Or.inr ⟨hlb, hno_b.1, Or.inl (by rw [hno_b.2, hpb])⟩
                  · simp only [PhR, hpi, Function.update_self, Function.update_of_ne hba_ne, hpb]
                    exact ⟨fun h => absurd (hlas.symm.trans h) (by decide),
                      Or.inr (Or.inl ⟨by simp [hq0], by simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; exact hq1_le, by simp, hext_q⟩)⟩
                obtain ⟨t', ht', hl, hn⟩ := stageA_to_leader phaseTwoRule form F hF hcard hrun hax hp₀ hx' hC₀_ba hL'_ba hres
                exact ⟨t', by omega, hl, hn⟩
          · by_cases hib : i = b
            · subst hib
              have hy : y = p₀ i := by simpa [NoopPh, hpi, hpb] using hnb
              subst hy; rw [hpb, segment_same, Set.mem_singleton_iff] at hq; subst hq
              have hupd : Function.update (g s).pos i (p₀ i) = (g s).pos := by rw [← hpb]; exact Function.update_eq_self _ _
              simp only [hupd]; exact hst0
            · have hig := hC i hia hib
              have hy : y = p₀ i := by simpa [NoopPh, hpi, hig.1] using hig.2.2
              subst hy; rw [hig.1, segment_same, Set.mem_singleton_iff] at hq; subst hq
              have hupd : Function.update (g s).pos i (p₀ i) = (g s).pos := by rw [← hig.1]; exact Function.update_eq_self _ _
              simp only [hupd]; exact hst0
        · exact hst0
    | arrive i =>
      dsimp [gstep]
      cases hpi : (g s).ph i with
      | idle => exact hst0
      | looked _ _ _ => exact hst0
      | moving y =>
        by_cases hia : i = a
        · subst hia; rw [hpi] at hpha
          rcases hpha with ⟨hy1, haw_y⟩ | ⟨rfl, hext_a⟩
          · have haw_trans : AwayFrom K0 (p₀ i 0) (y 0) := awayFrom_trans haw haw_y
            refine ⟨by simp [Function.update_of_ne hba_ne, hpb], hlb,
              by simpa [NoopPh, Function.update_of_ne hba_ne] using hnb,
              fun j hja hjb => ⟨by simp [Function.update_of_ne hja, (hC j hja hjb).1], (hC j hja hjb).2.1,
                by simpa [NoopPh, Function.update_of_ne hja] using (hC j hja hjb).2.2⟩,
              by simp [Function.update_self, hy1], hlas, by simp [Function.update_self, haw_trans],
              by simp [Function.update_self]⟩
          · -- a arrived at !₂[g.pos a 0, (x+x')/2] > x! ResetInv holds → stageA_to_leader → contradiction!
            exfalso; apply hno
            have hres : ResetInv (runRule phaseTwoRule form F) p₀ b i x x' (g (s + 1)) := by
              rw [hrun.step s, he]; dsimp [gstep]; rw [hpi]
              have hext_y : ExtremeR p₀ b i (p₀ b) !₂[(g s).pos i 0, (x + x') / 2] := by
                rcases hext_a with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · left; exact ⟨fun j hj1 hj2 => by simp [h1 j hj1 hj2], by simp [h2]⟩
                · right; exact ⟨fun j hj1 hj2 => by simp [h1 j hj1 hj2], by simp [h2]⟩
              refine ⟨⟨by simp [Function.update_self, Function.update_of_ne hba_ne, hpb, hb1]; linarith,
                by simp [Function.update_of_ne hba_ne, hpb, hb1],
                by simp; linarith, by simp,
                Or.inl (by simp only [Function.update_self, Function.update_of_ne hba_ne, hpb]; exact hext_y)⟩,
                fun j hj1 hj2 => ⟨by simp [Function.update_of_ne hj2, (hC j hj2 hj1).1], (hC j hj2 hj1).2.1,
                  by simpa [NoopPh, Function.update_of_ne hj2] using (hC j hj2 hj1).2.2⟩,
                Or.inl hlb, Or.inl hlas, fun h => absurd (hlas.symm.trans h) (by decide), ?_,
                by simp [PhR, Function.update_self]⟩
              simp only [PhW, Function.update_of_ne hba_ne]
              cases hpb_eq : (g s).ph b with
              | idle => trivial
              | moving yb =>
                have hyb : yb = p₀ b := by simpa [NoopPh, hpb_eq, hpb] using hnb
                exact ⟨fun _ => by rw [hyb, hpb], Or.inl (by rw [hyb, hpb])⟩
              | looked Fr' τ' cf' =>
                have hno_b : (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr' cf' b)).1 = candidate ∧
                    Fr'.toGlobal (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr' cf' b)).2 = p₀ b := by
                  simpa [NoopPh, hpb_eq, hpb, hlb] using hnb
                exact Or.inr ⟨hlb, hno_b.1, Or.inl (by rw [hno_b.2, hpb])⟩
            obtain ⟨t', ht', hl, hn⟩ := stageA_to_leader phaseTwoRule form F hF hcard hrun hax hp₀ hx' hC₀_ba hL'_ba hres
            exact ⟨t', by omega, hl, hn⟩
        · by_cases hib : i = b
          · subst hib
            have hy : y = p₀ i := by simpa [NoopPh, hpi, hpb] using hnb
            subst hy
            have hupd : Function.update (g s).pos i (p₀ i) = (g s).pos := by rw [← hpb]; exact Function.update_eq_self _ _
            refine ⟨by simp [hupd, hpb], hlb, by simp [NoopPh, Function.update_self],
              fun j hja hjb => ⟨by simp [hupd, (hC j hja hjb).1], (hC j hja hjb).2.1,
                by simpa [NoopPh, hupd, Function.update_of_ne hjb] using (hC j hja hjb).2.2⟩,
              by simp [hupd, ha1s], hlas, by simp [hupd, haw],
              by simpa [hupd, Function.update_of_ne hab] using hpha⟩
          · have hig := hC i hia hib
            have hy : y = p₀ i := by simpa [NoopPh, hpi, hig.1] using hig.2.2
            subst hy
            have hupd : Function.update (g s).pos i (p₀ i) = (g s).pos := by rw [← hig.1]; exact Function.update_eq_self _ _
            refine ⟨by simp [hupd, hpb], hlb, by simpa [NoopPh, hupd, Function.update_of_ne (Ne.symm hib)] using hnb,
              fun j hja hjb => ?_, by simp [hupd, ha1s], hlas, by simp [hupd, haw],
              by simpa [hupd, Function.update_of_ne (Ne.symm hia)] using hpha⟩
            by_cases hji : j = i
            · subst hji; exact ⟨by simp [hupd, hig.1], hig.2.1, by simp [NoopPh, Function.update_self]⟩
            · exact ⟨by simp [hupd, (hC j hja hjb).1], (hC j hja hjb).2.1,
                by simpa [NoopPh, hupd, Function.update_of_ne hji] using (hC j hja hjb).2.2⟩
  have hR1 : ∀ t, t₀ ≤ t → Reg1Inv (runRule phaseTwoRule form F) p₀ a b x x' K0 (g t) := by
    intro t ht; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht
    induction m with
    | zero => simpa using hinv0
    | succ m ih => rw [show t₀ + (m + 1) = t₀ + m + 1 by omega]; exact hstep_or_exit _ (by omega) ih
  have hd_mono : ∀ t s, t₀ ≤ t → t ≤ s → |(g t).pos a 0 - K0| ≤ |(g s).pos a 0 - K0| := by
    intro t s ht hts
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts; clear hts
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      refine le_trans ih ?_
      have hst := hR1 (t + d) (by omega)
      rw [show t + (d + 1) = t + d + 1 by omega, hrun.step (t + d)]
      cases he : ev (t + d) with
      | idle => exact le_rfl
      | look i => dsimp [gstep]; cases (g (t + d)).ph i <;> exact le_rfl
      | compute i => dsimp [gstep]; cases (g (t + d)).ph i <;> exact le_rfl
      | progress i q =>
        dsimp [gstep]
        cases hpi : (g (t + d)).ph i with
        | idle => exact le_rfl
        | looked _ _ _ => exact le_rfl
        | moving y =>
          dsimp only; split_ifs with hq
          · by_cases hia : i = a
            · subst hia; simp only [Function.update_self]
              have hpha := hst.2.2.2.2.2.2.2; rw [hpi] at hpha
              rcases hpha with ⟨_, haw_y⟩ | ⟨rfl, _⟩
              · obtain ⟨α, β, hα, hβ, hab', rfl⟩ := hq
                exact (awayFrom_K0_dist (awayFrom_seg haw_y α β hα hβ hab'
                  (by change ((α • (g (t + d)).pos i + β • y) : P) 0 = α * (g (t + d)).pos i 0 + β * y 0; simp)).1).1
              · obtain ⟨α, β, hα, hβ, hab', rfl⟩ := hq
                have hq0 : ((α • (g (t + d)).pos i + β • !₂[(g (t + d)).pos i 0, (x + x') / 2]) : P) 0 = (g (t + d)).pos i 0 := by
                  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; rw [← add_mul, hab', one_mul]
                rw [hq0]
            · simp [Function.update_of_ne (Ne.symm hia)]
          · exact le_rfl
      | arrive i =>
        dsimp [gstep]
        cases hpi : (g (t + d)).ph i with
        | idle => exact le_rfl
        | looked _ _ _ => exact le_rfl
        | moving y =>
          by_cases hia : i = a
          · subst hia; simp only [Function.update_self]
            have hpha := hst.2.2.2.2.2.2.2; rw [hpi] at hpha
            rcases hpha with ⟨_, haw_y⟩ | ⟨rfl, _⟩
            · exact (awayFrom_K0_dist haw_y).1
            · simp
          · simp [Function.update_of_ne (Ne.symm hia)]
  have hdoub : ∀ k : ℕ, ∃ t ≥ t₀, (2 : ℝ) ^ k * |p₀ a 0 - K0| ≤ |(g t).pos a 0 - K0| := by
    intro k
    induction k with
    | zero => exact ⟨t₀, le_rfl, by rw [pow_zero, one_mul]; exact (awayFrom_K0_dist hinv0.2.2.2.2.2.2.1).1⟩
    | succ k ih =>
      obtain ⟨t, ht, htk⟩ := ih
      obtain ⟨l, c, htl, hlc, _, hpha, heva⟩ := fresh_look_compute hrun a t
      have hsl := hR1 l (by omega)
      have hfar_l : |p₀ b 0 - K0| < |(g l).pos a 0 - K0| := lt_of_lt_of_le hfar0 (awayFrom_K0_dist hsl.2.2.2.2.2.2.1).1
      have hne0_l : (g l).pos a 0 ≠ (g l).pos b 0 := fun h => by rw [h, hsl.1] at hfar_l; exact lt_irrefl _ hfar_l
      have hbc_l : BothCand p₀ a b x (g l) := ⟨hsl.2.2.2.2.1, by rw [hsl.1]; exact hb1, hne0_l, hsl.2.2.2.2.2.1, hsl.2.1,
        fun j h1 h2 => ⟨(hsl.2.2.2.1 j h1 h2).1, (hsl.2.2.2.1 j h1 h2).2.1⟩⟩
      have hv := cand_view_r form F hF hcard hp₀ hab hx' hC₀ hL'_ne hK0 hbc_l (hax l a)
      rw [hsl.1] at hv
      have hnot_right : ∀ u, (g (c + 1)).ph a = .moving !₂[u, (x + x') / 2] → False := by
        intro u hmov
        obtain ⟨ta, hta, _, _, hpos_ta, _⟩ := moving_until_arrive hrun hmov
        have h1 := (hR1 (ta + 1) (by omega)).2.2.2.2.1
        rw [hpos_ta] at h1; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1; linarith
      have hnot_sym : (g (c + 1)).lt a ≠ symmetry := by
        rw [(hR1 (c + 1) (by omega)).2.2.2.2.2.1]; decide
      have hvda := vert_double_arith (r0 := (g l).pos a 0) (r'0 := p₀ b 0) (K0 := K0) (by rwa [← hsl.1]) hfar_l.le
      have hdest_vert : (g (c + 1)).ph a = .moving !₂[(g l).pos a 0 + (if (g l).pos a 0 < p₀ b 0 then (-1 : ℝ) else 1) * |(g l).pos a 0 - K0|, x] := by
        rw [target_after hrun hpha heva]; simp only [moveTo]; congr 1
        by_cases hsame : 0 ≤ ((g l).pos a 0 - K0) * (p₀ b 0 - K0)
        · rw [if_pos hsame, if_pos hfar_l] at hv
          by_cases hext : (∀ j, j ≠ a → (g l).pos a 0 < (g l).pos j 0) ∨ (∀ j, j ≠ a → (g l).pos j 0 < (g l).pos a 0)
          · rw [if_pos hext] at hv
            exfalso; exact hnot_right ((g l).pos a 0) (by rw [target_after hrun hpha heva]; simp only [moveTo, hv.2])
          · rw [if_neg hext] at hv; exact hv.2
        · rw [if_neg hsame, if_neg (not_lt_of_gt hfar_l)] at hv
          have hnot_same0 : (p₀ a 0 - K0) * (p₀ b 0 - K0) < 0 := lt_of_not_ge (fun h => hsame ((hsame_iff _ hsl.2.2.2.2.2.2.1).2 h))
          have hH_eq := hcase.resolve_left (not_le_of_gt hnot_same0)
          rw [← hdir_eq _ hsl.2.2.2.2.2.2.1] at hH_eq
          by_cases hfe : (∀ j, j ≠ a → SeesOpaque (g l).pos a j) ∧
              ((∀ j, j ≠ a → (g l).pos a 0 < (g l).pos j 0) ∨ (∀ j, j ≠ a → (g l).pos j 0 < (g l).pos a 0))
          · rw [if_pos hfe, if_pos hH_eq] at hv
            by_cases hexK : ∃ j, j ≠ a ∧ j ≠ b ∧ p₀ j 0 = K0
            · rw [if_pos hexK] at hv
              exfalso; exact hnot_sym (by rw [light_after hrun hpha heva]; exact hv.1)
            · rw [if_neg hexK] at hv
              exfalso; exact hnot_right ((g l).pos a 0) (by rw [target_after hrun hpha heva]; simp only [moveTo, hv.2])
          · rw [if_neg hfe] at hv; exact hv.2
      obtain ⟨ta, hta, _, _, hpos_ta, _⟩ := moving_until_arrive hrun hdest_vert
      refine ⟨ta + 1, by omega, ?_⟩
      rw [hpos_ta]; simp only [Matrix.cons_val_zero]
      have hd_l : (2 : ℝ) ^ k * |p₀ a 0 - K0| ≤ |(g l).pos a 0 - K0| := le_trans htk (hd_mono t l ht htl)
      rw [hvda.2.1, pow_succ]; linarith
  obtain ⟨M, hM, hM0, hM1⟩ := exists_fullView_bound p₀ a b x K0 (fun j h1 h2 => lt_of_lt_of_le hx' (hC₀ j h1 h2))
  have hd0_pos : 0 < |p₀ a 0 - K0| := abs_pos.2 (sub_ne_zero.2 ha0_ne)
  obtain ⟨k, hk⟩ := exists_nat_gt (M / |p₀ a 0 - K0|)
  obtain ⟨tM, htM, hM_le⟩ := hdoub k
  have hk_pow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
  have hgt_M : M < |(g tM).pos a 0 - K0| := by
    have : M < (k : ℝ) * |p₀ a 0 - K0| := (div_lt_iff₀ hd0_pos).1 hk
    nlinarith
  obtain ⟨l, c, htl, hlc, _, hpha, heva⟩ := fresh_look_compute hrun a tM
  have hsl := hR1 l (by omega)
  have hM_l : M < |(g l).pos a 0 - K0| := lt_of_lt_of_le hgt_M (hd_mono tM l htM htl)
  have hfar_l : |p₀ b 0 - K0| < |(g l).pos a 0 - K0| := lt_of_lt_of_le hfar0 (awayFrom_K0_dist hsl.2.2.2.2.2.2.1).1
  have hne0_l : (g l).pos a 0 ≠ (g l).pos b 0 := fun h => by rw [h, hsl.1] at hfar_l; exact lt_irrefl _ hfar_l
  have hbc_l : BothCand p₀ a b x (g l) := ⟨hsl.2.2.2.2.1, by rw [hsl.1]; exact hb1, hne0_l, hsl.2.2.2.2.2.1, hsl.2.1,
    fun j h1 h2 => ⟨(hsl.2.2.2.1 j h1 h2).1, (hsl.2.2.2.1 j h1 h2).2.1⟩⟩
  have hext_l : (∀ j, j ≠ a → (g l).pos a 0 < (g l).pos j 0) ∨ (∀ j, j ≠ a → (g l).pos j 0 < (g l).pos a 0) := by
    have hlt_all : ∀ j, j ≠ a → |(g l).pos j 0 - K0| < |(g l).pos a 0 - K0| := by
      intro j hja
      by_cases hjb : j = b; · subst hjb; rw [hsl.1]; exact hfar_l
      rw [(hsl.2.2.2.1 j hja hjb).1]; exact lt_trans (hM0 j hja hjb) hM_l
    rcases le_or_gt K0 ((g l).pos a 0) with hge | hlt
    · right; intro j hja
      have := lt_of_le_of_lt (le_abs_self _) (hlt_all j hja)
      rw [abs_of_nonneg (sub_nonneg.2 hge)] at this; linarith
    · left; intro j hja
      have := lt_of_le_of_lt (neg_le_abs _) (hlt_all j hja)
      rw [abs_of_neg (sub_neg.2 hlt)] at this; linarith
  have hfull_l : ∀ j, j ≠ a → SeesOpaque (g l).pos a j := by
    intro j hja m hma hmj hmem
    by_cases hjb : j = b
    · subst hjb; obtain ⟨β, hβ0, hβ1, hcoord⟩ := openSeg_coord hmem
      have hc1 := hcoord 1; rw [hsl.2.2.2.2.1, hsl.1, hb1, (hsl.2.2.2.1 m hma hmj).1] at hc1
      linarith [hC₀ m hma hmj]
    · by_cases hmb : m = b
      · subst hmb; obtain ⟨β, hβ0, hβ1, hcoord⟩ := openSeg_coord hmem
        have hc1 := hcoord 1; rw [hsl.2.2.2.2.1, hsl.1, hb1, (hsl.2.2.2.1 j hja hjb).1] at hc1
        nlinarith [hC₀ j hja hjb]
      · rw [(hsl.2.2.2.1 m hma hmb).1, (hsl.2.2.2.1 j hja hjb).1] at hmem
        exact hM1 ((g l).pos a) hsl.2.2.2.2.1 hM_l j hja hjb m hma hmb hmj hmem
  have hv := cand_view_r form F hF hcard hp₀ hab hx' hC₀ hL'_ne hK0 hbc_l (hax l a)
  rw [hsl.1] at hv
  have hnot_right : ∀ u, (g (c + 1)).ph a = .moving !₂[u, (x + x') / 2] → False := by
    intro u hmov
    obtain ⟨ta, hta, _, _, hpos_ta, _⟩ := moving_until_arrive hrun hmov
    have h1 := (hR1 (ta + 1) (by omega)).2.2.2.2.1
    rw [hpos_ta] at h1; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1; linarith
  have hnot_sym : (g (c + 1)).lt a ≠ symmetry := by
    rw [(hR1 (c + 1) (by omega)).2.2.2.2.2.1]; decide
  by_cases hsame : 0 ≤ ((g l).pos a 0 - K0) * (p₀ b 0 - K0)
  · rw [if_pos hsame, if_pos hfar_l, if_pos hext_l] at hv
    exact hnot_right ((g l).pos a 0) (by rw [target_after hrun hpha heva]; simp only [moveTo, hv.2])
  · rw [if_neg hsame, if_neg (not_lt_of_gt hfar_l), if_pos ⟨hfull_l, hext_l⟩] at hv
    have hnot_same0 : (p₀ a 0 - K0) * (p₀ b 0 - K0) < 0 := lt_of_not_ge (fun h => hsame ((hsame_iff _ hsl.2.2.2.2.2.2.1).2 h))
    have hH_eq := hcase.resolve_left (not_le_of_gt hnot_same0)
    rw [← hdir_eq _ hsl.2.2.2.2.2.2.1] at hH_eq
    rw [if_pos hH_eq] at hv
    by_cases hexK : ∃ j, j ≠ a ∧ j ≠ b ∧ p₀ j 0 = K0
    · rw [if_pos hexK] at hv
      exact hnot_sym (by rw [light_after hrun hpha heva]; exact hv.1)
    · rw [if_neg hexK] at hv
      exact hnot_right ((g l).pos a 0) (by rw [target_after hrun hpha heva]; simp only [moveTo, hv.2])

/-! #### Regime 2: Opposite open half-planes and `finsetLexLt H_a H_b` (`a` winner `w`, `b` loser `r`) -/

open Classical in
noncomputable def PhaseTwo.Reg2PhA {n : ℕ} (rule : Rule n) (p₀ : Config n) (a b : Fin n)
    (x x' K0 : ℝ) (g : GS n (Fin 6)) : Prop :=
  match g.ph a with
  | .idle => True
  | .moving y =>
      (y 1 = x ∧ AwayFrom K0 (g.pos a 0) (y 0)) ∨
      (y 0 = g.pos a 0 ∧ y 1 < x ∧ LeftSafe p₀ a b x x' y (g.pos b))
  | .looked Fr _ cf =>
      let out := rule (oview .unlimited (opaqueSight n) Fr cf a)
      out.1 = candidate ∧
        (((Fr.toGlobal out.2) 1 = x ∧ AwayFrom K0 (g.pos a 0) ((Fr.toGlobal out.2) 0)) ∨
         ((Fr.toGlobal out.2) 0 = g.pos a 0 ∧ (Fr.toGlobal out.2) 1 < x ∧
           LeftSafe p₀ a b x x' (Fr.toGlobal out.2) (g.pos b)))

open Classical in
noncomputable def PhaseTwo.Reg2PhB {n : ℕ} (rule : Rule n) (p₀ : Config n) (a b : Fin n)
    (x x' K0 : ℝ) (g : GS n (Fin 6)) : Prop :=
  match g.ph b with
  | .idle => True
  | .moving y =>
      (y 1 = x ∧ AwayFrom K0 (g.pos b 0) (y 0)) ∨
      (y = !₂[g.pos b 0, (x + x') / 2] ∧ ExtremeR p₀ a b (g.pos a) (g.pos b))
  | .looked Fr _ cf =>
      let out := rule (oview .unlimited (opaqueSight n) Fr cf b)
      out.1 = candidate ∧
        (((Fr.toGlobal out.2) 1 = x ∧ AwayFrom K0 (g.pos b 0) ((Fr.toGlobal out.2) 0)) ∨
         (Fr.toGlobal out.2 = !₂[g.pos b 0, (x + x') / 2] ∧ ExtremeR p₀ a b (g.pos a) (g.pos b)))

open Classical in
noncomputable def PhaseTwo.Reg2Inv {n : ℕ} (rule : Rule n) (p₀ : Config n) (a b : Fin n)
    (x x' K0 : ℝ) (g : GS n (Fin 6)) : Prop :=
  (∀ j, j ≠ a → j ≠ b → g.pos j = p₀ j ∧ g.lt j = off ∧ NoopPh rule g j) ∧
  g.pos a 1 = x ∧ g.pos b 1 = x ∧ g.lt a = candidate ∧ g.lt b = candidate ∧
  AwayFrom K0 (p₀ a 0) (g.pos a 0) ∧ AwayFrom K0 (p₀ b 0) (g.pos b 0) ∧
  Reg2PhA rule p₀ a b x x' K0 g ∧ Reg2PhB rule p₀ a b x x' K0 g

open Classical in
theorem PhaseTwo.awayFrom_opp_to_other {K0 u v v' : ℝ} (hopp : (u - K0) * (v - K0) < 0)
    (h : AwayFrom K0 v v') : AwayFrom u v v' := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl
  · have hu : u < K0 := by nlinarith
    exact Or.inl ⟨by linarith, h2⟩
  · have hu : K0 < u := by nlinarith
    exact Or.inr (Or.inl ⟨by linarith, h2⟩)
  · exact Or.inr (Or.inr rfl)

open Classical in
theorem PhaseTwo.hopp_of_awayFrom {K0 ua ub pa0 pb0 : ℝ}
    (hopp0 : (ua - K0) * (ub - K0) < 0)
    (hawa : AwayFrom K0 ua pa0) (hawb : AwayFrom K0 ub pb0) :
    (pa0 - K0) * (pb0 - K0) < 0 ∧ pa0 ≠ pb0 ∧
    (if pa0 < pb0 then (-1 : ℝ) else 1) = (if ua < ub then (-1 : ℝ) else 1) ∧
    (if pb0 < pa0 then (-1 : ℝ) else 1) = -(if ua < ub then (-1 : ℝ) else 1) := by
  have ha0_ne : ua ≠ K0 := fun h => by rw [h, sub_self, zero_mul] at hopp0; exact lt_irrefl _ hopp0
  have hb0_ne : ub ≠ K0 := fun h => by rw [h, sub_self, mul_zero] at hopp0; exact lt_irrefl _ hopp0
  have hsa := (awayFrom_K0_dist hawa).2 ha0_ne
  have hsb := (awayFrom_K0_dist hawb).2 hb0_ne
  have hopp : (pa0 - K0) * (pb0 - K0) < 0 := by
    have h1 : (pa0 - K0) * (ua - K0) * ((pb0 - K0) * (ub - K0)) > 0 := mul_pos hsa hsb
    have h2 : (pa0 - K0) * (ua - K0) * ((pb0 - K0) * (ub - K0)) =
        ((pa0 - K0) * (pb0 - K0)) * ((ua - K0) * (ub - K0)) := by ring
    rw [h2] at h1; nlinarith
  have hne : pa0 ≠ pb0 := fun h => by rw [h] at hopp; nlinarith [sq_nonneg (pb0 - K0)]
  refine ⟨hopp, hne, ?_, ?_⟩
  · by_cases hlt : ua < ub
    · rw [if_pos hlt, if_pos]
      have ha_lt : ua < K0 := by nlinarith
      have hb_gt : K0 < ub := by nlinarith
      have : pa0 < K0 := by nlinarith
      have : K0 < pb0 := by nlinarith
      linarith
    · rw [if_neg hlt, if_neg]
      have ha_gt : K0 < ua := by nlinarith
      have hb_lt : ub < K0 := by nlinarith
      have : K0 < pa0 := by nlinarith
      have : pb0 < K0 := by nlinarith
      linarith
  · by_cases hlt : ua < ub
    · have hnot : ¬ (pb0 < pa0) := by
        have ha_lt : ua < K0 := by nlinarith
        have hb_gt : K0 < ub := by nlinarith
        have : pa0 < K0 := by nlinarith
        have : K0 < pb0 := by nlinarith
        linarith
      rw [if_pos hlt, if_neg hnot]; ring
    · have hlt' : pb0 < pa0 := by
        have ha_gt : K0 < ua := by nlinarith
        have hb_lt : ub < K0 := by nlinarith
        have : K0 < pa0 := by nlinarith
        have : pb0 < K0 := by nlinarith
        linarith
      rw [if_neg hlt, if_pos hlt']

open Classical in
theorem PhaseTwo.reg2_to_PhW {n : ℕ} {rule : Rule n} {p₀ : Config n} {a b : Fin n} {x x' K0 : ℝ}
    {st st' : GS n (Fin 6)} (hla : st.lt a = candidate) (ha1s : st.pos a 1 = x)
    (hpa_pos : st'.pos a = st.pos a) (hpa_ph : st'.ph a = st.ph a)
    (hpa : Reg2PhA rule p₀ a b x x' K0 st') (hsp : SafePair p₀ a b x x' (st.pos a) (st.pos b))
    (hopp : (st.pos a 0 - K0) * (st.pos b 0 - K0) < 0) (hext : ExtremeR p₀ a b (st.pos a) (st.pos b)) :
    PhW rule p₀ a b x x' st := by
  unfold PhW
  cases hph : st.ph a with
  | idle => trivial
  | moving y =>
    rw [Reg2PhA, hpa_ph, hph, hpa_pos] at hpa
    refine ⟨fun h => absurd (hla.symm.trans h) (by decide), ?_⟩
    rcases hpa with ⟨hy1, hawy⟩ | ⟨hy0, hy1, _⟩
    · exact Or.inr (Or.inr ⟨hy1.trans ha1s.symm, ha1s, awayFrom_opp_to_other (by rw [mul_comm]; exact hopp) hawy, hext⟩)
    · exact Or.inr (Or.inl ⟨hy0, by linarith, ⟨by linarith [hsp.2.2.1], hy1.le, hsp.2.2.1, hsp.2.2.2.1,
        Or.inl (by rcases hext with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inl ⟨h1, by rw [hy0]; exact h2⟩; exact Or.inr ⟨h1, by rw [hy0]; exact h2⟩])⟩⟩)
  | looked Fr τ cf =>
    rw [Reg2PhA, hpa_ph, hph, hpa_pos] at hpa
    right; refine ⟨hla, hpa.1, ?_⟩
    rcases hpa.2 with ⟨hy1, hawy⟩ | ⟨hy0, hy1, _⟩
    · exact Or.inr (Or.inr ⟨hy1.trans ha1s.symm, ha1s, awayFrom_opp_to_other (by rw [mul_comm]; exact hopp) hawy, hext⟩)
    · exact Or.inr (Or.inl ⟨hy0, by linarith, ⟨by linarith [hsp.2.2.1], hy1.le, hsp.2.2.1, hsp.2.2.2.1,
        Or.inl (by rcases hext with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inl ⟨h1, by rw [hy0]; exact h2⟩; exact Or.inr ⟨h1, by rw [hy0]; exact h2⟩])⟩⟩)

open Classical in
theorem PhaseTwo.reg2_to_PhR {n : ℕ} {rule : Rule n} {p₀ : Config n} {a b : Fin n} {x x' K0 : ℝ}
    (hx' : x < x')
    {st : GS n (Fin 6)} (hlb : st.lt b = candidate) (hb1s : st.pos b 1 = x)
    (hpb : Reg2PhB rule p₀ a b x x' K0 st) (hopp : (st.pos a 0 - K0) * (st.pos b 0 - K0) < 0) :
    PhR rule p₀ a b x x' st := by
  unfold PhR
  cases hph : st.ph b with
  | idle => trivial
  | moving y =>
    rw [Reg2PhB, hph] at hpb
    refine ⟨fun h => absurd (hlb.symm.trans h) (by decide), ?_⟩
    rcases hpb with ⟨hy1, hawy⟩ | ⟨rfl, hext⟩
    · exact Or.inr (Or.inr ⟨hy1.trans hb1s.symm, hb1s, awayFrom_opp_to_other hopp hawy⟩)
    · exact Or.inr (Or.inl ⟨by simp, by simp [hb1s]; linarith, by simp, hext⟩)
  | looked Fr τ cf =>
    rw [Reg2PhB, hph] at hpb
    right; refine ⟨hlb, hpb.1, ?_⟩
    rcases hpb.2 with ⟨hy1, hawy⟩ | ⟨hy_eq, hext⟩
    · exact Or.inr (Or.inr ⟨hy1.trans hb1s.symm, hb1s, awayFrom_opp_to_other hopp hawy⟩)
    · exact Or.inr (Or.inl ⟨by rw [hy_eq]; simp, by rw [hy_eq]; simp [hb1s]; linarith, by rw [hy_eq]; simp, hext⟩)

open Classical in
theorem PhaseTwo.step_reg2Inv {n : ℕ} (form : PatternRule) (F : Multiset P)
    (hF : 2 < F.card) (hcard : F.card = n)
    {g : ℕ → GS n (Fin 6)} {fr : ℕ → Fin n → Frame} {tr : ℕ → Fin n → ℝ} {ev : ℕ → Ev n P}
    (hrun : OpaqueRun (runRule phaseTwoRule form F) g fr tr ev) (hax : OneAxis fr)
    {p₀ : Config n} {a b : Fin n} {x x' K0 : ℝ}
    (hp₀ : Function.Injective p₀) (hab : a ≠ b) (hx' : x < x')
    (hC₀ : ∀ j, j ≠ a → j ≠ b → x' ≤ p₀ j 1)
    (hL'_ne : ∃ u, u ≠ a ∧ u ≠ b ∧ p₀ u 1 = x')
    (hK0 : K0 = (∑ j ∈ Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x'), p₀ j 0) /
      ((Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x')).card : ℝ))
    (hopp0 : (p₀ a 0 - K0) * (p₀ b 0 - K0) < 0)
    (hlex : finsetLexLt
      (halfNormSet (((Finset.univ.erase a).erase b).image p₀) x x' K0 (if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1))
      (halfNormSet (((Finset.univ.erase a).erase b).image p₀) x x' K0 (-(if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1))))
    {t₀ s : ℕ} (hs : t₀ ≤ s)
    (hno : ¬ ∃ t ≥ t₀, Leader (g t) ∧ PendingNoops (runRule phaseTwoRule form F) (g t))
    (hst : Reg2Inv (runRule phaseTwoRule form F) p₀ a b x x' K0 (g s)) :
    Reg2Inv (runRule phaseTwoRule form F) p₀ a b x x' K0 (g (s + 1)) := by
  have hba_ne : b ≠ a := Ne.symm hab
  have hC₀_ba : ∀ j, j ≠ b → j ≠ a → x' ≤ p₀ j 1 := fun j h1 h2 => hC₀ j h2 h1
  have hL'_ba : ∃ u, u ≠ b ∧ u ≠ a ∧ p₀ u 1 = x' := by obtain ⟨u, h1, h2, h3⟩ := hL'_ne; exact ⟨u, h2, h1, h3⟩
  have hK0_ba : K0 = (∑ j ∈ Finset.univ.filter (fun j => j ≠ b ∧ j ≠ a ∧ p₀ j 1 = x'), p₀ j 0) /
      ((Finset.univ.filter (fun j => j ≠ b ∧ j ≠ a ∧ p₀ j 1 = x')).card : ℝ) := by
    have hfilt : Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x') =
        Finset.univ.filter (fun j => j ≠ b ∧ j ≠ a ∧ p₀ j 1 = x') := by
      ext j; simp [and_left_comm, and_comm]
    rw [hK0, hfilt]
  have herase_comm : ((Finset.univ.erase b).erase a : Finset (Fin n)) = (Finset.univ.erase a).erase b := by
    ext j; simp [and_comm]
  have hH_ne : halfNormSet (((Finset.univ.erase a).erase b).image p₀) x x' K0 (if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1) ≠
      halfNormSet (((Finset.univ.erase a).erase b).image p₀) x x' K0 (-(if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1)) := by
    intro h; rw [h] at hlex; exact finsetLexLt_asymm hlex hlex
  obtain ⟨hC, ha1s, hb1s, hlas, hlbs, hawa, hawb, hpha, hphb⟩ := hst
  have hst0 : Reg2Inv (runRule phaseTwoRule form F) p₀ a b x x' K0 (g s) :=
    ⟨hC, ha1s, hb1s, hlas, hlbs, hawa, hawb, hpha, hphb⟩
  obtain ⟨hopp, hne0, hdir_a, hdir_b⟩ := hopp_of_awayFrom hopp0 hawa hawb
  have hbc_a : BothCand p₀ a b x (g s) := ⟨ha1s, hb1s, hne0, hlas, hlbs, fun j h1 h2 => ⟨(hC j h1 h2).1, (hC j h1 h2).2.1⟩⟩
  have hbc_b : BothCand p₀ b a x (g s) := ⟨hb1s, ha1s, hne0.symm, hlbs, hlas, fun j h1 h2 => ⟨(hC j h2 h1).1, (hC j h2 h1).2.1⟩⟩
  rw [hrun.step s]
  cases he : ev s with
  | idle => exact hst0
  | look i =>
    dsimp [gstep]
    cases hpi : (g s).ph i with
    | looked _ _ _ => exact hst0
    | moving _ => exact hst0
    | idle =>
      by_cases hia : i = a
      · subst hia
        refine ⟨fun j h1 h2 => ⟨(hC j h1 h2).1, (hC j h1 h2).2.1, by simpa [NoopPh, Function.update_of_ne h1] using (hC j h1 h2).2.2⟩,
          ha1s, hb1s, hlas, hlbs, hawa, hawb, ?_, by simpa [Reg2PhB, Function.update_of_ne hba_ne] using hphb⟩
        simp only [Reg2PhA, Function.update_self]
        have hv := cand_view_r form F hF hcard hp₀ hab hx' hC₀ hL'_ne hK0 hbc_a (hax s i)
        rw [if_neg (not_le_of_gt hopp)] at hv
        by_cases hcl : |(g s).pos i 0 - K0| < |(g s).pos b 0 - K0|
        · rw [if_pos hcl] at hv
          exact ⟨hv.1, Or.inl ⟨by rw [hv.2]; exact ha1s, by rw [hv.2]; exact Or.inr (Or.inr rfl)⟩⟩
        · rw [if_neg hcl] at hv
          by_cases hfe : (∀ j, j ≠ i → SeesOpaque (g s).pos i j) ∧
              ((∀ j, j ≠ i → (g s).pos i 0 < (g s).pos j 0) ∨ (∀ j, j ≠ i → (g s).pos j 0 < (g s).pos i 0))
          · rw [if_pos hfe, hdir_a, if_neg hH_ne, if_pos hlex] at hv
            refine ⟨hv.1, Or.inr ⟨by rw [hv.2]; simp, by rw [hv.2]; simp; exact deltaGlob_pos p₀ i b hx' hne0, ?_⟩⟩
            rw [hv.2]
            have hpb_eq : (g s).pos b = !₂[(g s).pos b 0, x] := by ext m; fin_cases m <;> [rfl; exact hb1s]
            rw [hpb_eq]; exact deltaGlob_leftSafe p₀ i b hx' hne0
          · rw [if_neg hfe] at hv
            have hvda := vert_double_arith hne0 (le_of_not_gt hcl)
            exact ⟨hv.1, Or.inl ⟨by rw [hv.2]; simp, by rw [hv.2]; simp only [Matrix.cons_val_zero]; exact hvda.2.2.2⟩⟩
      · by_cases hib : i = b
        · subst hib
          refine ⟨fun j h1 h2 => ⟨(hC j h1 h2).1, (hC j h1 h2).2.1, by simpa [NoopPh, Function.update_of_ne h2] using (hC j h1 h2).2.2⟩,
            ha1s, hb1s, hlas, hlbs, hawa, hawb, by simpa [Reg2PhA, Function.update_of_ne hab] using hpha, ?_⟩
          simp only [Reg2PhB, Function.update_self]
          have hv := cand_view_r form F hF hcard hp₀ hba_ne hx' hC₀_ba hL'_ba hK0_ba hbc_b (hax s i)
          rw [if_neg (not_le_of_gt (by linarith))] at hv
          by_cases hcl : |(g s).pos i 0 - K0| < |(g s).pos a 0 - K0|
          · rw [if_pos hcl] at hv
            exact ⟨hv.1, Or.inl ⟨by rw [hv.2]; exact hb1s, by rw [hv.2]; exact Or.inr (Or.inr rfl)⟩⟩
          · rw [if_neg hcl] at hv
            by_cases hfe : (∀ j, j ≠ i → SeesOpaque (g s).pos i j) ∧
                ((∀ j, j ≠ i → (g s).pos i 0 < (g s).pos j 0) ∨ (∀ j, j ≠ i → (g s).pos j 0 < (g s).pos i 0))
            · rw [if_pos hfe, herase_comm, hdir_b, neg_neg, if_neg hH_ne.symm, if_neg (finsetLexLt_asymm hlex)] at hv
              refine ⟨hv.1, Or.inr ⟨hv.2, ?_⟩⟩
              rcases hfe.2 with h1 | h2
              · left; exact ⟨fun j hj1 hj2 => by rw [← (hC j hj1 hj2).1]; exact h1 j hj2, h1 a hab⟩
              · right; exact ⟨fun j hj1 hj2 => by rw [← (hC j hj1 hj2).1]; exact h2 j hj2, h2 a hab⟩
            · rw [if_neg hfe] at hv
              have hvda := vert_double_arith hne0.symm (le_of_not_gt hcl)
              exact ⟨hv.1, Or.inl ⟨by rw [hv.2]; simp, by rw [hv.2]; simp only [Matrix.cons_val_zero]; exact hvda.2.2.2⟩⟩
        · refine ⟨fun j h1 h2 => ?_, ha1s, hb1s, hlas, hlbs, hawa, hawb,
            by simpa [Reg2PhA, Function.update_of_ne (Ne.symm hia)] using hpha,
            by simpa [Reg2PhB, Function.update_of_ne (Ne.symm hib)] using hphb⟩
          by_cases hji : j = i
          · subst hji
            refine ⟨(hC j h1 h2).1, (hC j h1 h2).2.1, ?_⟩
            simp only [NoopPh, Function.update_self, (hC j h1 h2).1, (hC j h1 h2).2.1]
            rw [cand_view_C0 form F hF hp₀ hx' hC₀ hbc_a (hax s j) h1 h2]
            exact ⟨rfl, (fr s j).toGlobal_toLocal _⟩
          · exact ⟨(hC j h1 h2).1, (hC j h1 h2).2.1, by simpa [NoopPh, Function.update_of_ne hji] using (hC j h1 h2).2.2⟩
  | compute i =>
    dsimp [gstep]
    cases hpi : (g s).ph i with
    | idle => exact hst0
    | moving _ => exact hst0
    | looked Fr τ cf =>
      by_cases hia : i = a
      · subst hia; rw [Reg2PhA, hpi] at hpha
        refine ⟨fun j h1 h2 => ⟨(hC j h1 h2).1, by simp [Function.update_of_ne h1, (hC j h1 h2).2.1],
            by simpa [NoopPh, Function.update_of_ne h1] using (hC j h1 h2).2.2⟩,
          ha1s, hb1s, by simp [Function.update_self, hpha.1], by simp [Function.update_of_ne hba_ne, hlbs],
          hawa, hawb, by simp only [Reg2PhA, Function.update_self, moveTo]; exact hpha.2,
          by simpa [Reg2PhB, Function.update_of_ne hba_ne] using hphb⟩
      · by_cases hib : i = b
        · subst hib; rw [Reg2PhB, hpi] at hphb
          refine ⟨fun j h1 h2 => ⟨(hC j h1 h2).1, by simp [Function.update_of_ne h2, (hC j h1 h2).2.1],
              by simpa [NoopPh, Function.update_of_ne h2] using (hC j h1 h2).2.2⟩,
            ha1s, hb1s, by simp [Function.update_of_ne hab, hlas], by simp [Function.update_self, hphb.1],
            hawa, hawb, by simpa [Reg2PhA, Function.update_of_ne hab] using hpha,
            by simp only [Reg2PhB, Function.update_self, moveTo]; exact hphb.2⟩
        · have hig := hC i hia hib
          have hno_i : (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr cf i)).1 = off ∧
              Fr.toGlobal (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr cf i)).2 = p₀ i := by
            simpa [NoopPh, hpi, hig.1, hig.2.1] using hig.2.2
          refine ⟨fun j h1 h2 => ?_, ha1s, hb1s, by simp [Function.update_of_ne (Ne.symm hia), hlas],
            by simp [Function.update_of_ne (Ne.symm hib), hlbs], hawa, hawb,
            by simpa [Reg2PhA, Function.update_of_ne (Ne.symm hia)] using hpha,
            by simpa [Reg2PhB, Function.update_of_ne (Ne.symm hib)] using hphb⟩
          by_cases hji : j = i
          · subst hji; exact ⟨hig.1, by simp [Function.update_self, hno_i.1],
              by simp [NoopPh, Function.update_self, moveTo, hno_i.2, hig.1]⟩
          · exact ⟨(hC j h1 h2).1, by simp [Function.update_of_ne hji, (hC j h1 h2).2.1],
              by simpa [NoopPh, Function.update_of_ne hji] using (hC j h1 h2).2.2⟩
  | progress i q =>
    dsimp [gstep]
    cases hpi : (g s).ph i with
    | idle => exact hst0
    | looked _ _ _ => exact hst0
    | moving y =>
      dsimp only; split_ifs with hq
      · by_cases hia : i = a
        · subst hia; rw [Reg2PhA, hpi] at hpha
          rcases hpha with ⟨hy1, hawy⟩ | ⟨hy0, hy1, hls⟩
          · obtain ⟨α, β, hα, hβ, hab', rfl⟩ := hq
            have hq1 : ((α • (g s).pos i + β • y) : P) 1 = x := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha1s, hy1]; rw [← add_mul, hab', one_mul]
            obtain ⟨haw1, haw2⟩ := awayFrom_seg hawy α β hα hβ hab'
              (by change ((α • (g s).pos i + β • y) : P) 0 = α * (g s).pos i 0 + β * y 0; simp)
            have haw_other : AwayFrom ((g s).pos b 0) ((g s).pos i 0) (((α • (g s).pos i + β • y) : P) 0) :=
              awayFrom_opp_to_other (by linarith) haw1
            refine ⟨fun j h1 h2 => ⟨by simp [Function.update_of_ne h1, (hC j h1 h2).1], (hC j h1 h2).2.1,
                by simpa [NoopPh, Function.update_of_ne h1] using (hC j h1 h2).2.2⟩,
              by simp only [Function.update_self, hq1], by simp [Function.update_of_ne hba_ne, hb1s],
              hlas, hlbs, by simp only [Function.update_self]; exact awayFrom_trans hawa haw1,
              by simp [Function.update_of_ne hba_ne, hawb],
              by simp only [Reg2PhA, hpi, Function.update_self]; exact Or.inl ⟨hy1, haw2⟩, ?_⟩
            simp only [Reg2PhB, Function.update_self, Function.update_of_ne hba_ne]
            cases hpb_eq : (g s).ph b with
            | idle => trivial
            | moving yb =>
              rw [Reg2PhB, hpb_eq] at hphb
              rcases hphb with h | ⟨rfl, hext⟩
              · exact Or.inl h
              · exact Or.inr ⟨rfl, extremeR_mono_w hext haw_other⟩
            | looked Fr' τ' cf' =>
              rw [Reg2PhB, hpb_eq] at hphb
              refine ⟨hphb.1, ?_⟩
              rcases hphb.2 with h | ⟨h1, hext⟩
              · exact Or.inl h
              · exact Or.inr ⟨h1, extremeR_mono_w hext haw_other⟩
          · obtain ⟨α, β, hα, hβ, hab', rfl⟩ := hq
            have hq0 : ((α • (g s).pos i + β • y) : P) 0 = (g s).pos i 0 := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hy0]; rw [← add_mul, hab', one_mul]
            have hq1_le : ((α • (g s).pos i + β • y) : P) 1 ≤ x := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha1s]
              have : α * x + β * x = x := by rw [← add_mul, hab', one_mul]
              nlinarith
            have hq1_ge : y 1 ≤ ((α • (g s).pos i + β • y) : P) 1 := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha1s]
              have : α * y 1 + β * y 1 = y 1 := by rw [← add_mul, hab', one_mul]
              nlinarith
            rcases eq_or_lt_of_le hq1_le with hq1_eq | hq1_lt
            · have hq_eq : (α • (g s).pos i + β • y : P) = (g s).pos i := by
                ext m; fin_cases m <;> [exact hq0; exact hq1_eq.trans ha1s.symm]
              have hupd : Function.update (g s).pos i (α • (g s).pos i + β • y) = (g s).pos := by
                rw [hq_eq]; exact Function.update_eq_self _ _
              simp only [hupd]; exact hst0
            · exfalso; apply hno
              have hls_q : LeftSafe p₀ i b x x' (α • (g s).pos i + β • y) ((g s).pos b) := by
                refine ⟨hb1s, hq1_lt, by rw [hq0]; exact hne0, fun j h1 h2 hj1 hbet => ?_⟩
                rw [hq0] at hbet ⊢
                have hb := hls.2.2.2 j h1 h2 hj1 (by rw [hy0]; exact hbet)
                rw [hy0] at hb
                have hnn : 0 ≤ |p₀ j 0 - (g s).pos b 0| := abs_nonneg _
                nlinarith
              have hres : ResetInv (runRule phaseTwoRule form F) p₀ i b x x' (g (s + 1)) := by
                rw [hrun.step s, he]; dsimp [gstep]; rw [hpi]; dsimp only
                rw [if_pos ⟨α, β, hα, hβ, hab', rfl⟩]
                refine ⟨⟨by simp only [Function.update_self, Function.update_of_ne hba_ne, hb1s]; exact hq1_lt,
                  by simp only [Function.update_self]; exact hq1_lt.le,
                  by simp [Function.update_of_ne hba_ne, hb1s],
                  by simp [Function.update_of_ne hba_ne, hb1s]; linarith,
                  Or.inr (by simp only [Function.update_self, Function.update_of_ne hba_ne]; exact hls_q)⟩,
                  fun j h1 h2 => ⟨by simp [Function.update_of_ne h1, (hC j h1 h2).1], (hC j h1 h2).2.1,
                    by simpa [NoopPh, Function.update_of_ne h1] using (hC j h1 h2).2.2⟩,
                  Or.inl hlas, Or.inl hlbs, fun h => absurd (hlbs.symm.trans h) (by decide), ?_, ?_⟩
                · simp only [PhW, hpi, Function.update_self, Function.update_of_ne hba_ne]
                  exact ⟨fun h => absurd (hlas.symm.trans h) (by decide),
                    Or.inr (Or.inl ⟨hy0.trans hq0.symm, hq1_ge, ⟨by linarith, hy1.le, hb1s.ge, by linarith, Or.inr hls⟩⟩)⟩
                · refine reg2_to_PhR hx' hlbs (by simp [Function.update_of_ne hba_ne, hb1s]) ?_
                    (by simp only [Function.update_self, Function.update_of_ne hba_ne, hq0]; exact hopp)
                  simp only [Reg2PhB, Function.update_self, Function.update_of_ne hba_ne]
                  cases hpb_eq : (g s).ph b with
                  | idle => trivial
                  | moving yb =>
                    rw [Reg2PhB, hpb_eq] at hphb
                    rcases hphb with h | ⟨rfl, hext⟩
                    · exact Or.inl h
                    · exact Or.inr ⟨rfl, by rcases hext with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inl ⟨h1, by rw [hq0]; exact h2⟩; exact Or.inr ⟨h1, by rw [hq0]; exact h2⟩]⟩
                  | looked Fr' τ' cf' =>
                    rw [Reg2PhB, hpb_eq] at hphb; refine ⟨hphb.1, ?_⟩
                    rcases hphb.2 with h | ⟨h1, hext⟩
                    · exact Or.inl h
                    · exact Or.inr ⟨h1, by rcases hext with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> [exact Or.inl ⟨a1, by rw [hq0]; exact a2⟩; exact Or.inr ⟨a1, by rw [hq0]; exact a2⟩]⟩
              obtain ⟨t', ht', hl, hn⟩ := stageA_to_leader phaseTwoRule form F hF hcard hrun hax hp₀ hx' hC₀ hL'_ne hres
              exact ⟨t', by omega, hl, hn⟩
        · by_cases hib : i = b
          · subst hib; rw [Reg2PhB, hpi] at hphb
            rcases hphb with ⟨hy1, hawy⟩ | ⟨rfl, hext_b⟩
            · obtain ⟨α, β, hα, hβ, hab', rfl⟩ := hq
              have hq1 : ((α • (g s).pos i + β • y) : P) 1 = x := by
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb1s, hy1]; rw [← add_mul, hab', one_mul]
              obtain ⟨haw1, haw2⟩ := awayFrom_seg hawy α β hα hβ hab'
                (by change ((α • (g s).pos i + β • y) : P) 0 = α * (g s).pos i 0 + β * y 0; simp)
              have haw_other : AwayFrom ((g s).pos a 0) ((g s).pos i 0) (((α • (g s).pos i + β • y) : P) 0) :=
                awayFrom_opp_to_other hopp haw1
              refine ⟨fun j h1 h2 => ⟨by simp [Function.update_of_ne h2, (hC j h1 h2).1], (hC j h1 h2).2.1,
                  by simpa [NoopPh, Function.update_of_ne h2] using (hC j h1 h2).2.2⟩,
                by simp [Function.update_of_ne hab, ha1s], by simp only [Function.update_self, hq1],
                hlas, hlbs, by simp [Function.update_of_ne hab, hawa],
                by simp only [Function.update_self]; exact awayFrom_trans hawb haw1, ?_,
                by simp only [Reg2PhB, hpi, Function.update_self]; exact Or.inl ⟨hy1, haw2⟩⟩
              simp only [Reg2PhA, Function.update_self, Function.update_of_ne hab]
              cases hpa_eq : (g s).ph a with
              | idle => trivial
              | moving ya =>
                rw [Reg2PhA, hpa_eq] at hpha
                rcases hpha with h | ⟨hy0, hy1', hls⟩
                · exact Or.inl h
                · exact Or.inr ⟨hy0, hy1', leftSafe_mono_r hx' hls hq1 (by rw [hy0]; exact haw_other)⟩
              | looked Fr' τ' cf' =>
                rw [Reg2PhA, hpa_eq] at hpha; refine ⟨hpha.1, ?_⟩
                rcases hpha.2 with h | ⟨hy0, hy1', hls⟩
                · exact Or.inl h
                · exact Or.inr ⟨hy0, hy1', leftSafe_mono_r hx' hls hq1 (by rw [hy0]; exact haw_other)⟩
            · obtain ⟨α, β, hα, hβ, hab', rfl⟩ := hq
              have hq0 : ((α • (g s).pos i + β • !₂[(g s).pos i 0, (x + x') / 2]) : P) 0 = (g s).pos i 0 := by
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; rw [← add_mul, hab', one_mul]
              have hq1_ge : x ≤ ((α • (g s).pos i + β • !₂[(g s).pos i 0, (x + x') / 2]) : P) 1 := by
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb1s, Matrix.cons_val_one, Matrix.cons_val_fin_one]
                have : α * x + β * x = x := by rw [← add_mul, hab', one_mul]
                nlinarith
              have hq1_le : ((α • (g s).pos i + β • !₂[(g s).pos i 0, (x + x') / 2]) : P) 1 ≤ (x + x') / 2 := by
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb1s, Matrix.cons_val_one, Matrix.cons_val_fin_one]
                have : α * ((x + x') / 2) + β * ((x + x') / 2) = (x + x') / 2 := by rw [← add_mul, hab', one_mul]
                nlinarith
              rcases eq_or_lt_of_le hq1_ge with hq1_eq | hq1_gt
              · have hq_eq : (α • (g s).pos i + β • !₂[(g s).pos i 0, (x + x') / 2] : P) = (g s).pos i := by
                  ext m; fin_cases m <;> [exact hq0; exact hq1_eq.symm.trans hb1s.symm]
                have hupd : Function.update (g s).pos i (α • (g s).pos i + β • !₂[(g s).pos i 0, (x + x') / 2]) = (g s).pos := by
                  rw [hq_eq]; exact Function.update_eq_self _ _
                simp only [hupd]; exact hst0
              · exfalso; apply hno
                have hext_q : ExtremeR p₀ a i ((g s).pos a) (α • (g s).pos i + β • !₂[(g s).pos i 0, (x + x') / 2]) := by
                  rcases hext_b with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · left; exact ⟨fun j hj1 hj2 => by rw [hq0]; exact h1 j hj1 hj2, by rw [hq0]; exact h2⟩
                  · right; exact ⟨fun j hj1 hj2 => by rw [hq0]; exact h1 j hj1 hj2, by rw [hq0]; exact h2⟩
                have hsp_q : SafePair p₀ a i x x' ((g s).pos a) (α • (g s).pos i + β • !₂[(g s).pos i 0, (x + x') / 2]) :=
                  ⟨by rw [ha1s]; exact hq1_gt, ha1s.le, hq1_ge, hq1_le, Or.inl hext_q⟩
                have hres : ResetInv (runRule phaseTwoRule form F) p₀ a i x x' (g (s + 1)) := by
                  rw [hrun.step s, he]; dsimp [gstep]; rw [hpi]; dsimp only
                  rw [if_pos ⟨α, β, hα, hβ, hab', rfl⟩]
                  refine ⟨by simpa [Function.update_self, Function.update_of_ne hab] using hsp_q,
                    fun j h1 h2 => ⟨by simp [Function.update_of_ne h2, (hC j h1 h2).1], (hC j h1 h2).2.1,
                      by simpa [NoopPh, Function.update_of_ne h2] using (hC j h1 h2).2.2⟩,
                    Or.inl hlas, Or.inl hlbs, fun h => absurd (hlbs.symm.trans h) (by decide), ?_, ?_⟩
                  · exact reg2_to_PhW (st' := g s) hlas (by simp [Function.update_of_ne hab, ha1s])
                      (by simp [Function.update_of_ne hab]) rfl hpha
                      (by simpa [Function.update_self, Function.update_of_ne hab] using hsp_q)
                      (by simp only [Function.update_self, Function.update_of_ne hab, hq0]; exact hopp)
                      (by simpa [Function.update_self, Function.update_of_ne hab] using hext_q)
                  · simp only [PhR, hpi, Function.update_self, Function.update_of_ne hab]
                    exact ⟨fun h => absurd (hlbs.symm.trans h) (by decide),
                      Or.inr (Or.inl ⟨by simp [hq0], by simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; exact hq1_le, by simp, hext_q⟩)⟩
                obtain ⟨t', ht', hl, hn⟩ := stageA_to_leader phaseTwoRule form F hF hcard hrun hax hp₀ hx' hC₀ hL'_ne hres
                exact ⟨t', by omega, hl, hn⟩
          · have hig := hC i hia hib
            have hy : y = p₀ i := by simpa [NoopPh, hpi, hig.1] using hig.2.2
            subst hy; rw [hig.1, segment_same, Set.mem_singleton_iff] at hq; subst hq
            have hupd : Function.update (g s).pos i (p₀ i) = (g s).pos := by rw [← hig.1]; exact Function.update_eq_self _ _
            simp only [hupd]; exact hst0
      · exact hst0
  | arrive i =>
    dsimp [gstep]
    cases hpi : (g s).ph i with
    | idle => exact hst0
    | looked _ _ _ => exact hst0
    | moving y =>
      by_cases hia : i = a
      · subst hia; rw [Reg2PhA, hpi] at hpha
        rcases hpha with ⟨hy1, hawy⟩ | ⟨hy0, hy1, hls⟩
        · have haw_other := awayFrom_opp_to_other (by rw [mul_comm]; exact hopp) hawy
          refine ⟨fun j h1 h2 => ⟨by simp [Function.update_of_ne h1, (hC j h1 h2).1], (hC j h1 h2).2.1,
              by simpa [NoopPh, Function.update_of_ne h1] using (hC j h1 h2).2.2⟩,
            by simp [Function.update_self, hy1], by simp [Function.update_of_ne hba_ne, hb1s],
            hlas, hlbs, by simp only [Function.update_self]; exact awayFrom_trans hawa hawy,
            by simp [Function.update_of_ne hba_ne, hawb], by simp [Reg2PhA, Function.update_self], ?_⟩
          simp only [Reg2PhB, Function.update_self, Function.update_of_ne hba_ne]
          cases hpb_eq : (g s).ph b with
          | idle => trivial
          | moving yb =>
            rw [Reg2PhB, hpb_eq] at hphb
            rcases hphb with h | ⟨rfl, hext⟩
            · exact Or.inl h
            · exact Or.inr ⟨rfl, extremeR_mono_w hext haw_other⟩
          | looked Fr' τ' cf' =>
            rw [Reg2PhB, hpb_eq] at hphb; refine ⟨hphb.1, ?_⟩
            rcases hphb.2 with h | ⟨h1, hext⟩
            · exact Or.inl h
            · exact Or.inr ⟨h1, extremeR_mono_w hext haw_other⟩
        · exfalso; apply hno
          have hres : ResetInv (runRule phaseTwoRule form F) p₀ i b x x' (g (s + 1)) := by
            rw [hrun.step s, he]; dsimp [gstep]; rw [hpi]
            refine ⟨⟨by simp [Function.update_self, Function.update_of_ne hba_ne, hb1s, hy1],
              by simp [Function.update_self, hy1.le],
              by simp [Function.update_of_ne hba_ne, hb1s],
              by simp [Function.update_of_ne hba_ne, hb1s]; linarith,
              Or.inr (by simp only [Function.update_self, Function.update_of_ne hba_ne]; exact hls)⟩,
              fun j h1 h2 => ⟨by simp [Function.update_of_ne h1, (hC j h1 h2).1], (hC j h1 h2).2.1,
                by simpa [NoopPh, Function.update_of_ne h1] using (hC j h1 h2).2.2⟩,
              Or.inl hlas, Or.inl hlbs, fun h => absurd (hlbs.symm.trans h) (by decide),
              by simp [PhW, Function.update_self], ?_⟩
            refine reg2_to_PhR hx' hlbs (by simp [Function.update_of_ne hba_ne, hb1s]) ?_
              (by simp only [Function.update_self, Function.update_of_ne hba_ne, hy0]; exact hopp)
            simp only [Reg2PhB, Function.update_self, Function.update_of_ne hba_ne]
            cases hpb_eq : (g s).ph b with
            | idle => trivial
            | moving yb =>
              rw [Reg2PhB, hpb_eq] at hphb
              rcases hphb with h | ⟨rfl, hext⟩
              · exact Or.inl h
              · exact Or.inr ⟨rfl, by rcases hext with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inl ⟨h1, by rw [hy0]; exact h2⟩; exact Or.inr ⟨h1, by rw [hy0]; exact h2⟩]⟩
            | looked Fr' τ' cf' =>
              rw [Reg2PhB, hpb_eq] at hphb; refine ⟨hphb.1, ?_⟩
              rcases hphb.2 with h | ⟨h1, hext⟩
              · exact Or.inl h
              · exact Or.inr ⟨h1, by rcases hext with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> [exact Or.inl ⟨a1, by rw [hy0]; exact a2⟩; exact Or.inr ⟨a1, by rw [hy0]; exact a2⟩]⟩
          obtain ⟨t', ht', hl, hn⟩ := stageA_to_leader phaseTwoRule form F hF hcard hrun hax hp₀ hx' hC₀ hL'_ne hres
          exact ⟨t', by omega, hl, hn⟩
      · by_cases hib : i = b
        · subst hib; rw [Reg2PhB, hpi] at hphb
          rcases hphb with ⟨hy1, hawy⟩ | ⟨rfl, hext_b⟩
          · have haw_other := awayFrom_opp_to_other hopp hawy
            refine ⟨fun j h1 h2 => ⟨by simp [Function.update_of_ne h2, (hC j h1 h2).1], (hC j h1 h2).2.1,
                by simpa [NoopPh, Function.update_of_ne h2] using (hC j h1 h2).2.2⟩,
              by simp [Function.update_of_ne hab, ha1s], by simp [Function.update_self, hy1],
              hlas, hlbs, by simp [Function.update_of_ne hab, hawa],
              by simp only [Function.update_self]; exact awayFrom_trans hawb hawy, ?_,
              by simp [Reg2PhB, Function.update_self]⟩
            simp only [Reg2PhA, Function.update_self, Function.update_of_ne hab]
            cases hpa_eq : (g s).ph a with
            | idle => trivial
            | moving ya =>
              rw [Reg2PhA, hpa_eq] at hpha
              rcases hpha with h | ⟨hy0, hy1', hls⟩
              · exact Or.inl h
              · exact Or.inr ⟨hy0, hy1', leftSafe_mono_r hx' hls hy1 (by rw [hy0]; exact haw_other)⟩
            | looked Fr' τ' cf' =>
              rw [Reg2PhA, hpa_eq] at hpha; refine ⟨hpha.1, ?_⟩
              rcases hpha.2 with h | ⟨hy0, hy1', hls⟩
              · exact Or.inl h
              · exact Or.inr ⟨hy0, hy1', leftSafe_mono_r hx' hls hy1 (by rw [hy0]; exact haw_other)⟩
          · exfalso; apply hno
            have hext_y : ExtremeR p₀ a i ((g s).pos a) !₂[(g s).pos i 0, (x + x') / 2] := by
              rcases hext_b with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · left; exact ⟨fun j hj1 hj2 => by simp [h1 j hj1 hj2], by simp [h2]⟩
              · right; exact ⟨fun j hj1 hj2 => by simp [h1 j hj1 hj2], by simp [h2]⟩
            have hsp_y : SafePair p₀ a i x x' ((g s).pos a) !₂[(g s).pos i 0, (x + x') / 2] :=
              ⟨by rw [ha1s]; simp; linarith, ha1s.le, by simp; linarith, by simp, Or.inl hext_y⟩
            have hres : ResetInv (runRule phaseTwoRule form F) p₀ a i x x' (g (s + 1)) := by
              rw [hrun.step s, he]; dsimp [gstep]; rw [hpi]
              refine ⟨by simpa [Function.update_self, Function.update_of_ne hab] using hsp_y,
                fun j h1 h2 => ⟨by simp [Function.update_of_ne h2, (hC j h1 h2).1], (hC j h1 h2).2.1,
                  by simpa [NoopPh, Function.update_of_ne h2] using (hC j h1 h2).2.2⟩,
                Or.inl hlas, Or.inl hlbs, fun h => absurd (hlbs.symm.trans h) (by decide), ?_,
                by simp [PhR, Function.update_self]⟩
              exact reg2_to_PhW hlas (by simp [Function.update_of_ne hab, ha1s])
                (by simp [Function.update_of_ne hab]) (by simp [Function.update_of_ne hab]) hpha
                (by simpa [Function.update_self, Function.update_of_ne hab] using hsp_y)
                (by simp only [Function.update_self, Function.update_of_ne hab, Matrix.cons_val_zero]; exact hopp)
                (by simpa [Function.update_self, Function.update_of_ne hab] using hext_y)
            obtain ⟨t', ht', hl, hn⟩ := stageA_to_leader phaseTwoRule form F hF hcard hrun hax hp₀ hx' hC₀ hL'_ne hres
            exact ⟨t', by omega, hl, hn⟩
        · have hig := hC i hia hib
          have hy : y = p₀ i := by simpa [NoopPh, hpi, hig.1] using hig.2.2
          subst hy
          have hupd : Function.update (g s).pos i (p₀ i) = (g s).pos := by rw [← hig.1]; exact Function.update_eq_self _ _
          refine ⟨fun j h1 h2 => ?_, by simp [hupd, ha1s], by simp [hupd, hb1s], hlas, hlbs,
            by simp [hupd, hawa], by simp [hupd, hawb],
            by simpa [Reg2PhA, hupd, Function.update_of_ne (Ne.symm hia)] using hpha,
            by simpa [Reg2PhB, hupd, Function.update_of_ne (Ne.symm hib)] using hphb⟩
          by_cases hji : j = i
          · subst hji; exact ⟨by simp [hupd, hig.1], hig.2.1, by simp [NoopPh, Function.update_self]⟩
          · exact ⟨by simp [hupd, (hC j h1 h2).1], (hC j h1 h2).2.1,
              by simpa [NoopPh, hupd, Function.update_of_ne hji] using (hC j h1 h2).2.2⟩

open Classical in
theorem PhaseTwo.regime2_to_leader {n : ℕ} (form : PatternRule) (F : Multiset P)
    (hF : 2 < F.card) (hcard : F.card = n)
    {g : ℕ → GS n (Fin 6)} {fr : ℕ → Fin n → Frame} {tr : ℕ → Fin n → ℝ} {ev : ℕ → Ev n P}
    (hrun : OpaqueRun (runRule phaseTwoRule form F) g fr tr ev) (hax : OneAxis fr)
    {p₀ : Config n} {a b : Fin n} {x x' K0 : ℝ}
    (hp₀ : Function.Injective p₀) (hab : a ≠ b) (hx' : x < x')
    (ha1 : p₀ a 1 = x) (hb1 : p₀ b 1 = x)
    (hC₀ : ∀ j, j ≠ a → j ≠ b → x' ≤ p₀ j 1)
    (hL'_ne : ∃ u, u ≠ a ∧ u ≠ b ∧ p₀ u 1 = x')
    (hK0 : K0 = (∑ j ∈ Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x'), p₀ j 0) /
      ((Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x')).card : ℝ))
    (hopp0 : (p₀ a 0 - K0) * (p₀ b 0 - K0) < 0)
    (hlex : finsetLexLt
      (halfNormSet (((Finset.univ.erase a).erase b).image p₀) x x' K0 (if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1))
      (halfNormSet (((Finset.univ.erase a).erase b).image p₀) x x' K0 (-(if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1))))
    {t₀ : ℕ} (hinv0 : Reg2Inv (runRule phaseTwoRule form F) p₀ a b x x' K0 (g t₀)) :
    ∃ t ≥ t₀, Leader (g t) ∧ PendingNoops (runRule phaseTwoRule form F) (g t) := by
  have ha0_ne : p₀ a 0 ≠ K0 := fun h => by rw [h, sub_self, zero_mul] at hopp0; exact lt_irrefl _ hopp0
  have hb0_ne : p₀ b 0 ≠ K0 := fun h => by rw [h, sub_self, mul_zero] at hopp0; exact lt_irrefl _ hopp0
  have hba_ne : b ≠ a := Ne.symm hab
  have hC₀_ba : ∀ j, j ≠ b → j ≠ a → x' ≤ p₀ j 1 := fun j h1 h2 => hC₀ j h2 h1
  have hL'_ba : ∃ u, u ≠ b ∧ u ≠ a ∧ p₀ u 1 = x' := by obtain ⟨u, h1, h2, h3⟩ := hL'_ne; exact ⟨u, h2, h1, h3⟩
  have hK0_ba : K0 = (∑ j ∈ Finset.univ.filter (fun j => j ≠ b ∧ j ≠ a ∧ p₀ j 1 = x'), p₀ j 0) /
      ((Finset.univ.filter (fun j => j ≠ b ∧ j ≠ a ∧ p₀ j 1 = x')).card : ℝ) := by
    have hfilt : Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x') =
        Finset.univ.filter (fun j => j ≠ b ∧ j ≠ a ∧ p₀ j 1 = x') := by
      ext j; simp [and_left_comm, and_comm]
    rw [hK0, hfilt]
  have herase_comm : ((Finset.univ.erase b).erase a : Finset (Fin n)) = (Finset.univ.erase a).erase b := by
    ext j; simp [and_comm]
  have hopp_of : ∀ pa0 pb0 : ℝ, AwayFrom K0 (p₀ a 0) pa0 → AwayFrom K0 (p₀ b 0) pb0 →
      (pa0 - K0) * (pb0 - K0) < 0 ∧ pa0 ≠ pb0 ∧
      (if pa0 < pb0 then (-1 : ℝ) else 1) = (if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1) ∧
      (if pb0 < pa0 then (-1 : ℝ) else 1) = -(if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1) :=
    fun _ _ hawa hawb => hopp_of_awayFrom hopp0 hawa hawb
  have hH_ne : halfNormSet (((Finset.univ.erase a).erase b).image p₀) x x' K0 (if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1) ≠
      halfNormSet (((Finset.univ.erase a).erase b).image p₀) x x' K0 (-(if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1)) := by
    intro h; rw [h] at hlex; exact finsetLexLt_asymm hlex hlex
  by_contra hno
  have hR2 : ∀ t, t₀ ≤ t → Reg2Inv (runRule phaseTwoRule form F) p₀ a b x x' K0 (g t) := by
    intro t ht; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht
    induction m with
    | zero => simpa using hinv0
    | succ m ih =>
      rw [show t₀ + (m + 1) = t₀ + m + 1 by omega]
      exact step_reg2Inv form F hF hcard hrun hax hp₀ hab hx' hC₀ hL'_ne hK0 hopp0 hlex (by omega) hno ih
  -- Termination of Regime 2:
  obtain ⟨M, hM, hM0, hM1⟩ := exists_fullView_bound p₀ a b x K0 (fun j h1 h2 => lt_of_lt_of_le hx' (hC₀ j h1 h2))
  -- Helper: from any `t ≥ t₀` with `g.pos a` (or `b`), distance to K0 is nondecreasing!
  have hd_mono : ∀ t s, t₀ ≤ t → t ≤ s →
      |(g t).pos a 0 - K0| ≤ |(g s).pos a 0 - K0| ∧ |(g t).pos b 0 - K0| ≤ |(g s).pos b 0 - K0| := by
    intro t s ht hts; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts; clear hts
    induction d with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ d ih =>
      have hst := hR2 (t + d) (by omega)
      refine ⟨le_trans ih.1 ?_, le_trans ih.2 ?_⟩
      all_goals (
        rw [show t + (d + 1) = t + d + 1 by omega, hrun.step (t + d)]
        cases he : ev (t + d) with
        | idle => exact le_rfl
        | look i => dsimp [gstep]; cases (g (t + d)).ph i <;> exact le_rfl
        | compute i => dsimp [gstep]; cases (g (t + d)).ph i <;> exact le_rfl
        | progress i q =>
          dsimp [gstep]
          cases hpi : (g (t + d)).ph i with
          | idle => exact le_rfl
          | looked _ _ _ => exact le_rfl
          | moving y =>
            dsimp only; split_ifs with hq
            · first
              | (by_cases hia : i = a
                 · subst hia; simp only [Function.update_self]
                   have hpha := hst.2.2.2.2.2.2.2.1; rw [Reg2PhA, hpi] at hpha
                   obtain ⟨α, β, hα, hβ, hab', rfl⟩ := hq
                   rcases hpha with ⟨_, hawy⟩ | ⟨hy0, _, _⟩
                   · exact (awayFrom_K0_dist (awayFrom_seg hawy α β hα hβ hab' (by change ((α • (g (t + d)).pos i + β • y) : P) 0 = _; simp)).1).1
                   · have : ((α • (g (t + d)).pos i + β • y) : P) 0 = (g (t + d)).pos i 0 := by
                       simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hy0]; rw [← add_mul, hab', one_mul]
                     rw [this]
                 · simp [Function.update_of_ne (Ne.symm hia)])
              | (by_cases hib : i = b
                 · subst hib; simp only [Function.update_self]
                   have hphb := hst.2.2.2.2.2.2.2.2; rw [Reg2PhB, hpi] at hphb
                   obtain ⟨α, β, hα, hβ, hab', rfl⟩ := hq
                   rcases hphb with ⟨_, hawy⟩ | ⟨rfl, _⟩
                   · exact (awayFrom_K0_dist (awayFrom_seg hawy α β hα hβ hab' (by change ((α • (g (t + d)).pos i + β • y) : P) 0 = _; simp)).1).1
                   · have : ((α • (g (t + d)).pos i + β • !₂[(g (t + d)).pos i 0, (x + x') / 2]) : P) 0 = (g (t + d)).pos i 0 := by
                       simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; rw [← add_mul, hab', one_mul]
                     rw [this]
                 · simp [Function.update_of_ne (Ne.symm hib)])
            · exact le_rfl
        | arrive i =>
          dsimp [gstep]
          cases hpi : (g (t + d)).ph i with
          | idle => exact le_rfl
          | looked _ _ _ => exact le_rfl
          | moving y =>
            first
            | (by_cases hia : i = a
               · subst hia; simp only [Function.update_self]
                 have hpha := hst.2.2.2.2.2.2.2.1; rw [Reg2PhA, hpi] at hpha
                 rcases hpha with ⟨_, hawy⟩ | ⟨hy0, _, _⟩
                 · exact (awayFrom_K0_dist hawy).1
                 · rw [hy0]
               · simp [Function.update_of_ne (Ne.symm hia)])
            | (by_cases hib : i = b
               · subst hib; simp only [Function.update_self]
                 have hphb := hst.2.2.2.2.2.2.2.2; rw [Reg2PhB, hpi] at hphb
                 rcases hphb with ⟨_, hawy⟩ | ⟨rfl, _⟩
                 · exact (awayFrom_K0_dist hawy).1
                 · simp
               · simp [Function.update_of_ne (Ne.symm hib)]))
  -- Move `hstep_full` BEFORE `hidle_change_or_const` so `hidle_change_or_const` can call `hstep_full`!
  have hstep_full : ∀ (i : Fin n), (i = a ∨ i = b) → ∀ l ≥ t₀,
      let j := if i = a then b else a
      |(g l).pos j 0 - K0| ≤ |(g l).pos i 0 - K0| →
      ∀ c τ, l < c → (g c).ph i = .looked (fr l i) τ (cur (g l)) → ev c = .compute i →
      |(g l).pos i 0 - K0| ≤ M ∧ ∃ t' ≥ c + 1, 2 * |(g l).pos i 0 - K0| ≤ |(g t').pos i 0 - K0| := by
    intro i hi l hl j hge c τ hlc hphc hevc
    have hsl := hR2 l hl
    obtain ⟨hopp, hne0, hdir_a, hdir_b⟩ := hopp_of _ _ hsl.2.2.2.2.2.1 hsl.2.2.2.2.2.2.1
    have hbc_a : BothCand p₀ a b x (g l) := ⟨hsl.2.1, hsl.2.2.1, hne0, hsl.2.2.2.1, hsl.2.2.2.2.1, fun m h1 h2 => ⟨(hsl.1 m h1 h2).1, (hsl.1 m h1 h2).2.1⟩⟩
    have hbc_b : BothCand p₀ b a x (g l) := ⟨hsl.2.2.1, hsl.2.1, hne0.symm, hsl.2.2.2.2.1, hsl.2.2.2.1, fun m h1 h2 => ⟨(hsl.1 m h2 h1).1, (hsl.1 m h2 h1).2.1⟩⟩
    have hnot_off_x : ∀ t ≥ t₀, (g t).pos a 1 = x ∧ (g t).pos b 1 = x := fun t ht => ⟨(hR2 t ht).2.1, (hR2 t ht).2.2.1⟩
    rcases hi with rfl | rfl
    · dsimp only [j] at hge; simp only [↓reduceIte] at hge
      have hv := cand_view_r form F hF hcard hp₀ hab hx' hC₀ hL'_ne hK0 hbc_a (hax l i)
      rw [if_neg (not_le_of_gt hopp), if_neg (not_lt_of_ge hge)] at hv
      have hnot_fe : ¬ ((∀ m, m ≠ i → SeesOpaque (g l).pos i m) ∧
          ((∀ m, m ≠ i → (g l).pos i 0 < (g l).pos m 0) ∨ (∀ m, m ≠ i → (g l).pos m 0 < (g l).pos i 0))) := by
        intro hfe
        rw [if_pos hfe, hdir_a, if_neg hH_ne, if_pos hlex] at hv
        have hmov : (g (c + 1)).ph i = .moving !₂[(g l).pos i 0, x - deltaGlob p₀ i b x x' ((g l).pos i 0) ((g l).pos b 0)] := by
          rw [target_after hrun hphc hevc]; simp only [moveTo, hv.2]
        obtain ⟨ta, hta, _, _, hpos_ta, _⟩ := moving_until_arrive hrun hmov
        have h1 := (hnot_off_x (ta + 1) (by omega)).1
        rw [hpos_ta] at h1; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
        linarith [deltaGlob_pos p₀ i b hx' hne0]
      rw [if_neg hnot_fe] at hv
      have hle_M : |(g l).pos i 0 - K0| ≤ M := by
        by_contra hgt_M; push_neg at hgt_M; apply hnot_fe
        refine ⟨fun m hmi u hui hum hmem => ?_, ?_⟩
        · by_cases hmb : m = b
          · subst hmb; obtain ⟨β, _, _, hcoord⟩ := openSeg_coord hmem
            have hc1 := hcoord 1; rw [hsl.2.1, hsl.2.2.1, (hsl.1 u hui hum).1] at hc1; linarith [hC₀ u hui hum]
          · by_cases hub : u = b
            · subst hub; obtain ⟨β, hβ0, hβ1, hcoord⟩ := openSeg_coord hmem
              have hc1 := hcoord 1; rw [hsl.2.1, hsl.2.2.1, (hsl.1 m hmi hmb).1] at hc1; nlinarith [hC₀ m hmi hmb]
            · rw [(hsl.1 u hui hub).1, (hsl.1 m hmi hmb).1] at hmem
              exact hM1 ((g l).pos i) hsl.2.1 hgt_M m hmi hmb u hui hub hum hmem
        · rcases lt_or_gt_of_ne (fun (h : (g l).pos i 0 = K0) => by rw [h, sub_self, zero_mul] at hopp; exact lt_irrefl _ hopp) with hlt | hgt
          · left; intro m hmi
            by_cases hmb : m = b
            · subst hmb; have : K0 < (g l).pos m 0 := by nlinarith
              linarith
            · have hm := lt_trans (hM0 m hmi hmb) hgt_M
              rw [(hsl.1 m hmi hmb).1]
              have h1 := lt_of_le_of_lt (neg_le_abs _) hm
              rw [abs_of_neg (sub_neg.2 hlt)] at h1; linarith
          · right; intro m hmi
            by_cases hmb : m = b
            · subst hmb; have : (g l).pos m 0 < K0 := by nlinarith
              linarith
            · have hm := lt_trans (hM0 m hmi hmb) hgt_M
              rw [(hsl.1 m hmi hmb).1]
              have h1 := lt_of_le_of_lt (le_abs_self _) hm
              rw [abs_of_pos (sub_pos.2 hgt)] at h1; linarith
      have hvda := vert_double_arith hne0 hge
      have hmov : (g (c + 1)).ph i = .moving !₂[(g l).pos i 0 + (if (g l).pos i 0 < (g l).pos b 0 then (-1 : ℝ) else 1) * |(g l).pos i 0 - K0|, x] := by
        rw [target_after hrun hphc hevc]; simp only [moveTo, hv.2]
      obtain ⟨ta, hta, _, _, hpos_ta, _⟩ := moving_until_arrive hrun hmov
      refine ⟨hle_M, ta + 1, by omega, ?_⟩
      rw [hpos_ta]; simp only [Matrix.cons_val_zero, hvda.2.1]; exact le_rfl
    · dsimp only [j] at hge; simp only [hba_ne, ↓reduceIte] at hge
      have hv := cand_view_r form F hF hcard hp₀ hba_ne hx' hC₀_ba hL'_ba hK0_ba hbc_b (hax l i)
      rw [if_neg (not_le_of_gt (by linarith)), if_neg (not_lt_of_ge hge)] at hv
      have hnot_fe : ¬ ((∀ m, m ≠ i → SeesOpaque (g l).pos i m) ∧
          ((∀ m, m ≠ i → (g l).pos i 0 < (g l).pos m 0) ∨ (∀ m, m ≠ i → (g l).pos m 0 < (g l).pos i 0))) := by
        intro hfe
        rw [if_pos hfe, herase_comm, hdir_b, neg_neg, if_neg hH_ne.symm, if_neg (finsetLexLt_asymm hlex)] at hv
        have hmov : (g (c + 1)).ph i = .moving !₂[(g l).pos i 0, (x + x') / 2] := by
          rw [target_after hrun hphc hevc]; simp only [moveTo, hv.2]
        obtain ⟨ta, hta, _, _, hpos_ta, _⟩ := moving_until_arrive hrun hmov
        have h1 := (hnot_off_x (ta + 1) (by omega)).2
        rw [hpos_ta] at h1; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1; linarith
      rw [if_neg hnot_fe] at hv
      have hle_M : |(g l).pos i 0 - K0| ≤ M := by
        by_contra hgt_M; push_neg at hgt_M; apply hnot_fe
        refine ⟨fun m hmi u hui hum hmem => ?_, ?_⟩
        · by_cases hma : m = a
          · subst hma; obtain ⟨β, _, _, hcoord⟩ := openSeg_coord hmem
            have hc1 := hcoord 1; rw [hsl.2.1, hsl.2.2.1, (hsl.1 u hum hui).1] at hc1; linarith [hC₀ u hum hui]
          · by_cases hua : u = a
            · subst hua; obtain ⟨β, hβ0, hβ1, hcoord⟩ := openSeg_coord hmem
              have hc1 := hcoord 1; rw [hsl.2.1, hsl.2.2.1, (hsl.1 m hma hmi).1] at hc1; nlinarith [hC₀ m hma hmi]
            · rw [(hsl.1 u hua hui).1, (hsl.1 m hma hmi).1] at hmem
              exact hM1 ((g l).pos i) hsl.2.2.1 hgt_M m hma hmi u hua hui hum hmem
        · rcases lt_or_gt_of_ne (fun (h : (g l).pos i 0 = K0) => by rw [h, sub_self, mul_zero] at hopp; exact lt_irrefl _ hopp) with hlt | hgt
          · left; intro m hmi
            by_cases hma : m = a
            · subst hma; have : K0 < (g l).pos m 0 := by nlinarith
              linarith
            · have hm := lt_trans (hM0 m hma hmi) hgt_M
              rw [(hsl.1 m hma hmi).1]
              have h1 := lt_of_le_of_lt (neg_le_abs _) hm
              rw [abs_of_neg (sub_neg.2 hlt)] at h1; linarith
          · right; intro m hmi
            by_cases hma : m = a
            · subst hma; have : (g l).pos m 0 < K0 := by nlinarith
              linarith
            · have hm := lt_trans (hM0 m hma hmi) hgt_M
              rw [(hsl.1 m hma hmi).1]
              have h1 := lt_of_le_of_lt (le_abs_self _) hm
              rw [abs_of_pos (sub_pos.2 hgt)] at h1; linarith
      have hvda := vert_double_arith hne0.symm hge
      have hmov : (g (c + 1)).ph i = .moving !₂[(g l).pos i 0 + (if (g l).pos i 0 < (g l).pos a 0 then (-1 : ℝ) else 1) * |(g l).pos i 0 - K0|, x] := by
        rw [target_after hrun hphc hevc]; simp only [moveTo, hv.2]
      obtain ⟨ta, hta, _, _, hpos_ta, _⟩ := moving_until_arrive hrun hmov
      refine ⟨hle_M, ta + 1, by omega, ?_⟩
      rw [hpos_ta]; simp only [Matrix.cons_val_zero, hvda.2.1]; exact le_rfl
  have hidle_change_or_const : ∀ (i : Fin n), (i = a ∨ i = b) → ∀ l ≥ t₀, (g l).ph i = .idle →
      (∀ t ≥ l, (g t).pos i 0 = (g l).pos i 0) ∨
      (|(g l).pos i 0 - K0| ≤ M ∧ ∃ t' ≥ l, 2 * |(g l).pos i 0 - K0| ≤ |(g t').pos i 0 - K0|) := by
    intro i hi l hl hidle
    by_cases hconst : ∀ t ≥ l, (g t).pos i 0 = (g l).pos i 0
    · exact Or.inl hconst
    · right
      have hex_ne : ∃ d, (g (l + d)).pos i 0 ≠ (g l).pos i 0 := by
        by_contra hall; apply hconst; intro t ht; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
        exact Classical.not_not.1 fun h => hall ⟨d, h⟩
      set d := Nat.find hex_ne
      have hd_pos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with h0 | hp
        · exfalso; apply Nat.find_spec hex_ne; change (g (l + d)).pos i 0 = _; rw [h0, Nat.add_zero]
        · exact hp
      have hsame_pos : ∀ m < d, (g (l + m)).pos i 0 = (g l).pos i 0 := fun m hm =>
        Classical.not_not.1 (Nat.find_min hex_ne hm)
      have hex_mov : ∃ m, m < d ∧ ∃ y, (g (l + m)).ph i = .moving y ∧ y 0 ≠ (g l).pos i 0 := by
        refine ⟨d - 1, by omega, ?_⟩
        have hch : (g (l + (d - 1) + 1)).pos i 0 ≠ (g (l + (d - 1))).pos i 0 := by
          rw [show l + (d - 1) + 1 = l + d by omega, hsame_pos (d - 1) (by omega)]
          exact Nat.find_spec hex_ne
        rw [hrun.step (l + (d - 1))] at hch
        cases he : ev (l + (d - 1)) with
        | idle => rw [he] at hch; exact absurd rfl hch
        | look j => rw [he] at hch; dsimp [gstep] at hch; cases hjp : (g (l + (d - 1))).ph j <;> rw [hjp] at hch <;> exact absurd rfl hch
        | compute j => rw [he] at hch; dsimp [gstep] at hch; cases hjp : (g (l + (d - 1))).ph j <;> rw [hjp] at hch <;> exact absurd rfl hch
        | progress j q =>
          rw [he] at hch; dsimp [gstep] at hch
          cases hjp : (g (l + (d - 1))).ph j with
          | moving y =>
            rw [hjp] at hch; dsimp only at hch; split_ifs at hch with hq
            · by_cases hji : j = i
              · subst hji; refine ⟨y, hjp, fun hy0 => hch ?_⟩
                simp only [Function.update_self]
                obtain ⟨α, β, _, _, hab', rfl⟩ := hq
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hy0, hsame_pos (d - 1) (by omega)]
                rw [← add_mul, hab', one_mul]
              · simp [Function.update_of_ne (Ne.symm hji)] at hch
            · exact absurd rfl hch
          | _ => rw [hjp] at hch; exact absurd rfl hch
        | arrive j =>
          rw [he] at hch; dsimp [gstep] at hch
          cases hjp : (g (l + (d - 1))).ph j with
          | moving y =>
            rw [hjp] at hch
            by_cases hji : j = i
            · subst hji; refine ⟨y, hjp, ?_⟩
              simp only [Function.update_self] at hch; rwa [hsame_pos (d - 1) (by omega)] at hch
            · simp [Function.update_of_ne (Ne.symm hji)] at hch
          | _ => rw [hjp] at hch; exact absurd rfl hch
      set m₀ := Nat.find hex_mov
      have ⟨hm₀_lt, y₀, hph_m0, hy0_ne⟩ := Nat.find_spec hex_mov
      have hm₀_pos : 0 < m₀ := by
        rcases Nat.eq_zero_or_pos m₀ with h0 | hp
        · exfalso; change (g (l + m₀)).ph i = _ at hph_m0; rw [h0, Nat.add_zero, hidle] at hph_m0; cases hph_m0
        · exact hp
      have hprev_not : ¬ ∃ y, (g (l + (m₀ - 1))).ph i = .moving y ∧ y 0 ≠ (g l).pos i 0 := fun h =>
        Nat.find_min hex_mov (show m₀ - 1 < m₀ by omega) ⟨by omega, h⟩
      have hcomp_m0 : ∃ Fr τ cf, (g (l + (m₀ - 1))).ph i = .looked Fr τ cf ∧ ev (l + (m₀ - 1)) = .compute i := by
        have hstep := hph_m0
        rw [show l + m₀ = l + (m₀ - 1) + 1 by omega, hrun.step (l + (m₀ - 1))] at hstep
        cases he : ev (l + (m₀ - 1)) with
        | idle => rw [he] at hstep; exact absurd ⟨y₀, hstep, hy0_ne⟩ hprev_not
        | look j =>
          rw [he] at hstep; dsimp [gstep] at hstep
          cases hjp : (g (l + (m₀ - 1))).ph j with
          | idle =>
            rw [hjp] at hstep
            by_cases hji : j = i
            · subst hji; simp only [Function.update_self] at hstep; cases hstep
            · dsimp only at hstep; rw [Function.update_of_ne (Ne.symm hji)] at hstep
              exact absurd ⟨y₀, hstep, hy0_ne⟩ hprev_not
          | _ => rw [hjp] at hstep; exact absurd ⟨y₀, hstep, hy0_ne⟩ hprev_not
        | compute j =>
          rw [he] at hstep; dsimp [gstep] at hstep
          cases hjp : (g (l + (m₀ - 1))).ph j with
          | looked Fr τ cf =>
            rw [hjp] at hstep
            by_cases hji : j = i
            · subst hji; exact ⟨Fr, τ, cf, hjp, rfl⟩
            · dsimp only at hstep; rw [Function.update_of_ne (Ne.symm hji)] at hstep
              exact absurd ⟨y₀, hstep, hy0_ne⟩ hprev_not
          | _ => rw [hjp] at hstep; exact absurd ⟨y₀, hstep, hy0_ne⟩ hprev_not
        | progress j q =>
          rw [he] at hstep; dsimp [gstep] at hstep
          cases hjp : (g (l + (m₀ - 1))).ph j with
          | moving _ =>
            rw [hjp] at hstep; dsimp only at hstep; split_ifs at hstep <;> exact absurd ⟨y₀, hstep, hy0_ne⟩ hprev_not
          | _ => rw [hjp] at hstep; exact absurd ⟨y₀, hstep, hy0_ne⟩ hprev_not
        | arrive j =>
          rw [he] at hstep; dsimp [gstep] at hstep
          cases hjp : (g (l + (m₀ - 1))).ph j with
          | moving _ =>
            rw [hjp] at hstep
            by_cases hji : j = i
            · subst hji; simp only [Function.update_self] at hstep; cases hstep
            · dsimp only at hstep; rw [Function.update_of_ne (Ne.symm hji)] at hstep
              exact absurd ⟨y₀, hstep, hy0_ne⟩ hprev_not
          | _ => rw [hjp] at hstep; exact absurd ⟨y₀, hstep, hy0_ne⟩ hprev_not
      obtain ⟨Fr, τ, cf, hph_c, hev_c⟩ := hcomp_m0
      obtain ⟨l₁, hl_le, hl1_lt, rfl, rfl⟩ := look_between_idle_looked hrun hidle (m₀ - 1) Fr τ cf hph_c
      have hpos_l1 : (g l₁).pos i 0 = (g l).pos i 0 := by
        obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le hl_le
        exact hsame_pos k₁ (by omega)
      -- At l₁, |(g l₁).pos j 0 - K0| ≤ |(g l₁).pos i 0 - K0| (else target y₀ would equal (g l₁).pos i, so y₀ 0 = (g l).pos i 0)!
      have hge_l1 : |(g l₁).pos (if i = a then b else a) 0 - K0| ≤ |(g l₁).pos i 0 - K0| := by
        by_contra hlt_l1; push_neg at hlt_l1
        have hsl1 := hR2 l₁ (by omega)
        obtain ⟨hopp1, hne1, _, _⟩ := hopp_of _ _ hsl1.2.2.2.2.2.1 hsl1.2.2.2.2.2.2.1
        have hy0_eq : y₀ = (fr l₁ i).toGlobal (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) (fr l₁ i) (cur (g l₁)) i)).2 := by
          have ht := target_after hrun hph_c hev_c
          rw [show l + (m₀ - 1) + 1 = l + m₀ by omega, hph_m0] at ht
          exact GPh.moving.inj ht
        apply hy0_ne; rw [hy0_eq, ← hpos_l1]
        rcases hi with rfl | rfl
        · simp only [↓reduceIte] at hlt_l1
          have hbc1 : BothCand p₀ i b x (g l₁) := ⟨hsl1.2.1, hsl1.2.2.1, hne1, hsl1.2.2.2.1, hsl1.2.2.2.2.1, fun m h1 h2 => ⟨(hsl1.1 m h1 h2).1, (hsl1.1 m h1 h2).2.1⟩⟩
          have hv := cand_view_r form F hF hcard hp₀ hab hx' hC₀ hL'_ne hK0 hbc1 (hax l₁ i)
          rw [if_neg (not_le_of_gt hopp1), if_pos hlt_l1] at hv; rw [hv.2]
        · simp only [hba_ne, ↓reduceIte] at hlt_l1
          have hbc1 : BothCand p₀ i a x (g l₁) := ⟨hsl1.2.2.1, hsl1.2.1, hne1.symm, hsl1.2.2.2.2.1, hsl1.2.2.2.1, fun m h1 h2 => ⟨(hsl1.1 m h2 h1).1, (hsl1.1 m h2 h1).2.1⟩⟩
          have hv := cand_view_r form F hF hcard hp₀ hba_ne hx' hC₀_ba hL'_ba hK0_ba hbc1 (hax l₁ i)
          rw [if_neg (not_le_of_gt (by linarith)), if_pos hlt_l1] at hv; rw [hv.2]
      obtain ⟨hleM, t', ht', h2⟩ := hstep_full i hi l₁ (by omega) hge_l1 (l + (m₀ - 1)) τ hl1_lt hph_c hev_c
      rw [hpos_l1] at hleM h2
      exact ⟨hleM, t', by omega, h2⟩
  -- Now prove by induction on k that max(|pos a 0 - K0|, |pos b 0 - K0|) ≥ 2^k * d₀:
  set d₀ := min |p₀ a 0 - K0| |p₀ b 0 - K0|
  have hd0_pos : 0 < d₀ := lt_min (abs_pos.2 (sub_ne_zero.2 ha0_ne)) (abs_pos.2 (sub_ne_zero.2 hb0_ne))
  have hdoub : ∀ k : ℕ, ∃ t ≥ t₀, (2 : ℝ) ^ k * d₀ ≤ max |(g t).pos a 0 - K0| |(g t).pos b 0 - K0| := by
    intro k
    induction k with
    | zero =>
      refine ⟨t₀, le_rfl, ?_⟩
      rw [pow_zero, one_mul]
      have ha := (awayFrom_K0_dist hinv0.2.2.2.2.2.1).1
      exact le_trans (min_le_left _ _) (le_trans ha (le_max_left _ _))
    | succ k ih =>
      obtain ⟨t, ht, htk⟩ := ih
      rcases le_total |(g t).pos b 0 - K0| |(g t).pos a 0 - K0| with hba | hab'
      · have hBa : (2 : ℝ) ^ k * d₀ ≤ |(g t).pos a 0 - K0| := by rwa [max_eq_left hba] at htk
        obtain ⟨l, c, htl, hlc, hidle_l, hphc, hevc⟩ := fresh_look_compute hrun a t
        have hBal : (2 : ℝ) ^ k * d₀ ≤ |(g l).pos a 0 - K0| := le_trans hBa (hd_mono t l ht htl).1
        rcases le_or_gt |(g l).pos b 0 - K0| |(g l).pos a 0 - K0| with hge | hlt
        · obtain ⟨_, t', ht', h2⟩ := hstep_full a (Or.inl rfl) l (by omega) (by simpa using hge) c (tr l a) hlc hphc hevc
          exact ⟨t', by omega, le_trans (by rw [pow_succ]; linarith) (le_trans h2 (le_max_left _ _))⟩
        · have hBbl : (2 : ℝ) ^ k * d₀ < |(g l).pos b 0 - K0| := lt_of_le_of_lt hBal hlt
          obtain ⟨l', c', hll', hl'c', _, hphc', hevc'⟩ := fresh_look_compute hrun b l
          have hBbl' : (2 : ℝ) ^ k * d₀ < |(g l').pos b 0 - K0| := lt_of_lt_of_le hBbl (hd_mono l l' (by omega) hll').2
          rcases le_or_gt |(g l').pos a 0 - K0| |(g l').pos b 0 - K0| with hge' | hlt'
          · obtain ⟨_, t', ht', h2⟩ := hstep_full b (Or.inr rfl) l' (by omega) (by simpa [hba_ne] using hge') c' (tr l' b) hl'c' hphc' hevc'
            exact ⟨t', by omega, le_trans (by rw [pow_succ]; linarith) (le_trans h2 (le_max_right _ _))⟩
          · rcases hidle_change_or_const a (Or.inl rfl) l (by omega) hidle_l with hconst | ⟨_, t', ht', h2⟩
            · exfalso; rw [hconst l' hll'] at hlt'; linarith [(hd_mono l l' (by omega) hll').2]
            · exact ⟨t', by omega, le_trans (by rw [pow_succ]; linarith) (le_trans h2 (le_max_left _ _))⟩
      · have hBb : (2 : ℝ) ^ k * d₀ ≤ |(g t).pos b 0 - K0| := by rwa [max_eq_right hab'] at htk
        obtain ⟨l, c, htl, hlc, hidle_l, hphc, hevc⟩ := fresh_look_compute hrun b t
        have hBbl : (2 : ℝ) ^ k * d₀ ≤ |(g l).pos b 0 - K0| := le_trans hBb (hd_mono t l ht htl).2
        rcases le_or_gt |(g l).pos a 0 - K0| |(g l).pos b 0 - K0| with hge | hlt
        · obtain ⟨_, t', ht', h2⟩ := hstep_full b (Or.inr rfl) l (by omega) (by simpa [hba_ne] using hge) c (tr l b) hlc hphc hevc
          exact ⟨t', by omega, le_trans (by rw [pow_succ]; linarith) (le_trans h2 (le_max_right _ _))⟩
        · have hBal : (2 : ℝ) ^ k * d₀ < |(g l).pos a 0 - K0| := lt_of_le_of_lt hBbl hlt
          obtain ⟨l', c', hll', hl'c', _, hphc', hevc'⟩ := fresh_look_compute hrun a l
          have hBal' : (2 : ℝ) ^ k * d₀ < |(g l').pos a 0 - K0| := lt_of_lt_of_le hBal (hd_mono l l' (by omega) hll').1
          rcases le_or_gt |(g l').pos b 0 - K0| |(g l').pos a 0 - K0| with hge' | hlt'
          · obtain ⟨_, t', ht', h2⟩ := hstep_full a (Or.inl rfl) l' (by omega) (by simpa using hge') c' (tr l' a) hl'c' hphc' hevc'
            exact ⟨t', by omega, le_trans (by rw [pow_succ]; linarith) (le_trans h2 (le_max_left _ _))⟩
          · rcases hidle_change_or_const b (Or.inr rfl) l (by omega) hidle_l with hconst | ⟨_, t', ht', h2⟩
            · exfalso; rw [hconst l' hll'] at hlt'; linarith [(hd_mono l l' (by omega) hll').1]
            · exact ⟨t', by omega, le_trans (by rw [pow_succ]; linarith) (le_trans h2 (le_max_right _ _))⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (M / d₀)
  obtain ⟨tM, htM, hM_le⟩ := hdoub k
  have hk_pow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
  have hgt_M : M < max |(g tM).pos a 0 - K0| |(g tM).pos b 0 - K0| := by
    have : M < (k : ℝ) * d₀ := (div_lt_iff₀ hd0_pos).1 hk
    nlinarith
  rcases le_total |(g tM).pos b 0 - K0| |(g tM).pos a 0 - K0| with hba | hab'
  · have hMa : M < |(g tM).pos a 0 - K0| := by rwa [max_eq_left hba] at hgt_M
    obtain ⟨l, c, htl, hlc, hidle_l, hphc, hevc⟩ := fresh_look_compute hrun a tM
    have hMal : M < |(g l).pos a 0 - K0| := lt_of_lt_of_le hMa (hd_mono tM l htM htl).1
    rcases le_or_gt |(g l).pos b 0 - K0| |(g l).pos a 0 - K0| with hge | hlt
    · linarith [(hstep_full a (Or.inl rfl) l (by omega) (by simpa using hge) c (tr l a) hlc hphc hevc).1]
    · obtain ⟨l', c', hll', hl'c', _, hphc', hevc'⟩ := fresh_look_compute hrun b l
      have hMbl' : M < |(g l').pos b 0 - K0| := lt_of_lt_of_le (lt_trans hMal hlt) (hd_mono l l' (by omega) hll').2
      rcases le_or_gt |(g l').pos a 0 - K0| |(g l').pos b 0 - K0| with hge' | hlt'
      · linarith [(hstep_full b (Or.inr rfl) l' (by omega) (by simpa [hba_ne] using hge') c' (tr l' b) hl'c' hphc' hevc').1]
      · rcases hidle_change_or_const a (Or.inl rfl) l (by omega) hidle_l with hconst | ⟨hle, _⟩
        · rw [hconst l' hll'] at hlt'; linarith [(hd_mono l l' (by omega) hll').2]
        · linarith
  · have hMb : M < |(g tM).pos b 0 - K0| := by rwa [max_eq_right hab'] at hgt_M
    obtain ⟨l, c, htl, hlc, hidle_l, hphc, hevc⟩ := fresh_look_compute hrun b tM
    have hMbl : M < |(g l).pos b 0 - K0| := lt_of_lt_of_le hMb (hd_mono tM l htM htl).2
    rcases le_or_gt |(g l).pos a 0 - K0| |(g l).pos b 0 - K0| with hge | hlt
    · linarith [(hstep_full b (Or.inr rfl) l (by omega) (by simpa [hba_ne] using hge) c (tr l b) hlc hphc hevc).1]
    · obtain ⟨l', c', hll', hl'c', _, hphc', hevc'⟩ := fresh_look_compute hrun a l
      have hMal' : M < |(g l').pos a 0 - K0| := lt_of_lt_of_le (lt_trans hMbl hlt) (hd_mono l l' (by omega) hll').1
      rcases le_or_gt |(g l').pos b 0 - K0| |(g l').pos a 0 - K0| with hge' | hlt'
      · linarith [(hstep_full a (Or.inl rfl) l' (by omega) (by simpa using hge') c' (tr l' a) hl'c' hphc' hevc').1]
      · rcases hidle_change_or_const b (Or.inr rfl) l (by omega) hidle_l with hconst | ⟨hle, _⟩
        · rw [hconst l' hll'] at hlt'; linarith [(hd_mono l l' (by omega) hll').1]
        · linarith

/-! #### Regime 3: Opposite half-planes, equal initial distance `D`, symmetric `C₀` (`H_a = H_b`), robot on `K0` -/

open Classical in
def PhaseTwo.GoodAt {n : ℕ} (p₀ : Config n) (a b : Fin n) (x K0 D s : ℝ) (m : ℕ) : Prop :=
  (∀ j, j ≠ a → j ≠ b → ∀ l, l ≠ a → l ≠ b → l ≠ j →
    p₀ l ∉ openSegment ℝ !₂[K0 + s * ((2 : ℝ) ^ m * D), x] (p₀ j)) ∧
  (∀ j, j ≠ a → j ≠ b → |p₀ j 0 - K0| < (2 : ℝ) ^ m * D)

open Classical in
theorem PhaseTwo.goodAt_exists {n : ℕ} (p₀ : Config n) (a b : Fin n) {x K0 D s : ℝ}
    (hC₀ : ∀ j, j ≠ a → j ≠ b → x < p₀ j 1) (hD : 0 < D) (hs : s = 1 ∨ s = -1) :
    ∃ m : ℕ, GoodAt p₀ a b x K0 D s m := by
  obtain ⟨M, _, hM0, hM1⟩ := exists_fullView_bound p₀ a b x K0 hC₀
  obtain ⟨m, hm⟩ := exists_nat_gt (M / D)
  have hm_pow : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
  have hgt : M < (2 : ℝ) ^ m * D := by
    have : M < (m : ℝ) * D := (div_lt_iff₀ hD).1 hm
    nlinarith
  have hdist : |(!₂[K0 + s * ((2 : ℝ) ^ m * D), x] : P) 0 - K0| = (2 : ℝ) ^ m * D := by
    simp only [Matrix.cons_val_zero, add_sub_cancel_left, abs_mul]
    rcases hs with rfl | rfl
    · rw [abs_one, one_mul, abs_of_pos (by positivity), abs_of_pos hD]
    · rw [abs_neg, abs_one, one_mul, abs_of_pos (by positivity), abs_of_pos hD]
  refine ⟨m, fun j h1 h2 l hl1 hl2 hlj => ?_, fun j h1 h2 => lt_trans (hM0 j h1 h2) hgt⟩
  exact hM1 !₂[K0 + s * ((2 : ℝ) ^ m * D), x] (by simp) (by rw [hdist]; exact hgt) j h1 h2 l hl1 hl2 hlj

open Classical in
theorem PhaseTwo.openSegment_reflect0 {K0 : ℝ} {p q r p' q' r' : P}
    (hp0 : p' 0 = 2 * K0 - p 0) (hp1 : p' 1 = p 1)
    (hq0 : q' 0 = 2 * K0 - q 0) (hq1 : q' 1 = q 1)
    (hr0 : r' 0 = 2 * K0 - r 0) (hr1 : r' 1 = r 1)
    (hmem : r ∈ openSegment ℝ p q) : r' ∈ openSegment ℝ p' q' := by
  obtain ⟨α, β, hα, hβ, hab, hcomb⟩ := hmem
  refine ⟨α, β, hα, hβ, hab, ?_⟩
  ext m; fin_cases m
  · have h0 : α * p 0 + β * q 0 = r 0 := by
      have := congrArg (fun z : P => z 0) hcomb; simpa [PiLp.add_apply, PiLp.smul_apply] using this
    change α * p' 0 + β * q' 0 = r' 0
    rw [hp0, hq0, hr0, ← h0]; linear_combination 2 * K0 * hab
  · have h1 : α * p 1 + β * q 1 = r 1 := by
      have := congrArg (fun z : P => z 1) hcomb; simpa [PiLp.add_apply, PiLp.smul_apply] using this
    change α * p' 1 + β * q' 1 = r' 1
    rw [hp1, hq1, hr1, ← h1]

open Classical in
theorem PhaseTwo.goodAt_iff_hfe {n : ℕ} {p₀ : Config n} {a b : Fin n} {x x' K0 D s : ℝ} {k : ℕ}
    (hp₀ : Function.Injective p₀) (hab : a ≠ b) (hx' : x < x')
    (hC₀ : ∀ j, j ≠ a → j ≠ b → x' ≤ p₀ j 1)
    (hC₀_sym : ∀ j, j ≠ a → j ≠ b → ∃ j', j' ≠ a ∧ j' ≠ b ∧ p₀ j' 0 = 2 * K0 - p₀ j 0 ∧ p₀ j' 1 = p₀ j 1)
    (hD : 0 < D) (hs : s = 1 ∨ s = -1)
    {pos : Config n} (ha1 : pos a 1 = x) (hb1 : pos b 1 = x)
    (hposC : ∀ j, j ≠ a → j ≠ b → pos j = p₀ j)
    (hopp : (pos a 0 - K0) * (pos b 0 - K0) < 0)
    {r : Fin n} (hr : r = a ∨ r = b)
    (hpos_r0 : pos r 0 = K0 + (if r = a then s else -s) * ((2 : ℝ) ^ k * D)) :
    ((∀ j, j ≠ r → SeesOpaque pos r j) ∧
      ((∀ j, j ≠ r → pos r 0 < pos j 0) ∨ (∀ j, j ≠ r → pos j 0 < pos r 0))) ↔
    GoodAt p₀ a b x K0 D s k := by
  have hpow : 0 < (2 : ℝ) ^ k * D := mul_pos (by positivity) hD
  have hba : b ≠ a := Ne.symm hab
  set o := if r = a then b else a
  have hro : r ≠ o := by rcases hr with rfl | rfl <;> simp [o, hab, hba]
  have hpos_r : pos r = !₂[K0 + (if r = a then s else -s) * ((2 : ℝ) ^ k * D), x] := by
    ext m; fin_cases m
    · exact hpos_r0
    · rcases hr with rfl | rfl <;> [exact ha1; exact hb1]
  have hpos_o1 : pos o 1 = x := by rcases hr with rfl | rfl <;> simp [o, hab, hba, ha1, hb1]
  have hopp_ro : (pos r 0 - K0) * (pos o 0 - K0) < 0 := by
    rcases hr with rfl | rfl
    · simp only [o, ↓reduceIte]; exact hopp
    · simp only [o, hba, ↓reduceIte]; linarith
  have hsr : (if r = a then s else -s) = 1 ∨ (if r = a then s else -s) = -1 := by
    rcases hr with rfl | rfl <;> simp [hba] <;> rcases hs with rfl | rfl <;> simp
  constructor
  · rintro ⟨hsee, hext⟩
    refine ⟨fun j h1 h2 l hl1 hl2 hlj hmem => ?_, fun j h1 h2 => ?_⟩
    · rcases hr with rfl | rfl
      · simp only [↓reduceIte] at hpos_r
        have hnot := hsee j h1 l hl1 hlj
        rw [hpos_r, hposC j h1 h2, hposC l hl1 hl2] at hnot
        exact hnot hmem
      · simp only [hba, ↓reduceIte] at hpos_r
        obtain ⟨j', hj1, hj2, hj0, hj1'⟩ := hC₀_sym j h1 h2
        obtain ⟨l', hl1', hl2', hl0, hl1''⟩ := hC₀_sym l hl1 hl2
        have hlj' : l' ≠ j' := by
          intro heq; apply hlj; apply hp₀; ext m; fin_cases m
          · have h0 : p₀ l' 0 = p₀ j' 0 := by rw [heq]
            change p₀ l 0 = p₀ j 0; linarith
          · have h1' : p₀ l' 1 = p₀ j' 1 := by rw [heq]
            change p₀ l 1 = p₀ j 1; linarith
        have hnot := hsee j' hj2 l' hl2' hlj'
        rw [hpos_r, hposC j' hj1 hj2, hposC l' hl1' hl2'] at hnot
        apply hnot
        exact openSegment_reflect0 (by simp; ring) (by simp) hj0 hj1' hl0 hl1'' hmem
    · obtain ⟨j', hj1, hj2, hj0, _⟩ := hC₀_sym j h1 h2
      have hjr : j ≠ r := by rcases hr with rfl | rfl <;> assumption
      have hj'r : j' ≠ r := by rcases hr with rfl | rfl <;> assumption
      rw [abs_lt]
      rcases hsr with h1s | hm1s
      · have hgtK : K0 < pos r 0 := by rw [hpos_r0, h1s, one_mul]; linarith
        have hltK : pos o 0 < K0 := by nlinarith
        rcases hext with hlt | hgt
        · exfalso; linarith [hlt o hro.symm]
        · have h1' := hgt j hjr; rw [hposC j h1 h2, hpos_r0, h1s, one_mul] at h1'
          have h2' := hgt j' hj'r; rw [hposC j' hj1 hj2, hj0, hpos_r0, h1s, one_mul] at h2'
          constructor <;> linarith
      · have hltK : pos r 0 < K0 := by rw [hpos_r0, hm1s]; linarith
        have hgtK : K0 < pos o 0 := by nlinarith
        rcases hext with hlt | hgt
        · have h1' := hlt j hjr; rw [hposC j h1 h2, hpos_r0, hm1s] at h1'
          have h2' := hlt j' hj'r; rw [hposC j' hj1 hj2, hj0, hpos_r0, hm1s] at h2'
          constructor <;> linarith
        · exfalso; linarith [hgt o hro.symm]
  · rintro ⟨hvis, hbound⟩
    refine ⟨fun j hjr u hur huj hmem => ?_, ?_⟩
    · by_cases hjo : j = o
      · subst hjo
        have hu1 : u ≠ a := by rcases hr with rfl | rfl; exact hur; simpa [o, hba] using huj
        have hu2 : u ≠ b := by rcases hr with rfl | rfl; simpa [o] using huj; exact hur
        obtain ⟨β, _, _, hcoord⟩ := openSeg_coord hmem
        have hc1 := hcoord 1
        rw [show pos r 1 = x by rcases hr with rfl | rfl <;> [exact ha1; exact hb1],
          hpos_o1, hposC u hu1 hu2] at hc1
        linarith [hC₀ u hu1 hu2]
      · have hj1 : j ≠ a := by rcases hr with rfl | rfl; exact hjr; simpa [o, hba] using hjo
        have hj2 : j ≠ b := by rcases hr with rfl | rfl; simpa [o] using hjo; exact hjr
        by_cases huo : u = o
        · subst huo
          obtain ⟨β, hβ0, hβ1, hcoord⟩ := openSeg_coord hmem
          have hc1 := hcoord 1
          rw [show pos r 1 = x by rcases hr with rfl | rfl <;> [exact ha1; exact hb1],
            hpos_o1, hposC j hj1 hj2] at hc1
          nlinarith [hC₀ j hj1 hj2]
        · have hu1 : u ≠ a := by rcases hr with rfl | rfl; exact hur; simpa [o, hba] using huo
          have hu2 : u ≠ b := by rcases hr with rfl | rfl; simpa [o] using huo; exact hur
          rw [hpos_r, hposC j hj1 hj2, hposC u hu1 hu2] at hmem
          rcases hr with rfl | rfl
          · simp only [↓reduceIte] at hmem; exact hvis j hj1 hj2 u hu1 hu2 huj hmem
          · simp only [hba, ↓reduceIte] at hmem
            obtain ⟨j', hj1', hj2', hj0, hj1''⟩ := hC₀_sym j hj1 hj2
            obtain ⟨u', hu1', hu2', hu0, hu1''⟩ := hC₀_sym u hu1 hu2
            have huj' : u' ≠ j' := by
              intro heq; apply huj; apply hp₀; ext m; fin_cases m
              · have h0 : p₀ u' 0 = p₀ j' 0 := by rw [heq]
                change p₀ u 0 = p₀ j 0; linarith
              · have h1' : p₀ u' 1 = p₀ j' 1 := by rw [heq]
                change p₀ u 1 = p₀ j 1; linarith
            exact hvis j' hj1' hj2' u' hu1' hu2' huj'
              (openSegment_reflect0 (by simp; ring) (by simp) hj0 hj1'' hu0 hu1'' hmem)
    · rcases hsr with h1s | hm1s
      · right; intro j hjr
        have hgtK : K0 < pos r 0 := by rw [hpos_r0, h1s, one_mul]; linarith
        by_cases hjo : j = o
        · subst hjo; have : pos o 0 < K0 := by nlinarith
          linarith
        · have hj1 : j ≠ a := by rcases hr with rfl | rfl; exact hjr; simpa [o, hba] using hjo
          have hj2 : j ≠ b := by rcases hr with rfl | rfl; simpa [o] using hjo; exact hjr
          rw [hposC j hj1 hj2, hpos_r0, h1s, one_mul]
          linarith [(abs_lt.1 (hbound j hj1 hj2)).2]
      · left; intro j hjr
        have hltK : pos r 0 < K0 := by rw [hpos_r0, hm1s]; linarith
        by_cases hjo : j = o
        · subst hjo; have : K0 < pos o 0 := by nlinarith
          linarith
        · have hj1 : j ≠ a := by rcases hr with rfl | rfl; exact hjr; simpa [o, hba] using hjo
          have hj2 : j ≠ b := by rcases hr with rfl | rfl; simpa [o] using hjo; exact hjr
          rw [hposC j hj1 hj2, hpos_r0, hm1s]
          linarith [(abs_lt.1 (hbound j hj1 hj2)).1]

open Classical in
noncomputable def PhaseTwo.Reg3Ph {n : ℕ} (rule : Rule n) (x K0 D : ℝ) (mStar : ℕ)
    (r : Fin n) (g : GS n (Fin 6)) : Prop :=
  match g.ph r with
  | .idle => ∃ k ≤ mStar, |g.pos r 0 - K0| = (2 : ℝ) ^ k * D
  | .moving y =>
      y 1 = x ∧ AwayFrom K0 (g.pos r 0) (y 0) ∧
      ∃ k ≤ mStar, |y 0 - K0| = (2 : ℝ) ^ k * D
  | .looked Fr _ cf =>
      let out := rule (oview .unlimited (opaqueSight n) Fr cf r)
      (∃ k ≤ mStar, |g.pos r 0 - K0| = (2 : ℝ) ^ k * D) ∧
      ((out.1 = candidate ∧ (Fr.toGlobal out.2) 1 = x ∧
        AwayFrom K0 (g.pos r 0) ((Fr.toGlobal out.2) 0) ∧
        ∃ k ≤ mStar, |(Fr.toGlobal out.2) 0 - K0| = (2 : ℝ) ^ k * D) ∨
       (out.1 = symmetry ∧ Fr.toGlobal out.2 = g.pos r ∧ |g.pos r 0 - K0| = (2 : ℝ) ^ mStar * D))

open Classical in
noncomputable def PhaseTwo.Reg3Inv {n : ℕ} (rule : Rule n) (p₀ : Config n) (a b : Fin n)
    (x K0 D : ℝ) (mStar : ℕ) (g : GS n (Fin 6)) : Prop :=
  (∀ j, j ≠ a → j ≠ b → g.pos j = p₀ j ∧ g.lt j = off ∧ NoopPh rule g j) ∧
  g.pos a 1 = x ∧ g.pos b 1 = x ∧
  g.lt a = candidate ∧ g.lt b = candidate ∧
  AwayFrom K0 (p₀ a 0) (g.pos a 0) ∧ AwayFrom K0 (p₀ b 0) (g.pos b 0) ∧
  |g.pos a 0 - K0| ≤ (2 : ℝ) ^ mStar * D ∧ |g.pos b 0 - K0| ≤ (2 : ℝ) ^ mStar * D ∧
  Reg3Ph rule x K0 D mStar a g ∧ Reg3Ph rule x K0 D mStar b g

open Classical in
theorem PhaseTwo.reg3_to_Sym1Inv {n : ℕ} (form : PatternRule) (F : Multiset P)
    {p₀ : Config n} {a b : Fin n} {x K0 D : ℝ} {mStar : ℕ}
    (hab : a ≠ b) (hD : 0 < D)
    {g : GS n (Fin 6)}
    (hC : ∀ j, j ≠ a → j ≠ b → g.pos j = p₀ j ∧ g.lt j = off ∧ NoopPh (runRule phaseTwoRule form F) g j)
    (ha1 : g.pos a 1 = x) (hb1 : g.pos b 1 = x)
    (hlb : g.lt b = candidate)
    (hopp : (g.pos a 0 - K0) * (g.pos b 0 - K0) < 0)
    (haD : |g.pos a 0 - K0| = (2 : ℝ) ^ mStar * D)
    (hbD : |g.pos b 0 - K0| ≤ (2 : ℝ) ^ mStar * D)
    (hphb : Reg3Ph (runRule phaseTwoRule form F) x K0 D mStar b g) :
    Sym1Inv (runRule phaseTwoRule form F) p₀ a b x K0 (g.pos a 0)
      { pos := g.pos
        lt := Function.update g.lt a symmetry
        ph := Function.update g.ph a (GPh.moving (g.pos a)) } := by
  have hba : b ≠ a := Ne.symm hab
  have ha0_ne : g.pos a 0 ≠ K0 := fun h => by rw [h, sub_self, zero_mul] at hopp; exact lt_irrefl _ hopp
  have hb0_ne : g.pos b 0 ≠ K0 := fun h => by rw [h, sub_self, mul_zero] at hopp; exact lt_irrefl _ hopp
  refine ⟨by ext m; fin_cases m <;> [rfl; exact ha1],
    by simp [Function.update_self],
    by simp [NoopPh, Function.update_self],
    hb1, by linarith, by rw [haD]; exact hbD,
    Or.inl (by simp [Function.update_of_ne hba, hlb]),
    fun j h1 h2 => ⟨(hC j h1 h2).1, by simp [Function.update_of_ne h1, (hC j h1 h2).2.1],
      by simpa [NoopPh, Function.update_of_ne h1] using (hC j h1 h2).2.2⟩, ?_⟩
  simp only [Function.update_of_ne hba]
  cases hpb_eq : g.ph b with
  | idle => trivial
  | moving y =>
    rw [Reg3Ph, hpb_eq] at hphb
    obtain ⟨hy1, hawy, k, hk, hyk⟩ := hphb
    have hy_le : |y 0 - K0| ≤ |g.pos a 0 - K0| := by
      rw [hyk, haD]
      have hpow_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ mStar := pow_le_pow_right₀ (by norm_num) hk
      nlinarith
    have hy_opp : (y 0 - K0) * (g.pos a 0 - K0) < 0 := by
      have hsb := (awayFrom_K0_dist hawy).2 hb0_ne
      have h1 : (y 0 - K0) * (g.pos b 0 - K0) * ((g.pos a 0 - K0) * (g.pos b 0 - K0)) < 0 :=
        mul_neg_of_pos_of_neg hsb hopp
      have h2 : (y 0 - K0) * (g.pos b 0 - K0) * ((g.pos a 0 - K0) * (g.pos b 0 - K0)) =
          ((y 0 - K0) * (g.pos a 0 - K0)) * (g.pos b 0 - K0) ^ 2 := by ring
      rw [h2] at h1
      have hsq : 0 < (g.pos b 0 - K0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hb0_ne)
      nlinarith
    exact ⟨fun h => absurd (hlb.symm.trans h) (by decide), hy1, hy_opp, hy_le⟩
  | looked Fr' τ' cf' =>
    rw [Reg3Ph, hpb_eq] at hphb
    rcases hphb.2 with ⟨ho1, ho2_1, hawo, k, hk, hyk⟩ | ⟨ho1, ho2, hbD_eq⟩
    · left
      have hy_le : |(Fr'.toGlobal (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr' cf' b)).2) 0 - K0| ≤ |g.pos a 0 - K0| := by
        rw [hyk, haD]
        have hpow_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ mStar := pow_le_pow_right₀ (by norm_num) hk
        nlinarith
      have hy_opp : ((Fr'.toGlobal (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr' cf' b)).2) 0 - K0) * (g.pos a 0 - K0) < 0 := by
        have hsb := (awayFrom_K0_dist hawo).2 hb0_ne
        have h1 : ((Fr'.toGlobal (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr' cf' b)).2) 0 - K0) * (g.pos b 0 - K0) *
            ((g.pos a 0 - K0) * (g.pos b 0 - K0)) < 0 := mul_neg_of_pos_of_neg hsb hopp
        have h2 : ((Fr'.toGlobal (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr' cf' b)).2) 0 - K0) * (g.pos b 0 - K0) *
            ((g.pos a 0 - K0) * (g.pos b 0 - K0)) =
            (((Fr'.toGlobal (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr' cf' b)).2) 0 - K0) * (g.pos a 0 - K0)) *
            (g.pos b 0 - K0) ^ 2 := by ring
        rw [h2] at h1
        have hsq : 0 < (g.pos b 0 - K0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hb0_ne)
        nlinarith
      exact ⟨hlb, ho1, ho2_1, hy_opp, hy_le⟩
    · right
      have hb_mir : g.pos b 0 = 2 * K0 - g.pos a 0 := by
        have heq : |g.pos b 0 - K0| = |g.pos a 0 - K0| := hbD_eq.trans haD.symm
        rcases abs_eq_abs.1 heq with h1 | h2
        · exfalso; rw [h1] at hopp; nlinarith [sq_nonneg (g.pos a 0 - K0)]
        · linarith
      exact ⟨ho1, hb_mir, ho2⟩

open Classical in
theorem PhaseTwo.step_reg3Inv_progress {n : ℕ} {rule : Rule n} {p₀ : Config n} {a b : Fin n}
    {x K0 D : ℝ} {mStar : ℕ} (hab : a ≠ b) (hD_pos : 0 < D)
    {st : GS n (Fin 6)} (hst : Reg3Inv rule p₀ a b x K0 D mStar st)
    (Fr : Fin n → Frame) (tr : Fin n → ℝ) (i : Fin n) (q : P) :
    Reg3Inv rule p₀ a b x K0 D mStar (gstep .unlimited (opaqueSight n) .rigid rule st Fr tr (.progress i q)) := by
  have hba : b ≠ a := Ne.symm hab
  obtain ⟨hC, ha1s, hb1s, hlas, hlbs, hawa, hawb, haD, hbD, hpha, hphb⟩ := hst
  have hst0 : Reg3Inv rule p₀ a b x K0 D mStar st :=
    ⟨hC, ha1s, hb1s, hlas, hlbs, hawa, hawb, haD, hbD, hpha, hphb⟩
  dsimp [gstep]
  cases hpi : st.ph i with
  | idle => exact hst0
  | looked _ _ _ => exact hst0
  | moving y =>
    dsimp only; split_ifs with hq
    · by_cases hia : i = a
      · subst hia; rw [Reg3Ph, hpi] at hpha
        obtain ⟨hy1, hawy, k, hk, hyk⟩ := hpha
        obtain ⟨α, β, hα, hβ, hab', rfl⟩ := hq
        have hq1 : ((α • st.pos i + β • y) : P) 1 = x := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha1s, hy1]; rw [← add_mul, hab', one_mul]
        obtain ⟨haw1, haw2⟩ := awayFrom_seg hawy α β hα hβ hab'
          (by change ((α • st.pos i + β • y) : P) 0 = α * st.pos i 0 + β * y 0; simp)
        have hqD : |((α • st.pos i + β • y) : P) 0 - K0| ≤ (2 : ℝ) ^ mStar * D := by
          have h1 := (awayFrom_K0_dist haw2).1
          rw [hyk] at h1
          have hpow_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ mStar := pow_le_pow_right₀ (by norm_num) hk
          nlinarith
        refine ⟨fun j h1 h2 => ⟨by simp [Function.update_of_ne h1, (hC j h1 h2).1], (hC j h1 h2).2.1,
            by simpa [NoopPh, Function.update_of_ne h1] using (hC j h1 h2).2.2⟩,
          by simp only [Function.update_self, hq1], by simp [Function.update_of_ne hba, hb1s],
          hlas, hlbs, by simp only [Function.update_self]; exact awayFrom_trans hawa haw1,
          by simp [Function.update_of_ne hba, hawb], by simp only [Function.update_self]; exact hqD,
          by simp [Function.update_of_ne hba, hbD],
          by simp only [Reg3Ph, hpi, Function.update_self]; exact ⟨hy1, haw2, k, hk, hyk⟩,
          by simpa [Reg3Ph, Function.update_of_ne hba] using hphb⟩
      · by_cases hib : i = b
        · subst hib; rw [Reg3Ph, hpi] at hphb
          obtain ⟨hy1, hawy, k, hk, hyk⟩ := hphb
          obtain ⟨α, β, hα, hβ, hab', rfl⟩ := hq
          have hq1 : ((α • st.pos i + β • y) : P) 1 = x := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb1s, hy1]; rw [← add_mul, hab', one_mul]
          obtain ⟨haw1, haw2⟩ := awayFrom_seg hawy α β hα hβ hab'
            (by change ((α • st.pos i + β • y) : P) 0 = α * st.pos i 0 + β * y 0; simp)
          have hqD : |((α • st.pos i + β • y) : P) 0 - K0| ≤ (2 : ℝ) ^ mStar * D := by
            have h1 := (awayFrom_K0_dist haw2).1
            rw [hyk] at h1
            have hpow_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ mStar := pow_le_pow_right₀ (by norm_num) hk
            nlinarith
          refine ⟨fun j h1 h2 => ⟨by simp [Function.update_of_ne h2, (hC j h1 h2).1], (hC j h1 h2).2.1,
              by simpa [NoopPh, Function.update_of_ne h2] using (hC j h1 h2).2.2⟩,
            by simp [Function.update_of_ne hab, ha1s], by simp only [Function.update_self, hq1],
            hlas, hlbs, by simp [Function.update_of_ne hab, hawa],
            by simp only [Function.update_self]; exact awayFrom_trans hawb haw1,
            by simp [Function.update_of_ne hab, haD], by simp only [Function.update_self]; exact hqD,
            by simpa [Reg3Ph, Function.update_of_ne hab] using hpha,
            by simp only [Reg3Ph, hpi, Function.update_self]; exact ⟨hy1, haw2, k, hk, hyk⟩⟩
        · have hig := hC i hia hib
          have hy : y = p₀ i := by simpa [NoopPh, hpi, hig.1] using hig.2.2
          subst hy; rw [hig.1, segment_same, Set.mem_singleton_iff] at hq; subst hq
          have hupd : Function.update st.pos i (p₀ i) = st.pos := by rw [← hig.1]; exact Function.update_eq_self _ _
          simp only [hupd]; exact hst0
    · exact hst0

open Classical in
theorem PhaseTwo.step_reg3Inv_arrive {n : ℕ} {rule : Rule n} {p₀ : Config n} {a b : Fin n}
    {x K0 D : ℝ} {mStar : ℕ} (hab : a ≠ b) (hD_pos : 0 < D)
    {st : GS n (Fin 6)} (hst : Reg3Inv rule p₀ a b x K0 D mStar st)
    (Fr : Fin n → Frame) (tr : Fin n → ℝ) (i : Fin n) :
    Reg3Inv rule p₀ a b x K0 D mStar (gstep .unlimited (opaqueSight n) .rigid rule st Fr tr (.arrive i)) := by
  have hba : b ≠ a := Ne.symm hab
  obtain ⟨hC, ha1s, hb1s, hlas, hlbs, hawa, hawb, haD, hbD, hpha, hphb⟩ := hst
  have hst0 : Reg3Inv rule p₀ a b x K0 D mStar st :=
    ⟨hC, ha1s, hb1s, hlas, hlbs, hawa, hawb, haD, hbD, hpha, hphb⟩
  dsimp [gstep]
  cases hpi : st.ph i with
  | idle => exact hst0
  | looked _ _ _ => exact hst0
  | moving y =>
    by_cases hia : i = a
    · subst hia; rw [Reg3Ph, hpi] at hpha
      obtain ⟨hy1, hawy, k, hk, hyk⟩ := hpha
      have hyD : |y 0 - K0| ≤ (2 : ℝ) ^ mStar * D := by
        rw [hyk]; have hpow_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ mStar := pow_le_pow_right₀ (by norm_num) hk; nlinarith
      refine ⟨fun j h1 h2 => ⟨by simp [Function.update_of_ne h1, (hC j h1 h2).1], (hC j h1 h2).2.1,
          by simpa [NoopPh, Function.update_of_ne h1] using (hC j h1 h2).2.2⟩,
        by simp [Function.update_self, hy1], by simp [Function.update_of_ne hba, hb1s],
        hlas, hlbs, by simp only [Function.update_self]; exact awayFrom_trans hawa hawy,
        by simp [Function.update_of_ne hba, hawb], by simp [Function.update_self, hyD],
        by simp [Function.update_of_ne hba, hbD],
        by simp only [Reg3Ph, Function.update_self]; exact ⟨k, hk, hyk⟩,
        by simpa [Reg3Ph, Function.update_of_ne hba] using hphb⟩
    · by_cases hib : i = b
      · subst hib; rw [Reg3Ph, hpi] at hphb
        obtain ⟨hy1, hawy, k, hk, hyk⟩ := hphb
        have hyD : |y 0 - K0| ≤ (2 : ℝ) ^ mStar * D := by
          rw [hyk]; have hpow_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ mStar := pow_le_pow_right₀ (by norm_num) hk; nlinarith
        refine ⟨fun j h1 h2 => ⟨by simp [Function.update_of_ne h2, (hC j h1 h2).1], (hC j h1 h2).2.1,
            by simpa [NoopPh, Function.update_of_ne h2] using (hC j h1 h2).2.2⟩,
          by simp [Function.update_of_ne hab, ha1s], by simp [Function.update_self, hy1],
          hlas, hlbs, by simp [Function.update_of_ne hab, hawa],
          by simp only [Function.update_self]; exact awayFrom_trans hawb hawy,
          by simp [Function.update_of_ne hab, haD], by simp [Function.update_self, hyD],
          by simpa [Reg3Ph, Function.update_of_ne hab] using hpha,
          by simp only [Reg3Ph, Function.update_self]; exact ⟨k, hk, hyk⟩⟩
      · have hig := hC i hia hib
        have hy : y = p₀ i := by simpa [NoopPh, hpi, hig.1] using hig.2.2
        subst hy
        have hupd : Function.update st.pos i (p₀ i) = st.pos := by rw [← hig.1]; exact Function.update_eq_self _ _
        refine ⟨fun j h1 h2 => ?_, by simp [hupd, ha1s], by simp [hupd, hb1s], hlas, hlbs,
          by simp [hupd, hawa], by simp [hupd, hawb], by simp [hupd, haD], by simp [hupd, hbD],
          by simpa [Reg3Ph, hupd, Function.update_of_ne (Ne.symm hia)] using hpha,
          by simpa [Reg3Ph, hupd, Function.update_of_ne (Ne.symm hib)] using hphb⟩
        by_cases hji : j = i
        · subst hji; exact ⟨by simp [hupd, hig.1], hig.2.1, by simp [NoopPh, Function.update_self]⟩
        · exact ⟨by simp [hupd, (hC j h1 h2).1], (hC j h1 h2).2.1,
            by simpa [NoopPh, hupd, Function.update_of_ne hji] using (hC j h1 h2).2.2⟩

open Classical in
theorem PhaseTwo.step_reg3Inv {n : ℕ} (form : PatternRule) (F : Multiset P)
    (hF : 2 < F.card) (hcard : F.card = n)
    {g : ℕ → GS n (Fin 6)} {fr : ℕ → Fin n → Frame} {tr : ℕ → Fin n → ℝ} {ev : ℕ → Ev n P}
    (hrun : OpaqueRun (runRule phaseTwoRule form F) g fr tr ev) (hax : OneAxis fr)
    {p₀ : Config n} {a b k₀ : Fin n} {x x' K0 D : ℝ} {mStar : ℕ}
    (hp₀ : Function.Injective p₀) (hab : a ≠ b) (hka : k₀ ≠ a) (hkb : k₀ ≠ b) (hx' : x < x')
    (hC₀ : ∀ j, j ≠ a → j ≠ b → x' ≤ p₀ j 1)
    (hL'_ne : ∃ u, u ≠ a ∧ u ≠ b ∧ p₀ u 1 = x')
    (hK0 : K0 = (∑ j ∈ Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x'), p₀ j 0) /
      ((Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x')).card : ℝ))
    (hopp0 : (p₀ a 0 - K0) * (p₀ b 0 - K0) < 0)
    (hD_pos : 0 < D) (hDa : |p₀ a 0 - K0| = D) (hDb : |p₀ b 0 - K0| = D)
    (hH_eq : halfNormSet (((Finset.univ.erase a).erase b).image p₀) x x' K0 (if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1) =
      halfNormSet (((Finset.univ.erase a).erase b).image p₀) x x' K0 (-(if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1)))
    (hk0 : p₀ k₀ 0 = K0) (hk_min : ∀ j, j ≠ a → j ≠ b → p₀ j 0 = K0 → p₀ k₀ 1 ≤ p₀ j 1)
    (hC₀_sym : ∀ j, j ≠ a → j ≠ b → ∃ j', j' ≠ a ∧ j' ≠ b ∧ p₀ j' 0 = 2 * K0 - p₀ j 0 ∧ p₀ j' 1 = p₀ j 1)
    (hGood : GoodAt p₀ a b x K0 D (if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1) mStar)
    (hMin : ∀ m < mStar, ¬ GoodAt p₀ a b x K0 D (if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1) m)
    {t₀ s : ℕ} (hs : t₀ ≤ s)
    (hno : ¬ ∃ t ≥ t₀, Leader (g t) ∧ PendingNoops (runRule phaseTwoRule form F) (g t))
    (hst : Reg3Inv (runRule phaseTwoRule form F) p₀ a b x K0 D mStar (g s)) :
    Reg3Inv (runRule phaseTwoRule form F) p₀ a b x K0 D mStar (g (s + 1)) := by
  have hba : b ≠ a := Ne.symm hab
  have hC₀_ba : ∀ j, j ≠ b → j ≠ a → x' ≤ p₀ j 1 := fun j h1 h2 => hC₀ j h2 h1
  have hL'_ba : ∃ u, u ≠ b ∧ u ≠ a ∧ p₀ u 1 = x' := by obtain ⟨u, h1, h2, h3⟩ := hL'_ne; exact ⟨u, h2, h1, h3⟩
  have hK0_ba : K0 = (∑ j ∈ Finset.univ.filter (fun j => j ≠ b ∧ j ≠ a ∧ p₀ j 1 = x'), p₀ j 0) /
      ((Finset.univ.filter (fun j => j ≠ b ∧ j ≠ a ∧ p₀ j 1 = x')).card : ℝ) := by
    have hfilt : Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x') =
        Finset.univ.filter (fun j => j ≠ b ∧ j ≠ a ∧ p₀ j 1 = x') := by
      ext j; simp [and_left_comm, and_comm]
    rw [hK0, hfilt]
  have herase_comm : ((Finset.univ.erase b).erase a : Finset (Fin n)) = (Finset.univ.erase a).erase b := by
    ext j; simp [and_comm]
  have hs_pm : (if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1) = 1 ∨
      (if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1) = -1 := by
    by_cases h : p₀ a 0 < p₀ b 0 <;> simp [h]
  obtain ⟨hC, ha1s, hb1s, hlas, hlbs, hawa, hawb, haD, hbD, hpha, hphb⟩ := hst
  have hst0 : Reg3Inv (runRule phaseTwoRule form F) p₀ a b x K0 D mStar (g s) :=
    ⟨hC, ha1s, hb1s, hlas, hlbs, hawa, hawb, haD, hbD, hpha, hphb⟩
  obtain ⟨hopp, hne0, hdir_a, hdir_b⟩ := hopp_of_awayFrom hopp0 hawa hawb
  have hbc_a : BothCand p₀ a b x (g s) := ⟨ha1s, hb1s, hne0, hlas, hlbs, fun j h1 h2 => ⟨(hC j h1 h2).1, (hC j h1 h2).2.1⟩⟩
  have hbc_b : BothCand p₀ b a x (g s) := ⟨hb1s, ha1s, hne0.symm, hlbs, hlas, fun j h1 h2 => ⟨(hC j h2 h1).1, (hC j h2 h1).2.1⟩⟩
  have hpos_of_dist : ∀ (r : Fin n) (hr : r = a ∨ r = b) (k : ℕ),
      |(g s).pos r 0 - K0| = (2 : ℝ) ^ k * D →
      (g s).pos r 0 = K0 + (if r = a then (if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1)
        else -(if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1)) * ((2 : ℝ) ^ k * D) := by
    intro r hr k hk
    rcases hr with rfl | rfl
    · simp only [↓reduceIte]
      by_cases hlt : p₀ r 0 < p₀ b 0
      · rw [if_pos hlt]
        have hltK : p₀ r 0 < K0 := by nlinarith
        have : (g s).pos r 0 < K0 := by
          have := (awayFrom_K0_dist hawa).2 (ne_of_lt hltK); nlinarith
        rw [abs_of_neg (sub_neg.2 this)] at hk; linarith
      · rw [if_neg hlt]
        have hgtK : K0 < p₀ r 0 := by nlinarith
        have : K0 < (g s).pos r 0 := by
          have := (awayFrom_K0_dist hawa).2 (ne_of_gt hgtK); nlinarith
        rw [abs_of_pos (sub_pos.2 this)] at hk; linarith
    · simp only [hba, ↓reduceIte]
      by_cases hlt : p₀ a 0 < p₀ r 0
      · rw [if_pos hlt]
        have hgtK : K0 < p₀ r 0 := by nlinarith
        have : K0 < (g s).pos r 0 := by
          have := (awayFrom_K0_dist hawb).2 (ne_of_gt hgtK); nlinarith
        rw [abs_of_pos (sub_pos.2 this)] at hk; linarith
      · rw [if_neg hlt]
        have hltK : p₀ r 0 < K0 := by nlinarith
        have : (g s).pos r 0 < K0 := by
          have := (awayFrom_K0_dist hawb).2 (ne_of_lt hltK); nlinarith
        rw [abs_of_neg (sub_neg.2 this)] at hk; linarith
  rw [hrun.step s]
  cases he : ev s with
  | idle => exact hst0
  | look i =>
    dsimp [gstep]
    cases hpi : (g s).ph i with
    | looked _ _ _ => exact hst0
    | moving _ => exact hst0
    | idle =>
      by_cases hia : i = a
      · subst hia; rw [Reg3Ph, hpi] at hpha
        obtain ⟨k, hk_le, hk_eq⟩ := hpha
        refine ⟨fun j h1 h2 => ⟨(hC j h1 h2).1, (hC j h1 h2).2.1, by simpa [NoopPh, Function.update_of_ne h1] using (hC j h1 h2).2.2⟩,
          ha1s, hb1s, hlas, hlbs, hawa, hawb, haD, hbD, ?_, by simpa [Reg3Ph, Function.update_of_ne hba] using hphb⟩
        simp only [Reg3Ph, Function.update_self]
        refine ⟨⟨k, hk_le, hk_eq⟩, ?_⟩
        have hv := cand_view_r form F hF hcard hp₀ hab hx' hC₀ hL'_ne hK0 hbc_a (hax s i)
        rw [if_neg (not_le_of_gt hopp)] at hv
        by_cases hcl : |(g s).pos i 0 - K0| < |(g s).pos b 0 - K0|
        · rw [if_pos hcl] at hv
          left; exact ⟨hv.1, by rw [hv.2]; exact ha1s, by rw [hv.2]; exact Or.inr (Or.inr rfl), k, hk_le, by rw [hv.2]; exact hk_eq⟩
        · rw [if_neg hcl] at hv
          have hiff := goodAt_iff_hfe hp₀ hab hx' hC₀ hC₀_sym hD_pos hs_pm ha1s hb1s
            (fun j h1 h2 => (hC j h1 h2).1) hopp (Or.inl rfl) (hpos_of_dist i (Or.inl rfl) k hk_eq)
          rcases eq_or_lt_of_le hk_le with rfl | hk_lt
          · have hfe := hiff.2 hGood
            rw [if_pos hfe, hdir_a, if_pos hH_eq, if_pos ⟨k₀, hka, hkb, hk0⟩] at hv
            right; exact ⟨hv.1, hv.2, hk_eq⟩
          · have hnot_fe : ¬ ((∀ j, j ≠ i → SeesOpaque (g s).pos i j) ∧
                ((∀ j, j ≠ i → (g s).pos i 0 < (g s).pos j 0) ∨ (∀ j, j ≠ i → (g s).pos j 0 < (g s).pos i 0))) :=
              fun h => hMin k hk_lt (hiff.1 h)
            rw [if_neg hnot_fe] at hv
            have hvda := vert_double_arith hne0 (le_of_not_gt hcl)
            left; refine ⟨hv.1, by rw [hv.2]; simp, by rw [hv.2]; simp only [Matrix.cons_val_zero]; exact hvda.2.2.2,
              k + 1, by omega, ?_⟩
            rw [hv.2]; simp only [Matrix.cons_val_zero]; rw [hvda.2.1, hk_eq, pow_succ]; ring
      · by_cases hib : i = b
        · subst hib; rw [Reg3Ph, hpi] at hphb
          obtain ⟨k, hk_le, hk_eq⟩ := hphb
          refine ⟨fun j h1 h2 => ⟨(hC j h1 h2).1, (hC j h1 h2).2.1, by simpa [NoopPh, Function.update_of_ne h2] using (hC j h1 h2).2.2⟩,
            ha1s, hb1s, hlas, hlbs, hawa, hawb, haD, hbD, by simpa [Reg3Ph, Function.update_of_ne hab] using hpha, ?_⟩
          simp only [Reg3Ph, Function.update_self]
          refine ⟨⟨k, hk_le, hk_eq⟩, ?_⟩
          have hv := cand_view_r form F hF hcard hp₀ hba hx' hC₀_ba hL'_ba hK0_ba hbc_b (hax s i)
          rw [if_neg (not_le_of_gt (by linarith))] at hv
          by_cases hcl : |(g s).pos i 0 - K0| < |(g s).pos a 0 - K0|
          · rw [if_pos hcl] at hv
            left; exact ⟨hv.1, by rw [hv.2]; exact hb1s, by rw [hv.2]; exact Or.inr (Or.inr rfl), k, hk_le, by rw [hv.2]; exact hk_eq⟩
          · rw [if_neg hcl] at hv
            have hiff := goodAt_iff_hfe hp₀ hab hx' hC₀ hC₀_sym hD_pos hs_pm ha1s hb1s
              (fun j h1 h2 => (hC j h1 h2).1) hopp (Or.inr rfl) (hpos_of_dist i (Or.inr rfl) k hk_eq)
            rcases eq_or_lt_of_le hk_le with rfl | hk_lt
            · have hfe := hiff.2 hGood
              rw [if_pos hfe, herase_comm, hdir_b, neg_neg, if_pos hH_eq.symm, if_pos ⟨k₀, hkb, hka, hk0⟩] at hv
              right; exact ⟨hv.1, hv.2, hk_eq⟩
            · have hnot_fe : ¬ ((∀ j, j ≠ i → SeesOpaque (g s).pos i j) ∧
                  ((∀ j, j ≠ i → (g s).pos i 0 < (g s).pos j 0) ∨ (∀ j, j ≠ i → (g s).pos j 0 < (g s).pos i 0))) :=
                fun h => hMin k hk_lt (hiff.1 h)
              rw [if_neg hnot_fe] at hv
              have hvda := vert_double_arith hne0.symm (le_of_not_gt hcl)
              left; refine ⟨hv.1, by rw [hv.2]; simp, by rw [hv.2]; simp only [Matrix.cons_val_zero]; exact hvda.2.2.2,
                k + 1, by omega, ?_⟩
              rw [hv.2]; simp only [Matrix.cons_val_zero]; rw [hvda.2.1, hk_eq, pow_succ]; ring
        · refine ⟨fun j h1 h2 => ?_, ha1s, hb1s, hlas, hlbs, hawa, hawb, haD, hbD,
            by simpa [Reg3Ph, Function.update_of_ne (Ne.symm hia)] using hpha,
            by simpa [Reg3Ph, Function.update_of_ne (Ne.symm hib)] using hphb⟩
          by_cases hji : j = i
          · subst hji
            refine ⟨(hC j h1 h2).1, (hC j h1 h2).2.1, ?_⟩
            simp only [NoopPh, Function.update_self, (hC j h1 h2).1, (hC j h1 h2).2.1]
            rw [cand_view_C0 form F hF hp₀ hx' hC₀ hbc_a (hax s j) h1 h2]
            exact ⟨rfl, (fr s j).toGlobal_toLocal _⟩
          · exact ⟨(hC j h1 h2).1, (hC j h1 h2).2.1, by simpa [NoopPh, Function.update_of_ne hji] using (hC j h1 h2).2.2⟩
  | compute i =>
    dsimp [gstep]
    cases hpi : (g s).ph i with
    | idle => exact hst0
    | moving _ => exact hst0
    | looked Fr τ cf =>
      by_cases hia : i = a
      · subst hia; rw [Reg3Ph, hpi] at hpha
        rcases hpha.2 with ⟨ho1, ho2_1, hawo, k, hk, hyk⟩ | ⟨ho1, ho2, haD_eq⟩
        · refine ⟨fun j h1 h2 => ⟨(hC j h1 h2).1, by simp [Function.update_of_ne h1, (hC j h1 h2).2.1],
              by simpa [NoopPh, Function.update_of_ne h1] using (hC j h1 h2).2.2⟩,
            ha1s, hb1s, by simp [Function.update_self, ho1], by simp [Function.update_of_ne hba, hlbs],
            hawa, hawb, haD, hbD,
            by simp only [Reg3Ph, Function.update_self, moveTo]; exact ⟨ho2_1, hawo, k, hk, hyk⟩,
            by simpa [Reg3Ph, Function.update_of_ne hba] using hphb⟩
        · exfalso; apply hno
          have hsym1 : Sym1Inv (runRule phaseTwoRule form F) p₀ i b x K0 ((g s).pos i 0) (g (s + 1)) := by
            rw [hrun.step s, he]; dsimp [gstep]; rw [hpi]; simp only [moveTo, ho1, ho2]
            exact reg3_to_Sym1Inv form F hab hD_pos hC ha1s hb1s hlbs hopp haD_eq hbD hphb
          have hpos_a0 := hpos_of_dist i (Or.inl rfl) mStar haD_eq; simp only [↓reduceIte] at hpos_a0
          have hfull_a : ∀ j, j ≠ i → j ≠ b → ∀ l, l ≠ i → l ≠ b → l ≠ j →
              p₀ l ∉ openSegment ℝ !₂[(g s).pos i 0, x] (p₀ j) := by
            rw [hpos_a0]; exact hGood.1
          obtain ⟨t', ht', hl, hn⟩ := symOne_to_leader form F hF hcard hrun hax hp₀ hab hka hkb hx'
            hC₀ hL'_ne hK0 hk0 hk_min hC₀_sym hfull_a hsym1
          exact ⟨t', by omega, hl, hn⟩
      · by_cases hib : i = b
        · subst hib; rw [Reg3Ph, hpi] at hphb
          rcases hphb.2 with ⟨ho1, ho2_1, hawo, k, hk, hyk⟩ | ⟨ho1, ho2, hbD_eq⟩
          · refine ⟨fun j h1 h2 => ⟨(hC j h1 h2).1, by simp [Function.update_of_ne h2, (hC j h1 h2).2.1],
                by simpa [NoopPh, Function.update_of_ne h2] using (hC j h1 h2).2.2⟩,
              ha1s, hb1s, by simp [Function.update_of_ne hab, hlas], by simp [Function.update_self, ho1],
              hawa, hawb, haD, hbD,
              by simpa [Reg3Ph, Function.update_of_ne hab] using hpha,
              by simp only [Reg3Ph, Function.update_self, moveTo]; exact ⟨ho2_1, hawo, k, hk, hyk⟩⟩
          · exfalso; apply hno
            have hsym1 : Sym1Inv (runRule phaseTwoRule form F) p₀ i a x K0 ((g s).pos i 0) (g (s + 1)) := by
              rw [hrun.step s, he]; dsimp [gstep]; rw [hpi]; simp only [moveTo, ho1, ho2]
              exact reg3_to_Sym1Inv form F hba hD_pos (fun j h1 h2 => hC j h2 h1) hb1s ha1s hlas
                (by linarith) hbD_eq haD hpha
            have hpos_b0 := hpos_of_dist i (Or.inr rfl) mStar hbD_eq; simp only [hba, ↓reduceIte] at hpos_b0
            have hfull_b : ∀ j, j ≠ i → j ≠ a → ∀ l, l ≠ i → l ≠ a → l ≠ j →
                p₀ l ∉ openSegment ℝ !₂[(g s).pos i 0, x] (p₀ j) := by
              intro j h1 h2 l hl1 hl2 hlj hmem
              obtain ⟨j', hj1', hj2', hj0, hj1''⟩ := hC₀_sym j h2 h1
              obtain ⟨l', hl1', hl2', hl0, hl1''⟩ := hC₀_sym l hl2 hl1
              have hlj' : l' ≠ j' := by
                intro heq; apply hlj; apply hp₀; ext m; fin_cases m
                · have h0 : p₀ l' 0 = p₀ j' 0 := by rw [heq]
                  change p₀ l 0 = p₀ j 0; linarith
                · have h1' : p₀ l' 1 = p₀ j' 1 := by rw [heq]
                  change p₀ l 1 = p₀ j 1; linarith
              rw [hpos_b0] at hmem
              exact hGood.1 j' hj1' hj2' l' hl1' hl2' hlj'
                (openSegment_reflect0 (by simp; ring) (by simp) hj0 hj1'' hl0 hl1'' hmem)
            have hC₀_sym_ba : ∀ j, j ≠ i → j ≠ a → ∃ j', j' ≠ i ∧ j' ≠ a ∧ p₀ j' 0 = 2 * K0 - p₀ j 0 ∧ p₀ j' 1 = p₀ j 1 := by
              intro j h1 h2; obtain ⟨j', hj1, hj2, h0, h1'⟩ := hC₀_sym j h2 h1; exact ⟨j', hj2, hj1, h0, h1'⟩
            obtain ⟨t', ht', hl, hn⟩ := symOne_to_leader form F hF hcard hrun hax hp₀ hba hkb hka hx'
              hC₀_ba hL'_ba hK0_ba hk0 (fun j h1 h2 h0 => hk_min j h2 h1 h0) hC₀_sym_ba hfull_b hsym1
            exact ⟨t', by omega, hl, hn⟩
        · have hig := hC i hia hib
          have hno_i : (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr cf i)).1 = off ∧
              Fr.toGlobal (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) Fr cf i)).2 = p₀ i := by
            simpa [NoopPh, hpi, hig.1, hig.2.1] using hig.2.2
          refine ⟨fun j h1 h2 => ?_, ha1s, hb1s, by simp [Function.update_of_ne (Ne.symm hia), hlas],
            by simp [Function.update_of_ne (Ne.symm hib), hlbs], hawa, hawb, haD, hbD,
            by simpa [Reg3Ph, Function.update_of_ne (Ne.symm hia)] using hpha,
            by simpa [Reg3Ph, Function.update_of_ne (Ne.symm hib)] using hphb⟩
          by_cases hji : j = i
          · subst hji; exact ⟨hig.1, by simp [Function.update_self, hno_i.1],
              by simp [NoopPh, Function.update_self, moveTo, hno_i.2, hig.1]⟩
          · exact ⟨(hC j h1 h2).1, by simp [Function.update_of_ne hji, (hC j h1 h2).2.1],
              by simpa [NoopPh, Function.update_of_ne hji] using (hC j h1 h2).2.2⟩
  | progress i q => exact step_reg3Inv_progress hab hD_pos hst0 (fr s) (tr s) i q
  | arrive i => exact step_reg3Inv_arrive hab hD_pos hst0 (fr s) (tr s) i

open Classical in
theorem PhaseTwo.regime3_eq_to_leader {n : ℕ} (form : PatternRule) (F : Multiset P)
    (hF : 2 < F.card) (hcard : F.card = n)
    {g : ℕ → GS n (Fin 6)} {fr : ℕ → Fin n → Frame} {tr : ℕ → Fin n → ℝ} {ev : ℕ → Ev n P}
    (hrun : OpaqueRun (runRule phaseTwoRule form F) g fr tr ev) (hax : OneAxis fr)
    {p₀ : Config n} {a b k₀ : Fin n} {x x' K0 : ℝ}
    (hp₀ : Function.Injective p₀) (hab : a ≠ b) (hka : k₀ ≠ a) (hkb : k₀ ≠ b) (hx' : x < x')
    (ha1 : p₀ a 1 = x) (hb1 : p₀ b 1 = x)
    (hC₀ : ∀ j, j ≠ a → j ≠ b → x' ≤ p₀ j 1)
    (hL'_ne : ∃ u, u ≠ a ∧ u ≠ b ∧ p₀ u 1 = x')
    (hK0 : K0 = (∑ j ∈ Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x'), p₀ j 0) /
      ((Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x')).card : ℝ))
    (hopp0 : (p₀ a 0 - K0) * (p₀ b 0 - K0) < 0)
    (heq_dist : |p₀ a 0 - K0| = |p₀ b 0 - K0|)
    (hH_eq : halfNormSet (((Finset.univ.erase a).erase b).image p₀) x x' K0 (if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1) =
      halfNormSet (((Finset.univ.erase a).erase b).image p₀) x x' K0 (-(if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1)))
    (hk0 : p₀ k₀ 0 = K0) (hk_min : ∀ j, j ≠ a → j ≠ b → p₀ j 0 = K0 → p₀ k₀ 1 ≤ p₀ j 1)
    {t₀ : ℕ}
    (hpos0 : (g t₀).pos = p₀)
    (hla0 : (g t₀).lt a = candidate) (hlb0 : (g t₀).lt b = candidate)
    (hC_lt0 : ∀ j, j ≠ a → j ≠ b → (g t₀).lt j = off)
    (hnoop0 : PendingNoops (runRule phaseTwoRule form F) (g t₀)) :
    ∃ t ≥ t₀, Leader (g t) ∧ PendingNoops (runRule phaseTwoRule form F) (g t) := by
  have ha0_ne : p₀ a 0 ≠ K0 := fun h => by rw [h, sub_self, zero_mul] at hopp0; exact lt_irrefl _ hopp0
  set D := |p₀ a 0 - K0|
  have hD_pos : 0 < D := abs_pos.2 (sub_ne_zero.2 ha0_ne)
  have hDb : |p₀ b 0 - K0| = D := heq_dist.symm
  have hba : b ≠ a := Ne.symm hab
  have hC₀_ba : ∀ j, j ≠ b → j ≠ a → x' ≤ p₀ j 1 := fun j h1 h2 => hC₀ j h2 h1
  have hL'_ba : ∃ u, u ≠ b ∧ u ≠ a ∧ p₀ u 1 = x' := by obtain ⟨u, h1, h2, h3⟩ := hL'_ne; exact ⟨u, h2, h1, h3⟩
  have hK0_ba : K0 = (∑ j ∈ Finset.univ.filter (fun j => j ≠ b ∧ j ≠ a ∧ p₀ j 1 = x'), p₀ j 0) /
      ((Finset.univ.filter (fun j => j ≠ b ∧ j ≠ a ∧ p₀ j 1 = x')).card : ℝ) := by
    have hfilt : Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x') =
        Finset.univ.filter (fun j => j ≠ b ∧ j ≠ a ∧ p₀ j 1 = x') := by
      ext j; simp [and_left_comm, and_comm]
    rw [hK0, hfilt]
  have herase_comm : ((Finset.univ.erase b).erase a : Finset (Fin n)) = (Finset.univ.erase a).erase b := by
    ext j; simp [and_comm]
  have hs_pm : (if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1) = 1 ∨
      (if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1) = -1 := by
    by_cases h : p₀ a 0 < p₀ b 0 <;> simp [h]
  have hC₀_sym : ∀ j, j ≠ a → j ≠ b → ∃ j', j' ≠ a ∧ j' ≠ b ∧ p₀ j' 0 = 2 * K0 - p₀ j 0 ∧ p₀ j' 1 = p₀ j 1 :=
    halfNormSet_eq_sym hx' hs_pm hH_eq
  have hex_good : ∃ m : ℕ, GoodAt p₀ a b x K0 D (if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1) m :=
    goodAt_exists p₀ a b (fun j h1 h2 => lt_of_lt_of_le hx' (hC₀ j h1 h2)) hD_pos hs_pm
  set mStar := Nat.find hex_good
  have hGood : GoodAt p₀ a b x K0 D (if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1) mStar := Nat.find_spec hex_good
  have hMin : ∀ m < mStar, ¬ GoodAt p₀ a b x K0 D (if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1) m :=
    fun m hm => Nat.find_min hex_good hm
  have h1_le_pow : (1 : ℝ) ≤ (2 : ℝ) ^ mStar := one_le_pow₀ (by norm_num)
  have hD_le : D ≤ (2 : ℝ) ^ mStar * D := by nlinarith
  have hinv0 : Reg3Inv (runRule phaseTwoRule form F) p₀ a b x K0 D mStar (g t₀) := by
    refine ⟨fun j h1 h2 => ⟨by rw [hpos0], hC_lt0 j h1 h2, hnoop0 j⟩,
      by rw [hpos0, ha1], by rw [hpos0, hb1], hla0, hlb0,
      by rw [hpos0]; exact Or.inr (Or.inr rfl), by rw [hpos0]; exact Or.inr (Or.inr rfl),
      by rw [hpos0]; exact hD_le, by rw [hpos0, hDb]; exact hD_le, ?_, ?_⟩
    · have hna := hnoop0 a
      unfold Reg3Ph
      cases hpa : (g t₀).ph a with
      | idle => exact ⟨0, Nat.zero_le _, by rw [hpos0, pow_zero, one_mul]⟩
      | moving y =>
        rw [hpa] at hna
        exact ⟨by rw [hna, hpos0, ha1], by rw [hna]; exact Or.inr (Or.inr rfl), 0, Nat.zero_le _, by rw [hna, hpos0, pow_zero, one_mul]⟩
      | looked Fr τ cf =>
        rw [hpa] at hna
        refine ⟨⟨0, Nat.zero_le _, by rw [hpos0, pow_zero, one_mul]⟩,
          Or.inl ⟨hna.1.trans hla0, by rw [hna.2, hpos0, ha1], by rw [hna.2]; exact Or.inr (Or.inr rfl),
            0, Nat.zero_le _, by rw [hna.2, hpos0, pow_zero, one_mul]⟩⟩
    · have hnb := hnoop0 b
      unfold Reg3Ph
      cases hpb : (g t₀).ph b with
      | idle => exact ⟨0, Nat.zero_le _, by rw [hpos0, hDb, pow_zero, one_mul]⟩
      | moving y =>
        rw [hpb] at hnb
        exact ⟨by rw [hnb, hpos0, hb1], by rw [hnb]; exact Or.inr (Or.inr rfl), 0, Nat.zero_le _, by rw [hnb, hpos0, hDb, pow_zero, one_mul]⟩
      | looked Fr τ cf =>
        rw [hpb] at hnb
        refine ⟨⟨0, Nat.zero_le _, by rw [hpos0, hDb, pow_zero, one_mul]⟩,
          Or.inl ⟨hnb.1.trans hlb0, by rw [hnb.2, hpos0, hb1], by rw [hnb.2]; exact Or.inr (Or.inr rfl),
            0, Nat.zero_le _, by rw [hnb.2, hpos0, hDb, pow_zero, one_mul]⟩⟩
  by_contra hno
  have hR3 : ∀ t, t₀ ≤ t → Reg3Inv (runRule phaseTwoRule form F) p₀ a b x K0 D mStar (g t) := by
    intro t ht; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht
    induction m with
    | zero => simpa using hinv0
    | succ m ih =>
      rw [show t₀ + (m + 1) = t₀ + m + 1 by omega]
      exact step_reg3Inv form F hF hcard hrun hax hp₀ hab hka hkb hx' hC₀ hL'_ne hK0 hopp0 hD_pos rfl hDb hH_eq hk0 hk_min hC₀_sym hGood hMin (by omega) hno ih
  have hd_mono : ∀ t s, t₀ ≤ t → t ≤ s →
      |(g t).pos a 0 - K0| ≤ |(g s).pos a 0 - K0| ∧ |(g t).pos b 0 - K0| ≤ |(g s).pos b 0 - K0| := by
    intro t s ht hts; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts; clear hts
    induction d with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ d ih =>
      have hst := hR3 (t + d) (by omega)
      refine ⟨le_trans ih.1 ?_, le_trans ih.2 ?_⟩
      all_goals (
        rw [show t + (d + 1) = t + d + 1 by omega, hrun.step (t + d)]
        cases he : ev (t + d) with
        | idle => exact le_rfl
        | look i => dsimp [gstep]; cases (g (t + d)).ph i <;> exact le_rfl
        | compute i => dsimp [gstep]; cases (g (t + d)).ph i <;> exact le_rfl
        | progress i q =>
          dsimp [gstep]
          cases hpi : (g (t + d)).ph i with
          | idle => exact le_rfl
          | looked _ _ _ => exact le_rfl
          | moving y =>
            dsimp only; split_ifs with hq
            · first
              | (by_cases hia : i = a
                 · subst hia; simp only [Function.update_self]
                   have hpha := hst.2.2.2.2.2.2.2.2.2.1; rw [Reg3Ph, hpi] at hpha
                   obtain ⟨α, β, hα, hβ, hab', rfl⟩ := hq
                   exact (awayFrom_K0_dist (awayFrom_seg hpha.2.1 α β hα hβ hab' (by change ((α • (g (t + d)).pos i + β • y) : P) 0 = _; simp)).1).1
                 · simp [Function.update_of_ne (Ne.symm hia)])
              | (by_cases hib : i = b
                 · subst hib; simp only [Function.update_self]
                   have hphb := hst.2.2.2.2.2.2.2.2.2.2; rw [Reg3Ph, hpi] at hphb
                   obtain ⟨α, β, hα, hβ, hab', rfl⟩ := hq
                   exact (awayFrom_K0_dist (awayFrom_seg hphb.2.1 α β hα hβ hab' (by change ((α • (g (t + d)).pos i + β • y) : P) 0 = _; simp)).1).1
                 · simp [Function.update_of_ne (Ne.symm hib)])
            · exact le_rfl
        | arrive i =>
          dsimp [gstep]
          cases hpi : (g (t + d)).ph i with
          | idle => exact le_rfl
          | looked _ _ _ => exact le_rfl
          | moving y =>
            first
            | (by_cases hia : i = a
               · subst hia; simp only [Function.update_self]
                 have hpha := hst.2.2.2.2.2.2.2.2.2.1; rw [Reg3Ph, hpi] at hpha
                 exact (awayFrom_K0_dist hpha.2.1).1
               · simp [Function.update_of_ne (Ne.symm hia)])
            | (by_cases hib : i = b
               · subst hib; simp only [Function.update_self]
                 have hphb := hst.2.2.2.2.2.2.2.2.2.2; rw [Reg3Ph, hpi] at hphb
                 exact (awayFrom_K0_dist hphb.2.1).1
               · simp [Function.update_of_ne (Ne.symm hib)]))
  have hstep_full : ∀ (i : Fin n), (i = a ∨ i = b) → ∀ l ≥ t₀,
      let j := if i = a then b else a
      |(g l).pos j 0 - K0| ≤ |(g l).pos i 0 - K0| →
      ∀ c τ, l < c → (g c).ph i = .looked (fr l i) τ (cur (g l)) → ev c = .compute i →
      ∃ t' ≥ c + 1, 2 * |(g l).pos i 0 - K0| ≤ |(g t').pos i 0 - K0| := by
    intro i hi l hl j hge c τ hlc hphc hevc
    have hsl := hR3 l hl
    obtain ⟨hopp, hne0, hdir_a, hdir_b⟩ := hopp_of_awayFrom hopp0 hsl.2.2.2.2.2.1 hsl.2.2.2.2.2.2.1
    have hbc_a : BothCand p₀ a b x (g l) := ⟨hsl.2.1, hsl.2.2.1, hne0, hsl.2.2.2.1, hsl.2.2.2.2.1, fun m h1 h2 => ⟨(hsl.1 m h1 h2).1, (hsl.1 m h1 h2).2.1⟩⟩
    have hbc_b : BothCand p₀ b a x (g l) := ⟨hsl.2.2.1, hsl.2.1, hne0.symm, hsl.2.2.2.2.1, hsl.2.2.2.1, fun m h1 h2 => ⟨(hsl.1 m h2 h1).1, (hsl.1 m h2 h1).2.1⟩⟩
    rcases hi with rfl | rfl
    · dsimp only [j] at hge; simp only [↓reduceIte] at hge
      have hv := cand_view_r form F hF hcard hp₀ hab hx' hC₀ hL'_ne hK0 hbc_a (hax l i)
      rw [if_neg (not_le_of_gt hopp), if_neg (not_lt_of_ge hge)] at hv
      have hnot_fe : ¬ ((∀ m, m ≠ i → SeesOpaque (g l).pos i m) ∧
          ((∀ m, m ≠ i → (g l).pos i 0 < (g l).pos m 0) ∨ (∀ m, m ≠ i → (g l).pos m 0 < (g l).pos i 0))) := by
        intro hfe
        rw [if_pos hfe, hdir_a, if_pos hH_eq, if_pos ⟨k₀, hka, hkb, hk0⟩] at hv
        have hlt_c1 : (g (c + 1)).lt i = symmetry := by
          rw [hrun.step c, hevc]; dsimp [gstep]; rw [hphc]; simp only [Function.update_self, hv.1]
        have := (hR3 (c + 1) (by omega)).2.2.2.1
        rw [hlt_c1] at this; exact absurd this (by decide)
      rw [if_neg hnot_fe] at hv
      have hvda := vert_double_arith hne0 hge
      have hmov : (g (c + 1)).ph i = .moving !₂[(g l).pos i 0 + (if (g l).pos i 0 < (g l).pos b 0 then (-1 : ℝ) else 1) * |(g l).pos i 0 - K0|, x] := by
        rw [target_after hrun hphc hevc]; simp only [moveTo, hv.2]
      obtain ⟨ta, hta, _, _, hpos_ta, _⟩ := moving_until_arrive hrun hmov
      refine ⟨ta + 1, by omega, ?_⟩
      rw [hpos_ta]; simp only [Matrix.cons_val_zero, hvda.2.1]; exact le_rfl
    · dsimp only [j] at hge; simp only [hba, ↓reduceIte] at hge
      have hv := cand_view_r form F hF hcard hp₀ hba hx' hC₀_ba hL'_ba hK0_ba hbc_b (hax l i)
      rw [if_neg (not_le_of_gt (by linarith)), if_neg (not_lt_of_ge hge)] at hv
      have hnot_fe : ¬ ((∀ m, m ≠ i → SeesOpaque (g l).pos i m) ∧
          ((∀ m, m ≠ i → (g l).pos i 0 < (g l).pos m 0) ∨ (∀ m, m ≠ i → (g l).pos m 0 < (g l).pos i 0))) := by
        intro hfe
        rw [if_pos hfe, herase_comm, hdir_b, neg_neg, if_pos hH_eq.symm, if_pos ⟨k₀, hkb, hka, hk0⟩] at hv
        have hlt_c1 : (g (c + 1)).lt i = symmetry := by
          rw [hrun.step c, hevc]; dsimp [gstep]; rw [hphc]; simp only [Function.update_self, hv.1]
        have := (hR3 (c + 1) (by omega)).2.2.2.2.1
        rw [hlt_c1] at this; exact absurd this (by decide)
      rw [if_neg hnot_fe] at hv
      have hvda := vert_double_arith hne0.symm hge
      have hmov : (g (c + 1)).ph i = .moving !₂[(g l).pos i 0 + (if (g l).pos i 0 < (g l).pos a 0 then (-1 : ℝ) else 1) * |(g l).pos i 0 - K0|, x] := by
        rw [target_after hrun hphc hevc]; simp only [moveTo, hv.2]
      obtain ⟨ta, hta, _, _, hpos_ta, _⟩ := moving_until_arrive hrun hmov
      refine ⟨ta + 1, by omega, ?_⟩
      rw [hpos_ta]; simp only [Matrix.cons_val_zero, hvda.2.1]; exact le_rfl
  have hidle_change_or_const : ∀ (i : Fin n), (i = a ∨ i = b) → ∀ l ≥ t₀, (g l).ph i = .idle →
      (∀ t ≥ l, (g t).pos i 0 = (g l).pos i 0) ∨
      (∃ t' ≥ l, 2 * |(g l).pos i 0 - K0| ≤ |(g t').pos i 0 - K0|) := by
    intro i hi l hl hidle
    by_cases hconst : ∀ t ≥ l, (g t).pos i 0 = (g l).pos i 0
    · exact Or.inl hconst
    · right
      have hex_ne : ∃ d, (g (l + d)).pos i 0 ≠ (g l).pos i 0 := by
        by_contra hall; apply hconst; intro t ht; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
        exact Classical.not_not.1 fun h => hall ⟨d, h⟩
      set d := Nat.find hex_ne
      have hd_pos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with h0 | hp
        · exfalso; apply Nat.find_spec hex_ne; change (g (l + d)).pos i 0 = _; rw [h0, Nat.add_zero]
        · exact hp
      have hsame_pos : ∀ m < d, (g (l + m)).pos i 0 = (g l).pos i 0 := fun m hm =>
        Classical.not_not.1 (Nat.find_min hex_ne hm)
      have hex_mov : ∃ m, m < d ∧ ∃ y, (g (l + m)).ph i = .moving y ∧ y 0 ≠ (g l).pos i 0 := by
        refine ⟨d - 1, by omega, ?_⟩
        have hch : (g (l + (d - 1) + 1)).pos i 0 ≠ (g (l + (d - 1))).pos i 0 := by
          rw [show l + (d - 1) + 1 = l + d by omega, hsame_pos (d - 1) (by omega)]
          exact Nat.find_spec hex_ne
        rw [hrun.step (l + (d - 1))] at hch
        cases he : ev (l + (d - 1)) with
        | idle => rw [he] at hch; exact absurd rfl hch
        | look j => rw [he] at hch; dsimp [gstep] at hch; cases hjp : (g (l + (d - 1))).ph j <;> rw [hjp] at hch <;> exact absurd rfl hch
        | compute j => rw [he] at hch; dsimp [gstep] at hch; cases hjp : (g (l + (d - 1))).ph j <;> rw [hjp] at hch <;> exact absurd rfl hch
        | progress j q =>
          rw [he] at hch; dsimp [gstep] at hch
          cases hjp : (g (l + (d - 1))).ph j with
          | moving y =>
            rw [hjp] at hch; dsimp only at hch; split_ifs at hch with hq
            · by_cases hji : j = i
              · subst hji; refine ⟨y, hjp, fun hy0 => hch ?_⟩
                simp only [Function.update_self]
                obtain ⟨α, β, _, _, hab', rfl⟩ := hq
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hy0, hsame_pos (d - 1) (by omega)]
                rw [← add_mul, hab', one_mul]
              · simp [Function.update_of_ne (Ne.symm hji)] at hch
            · exact absurd rfl hch
          | _ => rw [hjp] at hch; exact absurd rfl hch
        | arrive j =>
          rw [he] at hch; dsimp [gstep] at hch
          cases hjp : (g (l + (d - 1))).ph j with
          | moving y =>
            rw [hjp] at hch
            by_cases hji : j = i
            · subst hji; refine ⟨y, hjp, ?_⟩
              simp only [Function.update_self] at hch; rwa [hsame_pos (d - 1) (by omega)] at hch
            · simp [Function.update_of_ne (Ne.symm hji)] at hch
          | _ => rw [hjp] at hch; exact absurd rfl hch
      set m₀ := Nat.find hex_mov
      have ⟨hm₀_lt, y₀, hph_m0, hy0_ne⟩ := Nat.find_spec hex_mov
      have hm₀_pos : 0 < m₀ := by
        rcases Nat.eq_zero_or_pos m₀ with h0 | hp
        · exfalso; change (g (l + m₀)).ph i = _ at hph_m0; rw [h0, Nat.add_zero, hidle] at hph_m0; cases hph_m0
        · exact hp
      have hprev_not : ¬ ∃ y, (g (l + (m₀ - 1))).ph i = .moving y ∧ y 0 ≠ (g l).pos i 0 := fun h =>
        Nat.find_min hex_mov (show m₀ - 1 < m₀ by omega) ⟨by omega, h⟩
      have hcomp_m0 : ∃ Fr τ cf, (g (l + (m₀ - 1))).ph i = .looked Fr τ cf ∧ ev (l + (m₀ - 1)) = .compute i := by
        have hstep := hph_m0
        rw [show l + m₀ = l + (m₀ - 1) + 1 by omega, hrun.step (l + (m₀ - 1))] at hstep
        cases he : ev (l + (m₀ - 1)) with
        | idle => rw [he] at hstep; exact absurd ⟨y₀, hstep, hy0_ne⟩ hprev_not
        | look j =>
          rw [he] at hstep; dsimp [gstep] at hstep
          cases hjp : (g (l + (m₀ - 1))).ph j with
          | idle =>
            rw [hjp] at hstep
            by_cases hji : j = i
            · subst hji; simp only [Function.update_self] at hstep; cases hstep
            · dsimp only at hstep; rw [Function.update_of_ne (Ne.symm hji)] at hstep
              exact absurd ⟨y₀, hstep, hy0_ne⟩ hprev_not
          | _ => rw [hjp] at hstep; exact absurd ⟨y₀, hstep, hy0_ne⟩ hprev_not
        | compute j =>
          rw [he] at hstep; dsimp [gstep] at hstep
          cases hjp : (g (l + (m₀ - 1))).ph j with
          | looked Fr τ cf =>
            rw [hjp] at hstep
            by_cases hji : j = i
            · subst hji; exact ⟨Fr, τ, cf, hjp, rfl⟩
            · dsimp only at hstep; rw [Function.update_of_ne (Ne.symm hji)] at hstep
              exact absurd ⟨y₀, hstep, hy0_ne⟩ hprev_not
          | _ => rw [hjp] at hstep; exact absurd ⟨y₀, hstep, hy0_ne⟩ hprev_not
        | progress j q =>
          rw [he] at hstep; dsimp [gstep] at hstep
          cases hjp : (g (l + (m₀ - 1))).ph j with
          | moving _ =>
            rw [hjp] at hstep; dsimp only at hstep; split_ifs at hstep <;> exact absurd ⟨y₀, hstep, hy0_ne⟩ hprev_not
          | _ => rw [hjp] at hstep; exact absurd ⟨y₀, hstep, hy0_ne⟩ hprev_not
        | arrive j =>
          rw [he] at hstep; dsimp [gstep] at hstep
          cases hjp : (g (l + (m₀ - 1))).ph j with
          | moving _ =>
            rw [hjp] at hstep
            by_cases hji : j = i
            · subst hji; simp only [Function.update_self] at hstep; cases hstep
            · dsimp only at hstep; rw [Function.update_of_ne (Ne.symm hji)] at hstep
              exact absurd ⟨y₀, hstep, hy0_ne⟩ hprev_not
          | _ => rw [hjp] at hstep; exact absurd ⟨y₀, hstep, hy0_ne⟩ hprev_not
      obtain ⟨Fr, τ, cf, hph_c, hev_c⟩ := hcomp_m0
      obtain ⟨l₁, hl_le, hl1_lt, rfl, rfl⟩ := look_between_idle_looked hrun hidle (m₀ - 1) Fr τ cf hph_c
      have hpos_l1 : (g l₁).pos i 0 = (g l).pos i 0 := by
        obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le hl_le
        exact hsame_pos k₁ (by omega)
      have hge_l1 : |(g l₁).pos (if i = a then b else a) 0 - K0| ≤ |(g l₁).pos i 0 - K0| := by
        by_contra hlt_l1; push_neg at hlt_l1
        have hsl1 := hR3 l₁ (by omega)
        obtain ⟨hopp1, hne1, _, _⟩ := hopp_of_awayFrom hopp0 hsl1.2.2.2.2.2.1 hsl1.2.2.2.2.2.2.1
        have hy0_eq : y₀ = (fr l₁ i).toGlobal (runRule phaseTwoRule form F (oview .unlimited (opaqueSight n) (fr l₁ i) (cur (g l₁)) i)).2 := by
          have ht := target_after hrun hph_c hev_c
          rw [show l + (m₀ - 1) + 1 = l + m₀ by omega, hph_m0] at ht
          exact GPh.moving.inj ht
        apply hy0_ne; rw [hy0_eq, ← hpos_l1]
        rcases hi with rfl | rfl
        · simp only [↓reduceIte] at hlt_l1
          have hbc1 : BothCand p₀ i b x (g l₁) := ⟨hsl1.2.1, hsl1.2.2.1, hne1, hsl1.2.2.2.1, hsl1.2.2.2.2.1, fun m h1 h2 => ⟨(hsl1.1 m h1 h2).1, (hsl1.1 m h1 h2).2.1⟩⟩
          have hv := cand_view_r form F hF hcard hp₀ hab hx' hC₀ hL'_ne hK0 hbc1 (hax l₁ i)
          rw [if_neg (not_le_of_gt hopp1), if_pos hlt_l1] at hv; rw [hv.2]
        · simp only [hba, ↓reduceIte] at hlt_l1
          have hbc1 : BothCand p₀ i a x (g l₁) := ⟨hsl1.2.2.1, hsl1.2.1, hne1.symm, hsl1.2.2.2.2.1, hsl1.2.2.2.1, fun m h1 h2 => ⟨(hsl1.1 m h2 h1).1, (hsl1.1 m h2 h1).2.1⟩⟩
          have hv := cand_view_r form F hF hcard hp₀ hba hx' hC₀_ba hL'_ba hK0_ba hbc1 (hax l₁ i)
          rw [if_neg (not_le_of_gt (by linarith)), if_pos hlt_l1] at hv; rw [hv.2]
      obtain ⟨t', ht', h2⟩ := hstep_full i hi l₁ (by omega) hge_l1 (l + (m₀ - 1)) τ hl1_lt hph_c hev_c
      rw [hpos_l1] at h2
      exact ⟨t', by omega, h2⟩
  have hdoub : ∀ k : ℕ, ∃ t ≥ t₀, (2 : ℝ) ^ k * D ≤ max |(g t).pos a 0 - K0| |(g t).pos b 0 - K0| := by
    intro k
    induction k with
    | zero =>
      refine ⟨t₀, le_rfl, ?_⟩
      rw [pow_zero, one_mul, hpos0]; exact le_max_left _ _
    | succ k ih =>
      obtain ⟨t, ht, htk⟩ := ih
      rcases le_total |(g t).pos b 0 - K0| |(g t).pos a 0 - K0| with hba' | hab'
      · have hBa : (2 : ℝ) ^ k * D ≤ |(g t).pos a 0 - K0| := by rwa [max_eq_left hba'] at htk
        obtain ⟨l, c, htl, hlc, hidle_l, hphc, hevc⟩ := fresh_look_compute hrun a t
        have hBal : (2 : ℝ) ^ k * D ≤ |(g l).pos a 0 - K0| := le_trans hBa (hd_mono t l ht htl).1
        rcases le_or_gt |(g l).pos b 0 - K0| |(g l).pos a 0 - K0| with hge | hlt
        · obtain ⟨t', ht', h2⟩ := hstep_full a (Or.inl rfl) l (by omega) (by simpa using hge) c (tr l a) hlc hphc hevc
          exact ⟨t', by omega, le_trans (by rw [pow_succ]; linarith) (le_trans h2 (le_max_left _ _))⟩
        · have hBbl : (2 : ℝ) ^ k * D < |(g l).pos b 0 - K0| := lt_of_le_of_lt hBal hlt
          obtain ⟨l', c', hll', hl'c', _, hphc', hevc'⟩ := fresh_look_compute hrun b l
          have hBbl' : (2 : ℝ) ^ k * D < |(g l').pos b 0 - K0| := lt_of_lt_of_le hBbl (hd_mono l l' (by omega) hll').2
          rcases le_or_gt |(g l').pos a 0 - K0| |(g l').pos b 0 - K0| with hge' | hlt'
          · obtain ⟨t', ht', h2⟩ := hstep_full b (Or.inr rfl) l' (by omega) (by simpa [hba] using hge') c' (tr l' b) hl'c' hphc' hevc'
            exact ⟨t', by omega, le_trans (by rw [pow_succ]; linarith) (le_trans h2 (le_max_right _ _))⟩
          · rcases hidle_change_or_const a (Or.inl rfl) l (by omega) hidle_l with hconst | ⟨t', ht', h2⟩
            · exfalso; rw [hconst l' hll'] at hlt'; linarith [(hd_mono l l' (by omega) hll').2]
            · exact ⟨t', by omega, le_trans (by rw [pow_succ]; linarith) (le_trans h2 (le_max_left _ _))⟩
      · have hBb : (2 : ℝ) ^ k * D ≤ |(g t).pos b 0 - K0| := by rwa [max_eq_right hab'] at htk
        obtain ⟨l, c, htl, hlc, hidle_l, hphc, hevc⟩ := fresh_look_compute hrun b t
        have hBbl : (2 : ℝ) ^ k * D ≤ |(g l).pos b 0 - K0| := le_trans hBb (hd_mono t l ht htl).2
        rcases le_or_gt |(g l).pos a 0 - K0| |(g l).pos b 0 - K0| with hge | hlt
        · obtain ⟨t', ht', h2⟩ := hstep_full b (Or.inr rfl) l (by omega) (by simpa [hba] using hge) c (tr l b) hlc hphc hevc
          exact ⟨t', by omega, le_trans (by rw [pow_succ]; linarith) (le_trans h2 (le_max_right _ _))⟩
        · have hBal : (2 : ℝ) ^ k * D < |(g l).pos a 0 - K0| := lt_of_le_of_lt hBbl hlt
          obtain ⟨l', c', hll', hl'c', _, hphc', hevc'⟩ := fresh_look_compute hrun a l
          have hBal' : (2 : ℝ) ^ k * D < |(g l').pos a 0 - K0| := lt_of_lt_of_le hBal (hd_mono l l' (by omega) hll').1
          rcases le_or_gt |(g l').pos b 0 - K0| |(g l').pos a 0 - K0| with hge' | hlt'
          · obtain ⟨t', ht', h2⟩ := hstep_full a (Or.inl rfl) l' (by omega) (by simpa using hge') c' (tr l' a) hl'c' hphc' hevc'
            exact ⟨t', by omega, le_trans (by rw [pow_succ]; linarith) (le_trans h2 (le_max_left _ _))⟩
          · rcases hidle_change_or_const b (Or.inr rfl) l (by omega) hidle_l with hconst | ⟨t', ht', h2⟩
            · exfalso; rw [hconst l' hll'] at hlt'; linarith [(hd_mono l l' (by omega) hll').1]
            · exact ⟨t', by omega, le_trans (by rw [pow_succ]; linarith) (le_trans h2 (le_max_right _ _))⟩
  obtain ⟨tM, htM, hM_le⟩ := hdoub (mStar + 1)
  have hstM := hR3 tM htM
  have hmax_le : max |(g tM).pos a 0 - K0| |(g tM).pos b 0 - K0| ≤ (2 : ℝ) ^ mStar * D :=
    max_le hstM.2.2.2.2.2.2.2.1 hstM.2.2.2.2.2.2.2.2.1
  have hgt : (2 : ℝ) ^ mStar * D < (2 : ℝ) ^ (mStar + 1) * D := by
    rw [pow_succ]; have : 0 < (2 : ℝ) ^ mStar * D := mul_pos (by positivity) hD_pos; linarith
  linarith



/-! ### Main Theorem: `candidate_to_leader` -/

theorem candidate_to_leader : ∃ phaseTwo : PatternRule, ∀ (form : PatternRule) {n : ℕ}
    (F : Multiset P), 2 < F.card → F.card = n →
    ∀ (g : ℕ → GS n (Fin 6)) (fr : ℕ → Fin n → Frame) (tr : ℕ → Fin n → ℝ) (ev : ℕ → Ev n P),
      OpaqueRun (runRule phaseTwo form F) g fr tr ev → OneAxis fr →
      ∀ t₀, Candidate (g t₀) → ¬ MirrorPaired (g t₀).pos →
        PendingNoops (runRule phaseTwo form F) (g t₀) →
        ∃ t ≥ t₀, Leader (g t) ∧ PendingNoops (runRule phaseTwo form F) (g t) := by
  refine ⟨PhaseTwo.phaseTwoRule, ?_⟩
  classical
  intro form n F hF hcard g fr tr ev hrun hax t₀ hcand hnomir hnoop0
  obtain ⟨hinj, a, b, hab, ha1_eq_b1, hla, hlb, hC_both⟩ := hcand
  have hC_lt : ∀ j, j ≠ a → j ≠ b → (g t₀).lt j = off := fun j h1 h2 => (hC_both j h1 h2).2
  have hstrict : ∀ j, j ≠ a → j ≠ b → (g t₀).pos a 1 < (g t₀).pos j 1 := fun j h1 h2 => (hC_both j h1 h2).1
  set p₀ := (g t₀).pos
  set x := p₀ a 1
  have ha1 : p₀ a 1 = x := rfl
  have hb1 : p₀ b 1 = x := ha1_eq_b1.symm
  -- Find x' := min_{j ≠ a, b} p₀ j 1
  set S_C0 := (Finset.univ.erase a).erase b
  have hS_ne : S_C0.Nonempty := by
    have hcard_n : 2 < n := by omega
    have hcard_S : 0 < S_C0.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      omega
    exact Finset.card_pos.1 hcard_S
  have himg_ne : (S_C0.image (fun j => p₀ j 1)).Nonempty := hS_ne.image _
  set x' := (S_C0.image (fun j => p₀ j 1)).min' himg_ne
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := Finset.mem_image.1 (Finset.min'_mem _ himg_ne)
  have hu₀_a : u₀ ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hu₀_mem).2).1
  have hu₀_b : u₀ ≠ b := (Finset.mem_erase.1 hu₀_mem).1
  have hx' : x < x' := by change x < (S_C0.image (fun j => p₀ j 1)).min' himg_ne; rw [← hu₀_eq]; exact hstrict u₀ hu₀_a hu₀_b
  have hC₀ : ∀ j, j ≠ a → j ≠ b → x' ≤ p₀ j 1 := by
    intro j h1 h2
    exact Finset.min'_le _ _ (Finset.mem_image.2 ⟨j, Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ j⟩⟩, rfl⟩)
  have hL'_ne : ∃ u, u ≠ a ∧ u ≠ b ∧ p₀ u 1 = x' := ⟨u₀, hu₀_a, hu₀_b, hu₀_eq⟩
  set K0 := (∑ j ∈ Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x'), p₀ j 0) /
    ((Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x')).card : ℝ)
  have hK0 : K0 = (∑ j ∈ Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x'), p₀ j 0) /
    ((Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x')).card : ℝ) := rfl
  have hba : b ≠ a := Ne.symm hab
  have hC₀_ba : ∀ j, j ≠ b → j ≠ a → x' ≤ p₀ j 1 := fun j h1 h2 => hC₀ j h2 h1
  have hL'_ba : ∃ u, u ≠ b ∧ u ≠ a ∧ p₀ u 1 = x' := ⟨u₀, hu₀_b, hu₀_a, hu₀_eq⟩
  have hK0_ba : K0 = (∑ j ∈ Finset.univ.filter (fun j => j ≠ b ∧ j ≠ a ∧ p₀ j 1 = x'), p₀ j 0) /
    ((Finset.univ.filter (fun j => j ≠ b ∧ j ≠ a ∧ p₀ j 1 = x')).card : ℝ) := by
    have hfilt : Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 1 = x') =
        Finset.univ.filter (fun j => j ≠ b ∧ j ≠ a ∧ p₀ j 1 = x') := by
      ext j; simp [and_left_comm, and_comm]
    rw [hK0, hfilt]
  have herase_comm : ((Finset.univ.erase b).erase a : Finset (Fin n)) = (Finset.univ.erase a).erase b := by
    ext j; simp [and_comm]
  have hab0_ne : p₀ a 0 ≠ p₀ b 0 := by
    intro h0; apply hab; apply hinj; ext m; fin_cases m <;> [exact h0; exact ha1_eq_b1]
  have hmkReg1 : ∀ (r₁ r₂ : Fin n), (r₁ = a ∧ r₂ = b) ∨ (r₁ = b ∧ r₂ = a) →
      PhaseTwo.Reg1Inv (runRule PhaseTwo.phaseTwoRule form F) p₀ r₁ r₂ x x' K0 (g t₀) := by
    intro r₁ r₂ hrr
    have hlt1 : (g t₀).lt r₁ = candidate := by rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hla; exact hlb]
    have hlt2 : (g t₀).lt r₂ = candidate := by rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hlb; exact hla]
    have hr1_1 : p₀ r₁ 1 = x := by rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ha1; exact hb1]
    have hC1 : ∀ j, j ≠ r₁ → j ≠ r₂ → (g t₀).pos j = p₀ j ∧ (g t₀).lt j = off ∧ PhaseTwo.NoopPh (runRule PhaseTwo.phaseTwoRule form F) (g t₀) j := by
      intro j h1 h2
      rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, hC_lt j h1 h2, hnoop0 j⟩
      · exact ⟨rfl, hC_lt j h2 h1, hnoop0 j⟩
    refine ⟨rfl, hlt2, hnoop0 r₂, hC1, hr1_1, hlt1, Or.inr (Or.inr rfl), ?_⟩
    have hn1 := hnoop0 r₁
    cases hph : (g t₀).ph r₁ with
    | idle => trivial
    | moving y =>
      rw [hph] at hn1
      exact Or.inl ⟨by rw [hn1]; exact hr1_1, by rw [hn1]; exact Or.inr (Or.inr rfl)⟩
    | looked Fr τ cf =>
      rw [hph] at hn1
      exact Or.inl ⟨hn1.1.trans hlt1, Or.inl ⟨by rw [hn1.2]; exact hr1_1, by rw [hn1.2]; exact Or.inr (Or.inr rfl)⟩⟩
  have hmkReg2 : ∀ (r₁ r₂ : Fin n), (r₁ = a ∧ r₂ = b) ∨ (r₁ = b ∧ r₂ = a) →
      PhaseTwo.Reg2Inv (runRule PhaseTwo.phaseTwoRule form F) p₀ r₁ r₂ x x' K0 (g t₀) := by
    intro r₁ r₂ hrr
    have hlt1 : (g t₀).lt r₁ = candidate := by rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hla; exact hlb]
    have hlt2 : (g t₀).lt r₂ = candidate := by rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hlb; exact hla]
    have hr1_1 : p₀ r₁ 1 = x := by rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ha1; exact hb1]
    have hr2_1 : p₀ r₂ 1 = x := by rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hb1; exact ha1]
    have hC1 : ∀ j, j ≠ r₁ → j ≠ r₂ → (g t₀).pos j = p₀ j ∧ (g t₀).lt j = off ∧ PhaseTwo.NoopPh (runRule PhaseTwo.phaseTwoRule form F) (g t₀) j := by
      intro j h1 h2
      rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, hC_lt j h1 h2, hnoop0 j⟩
      · exact ⟨rfl, hC_lt j h2 h1, hnoop0 j⟩
    refine ⟨hC1, hr1_1, hr2_1, hlt1, hlt2, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), ?_, ?_⟩
    · have hn1 := hnoop0 r₁
      unfold PhaseTwo.Reg2PhA
      cases hph : (g t₀).ph r₁ with
      | idle => trivial
      | moving y => rw [hph] at hn1; exact Or.inl ⟨by rw [hn1]; exact hr1_1, by rw [hn1]; exact Or.inr (Or.inr rfl)⟩
      | looked Fr τ cf => rw [hph] at hn1; exact ⟨hn1.1.trans hlt1, Or.inl ⟨by rw [hn1.2]; exact hr1_1, by rw [hn1.2]; exact Or.inr (Or.inr rfl)⟩⟩
    · have hn2 := hnoop0 r₂
      unfold PhaseTwo.Reg2PhB
      cases hph : (g t₀).ph r₂ with
      | idle => trivial
      | moving y => rw [hph] at hn2; exact Or.inl ⟨by rw [hn2]; exact hr2_1, by rw [hn2]; exact Or.inr (Or.inr rfl)⟩
      | looked Fr τ cf => rw [hph] at hn2; exact ⟨hn2.1.trans hlt2, Or.inl ⟨by rw [hn2.2]; exact hr2_1, by rw [hn2.2]; exact Or.inr (Or.inr rfl)⟩⟩
  by_cases hsame : 0 ≤ (p₀ a 0 - K0) * (p₀ b 0 - K0)
  · have hne_d : |p₀ a 0 - K0| ≠ |p₀ b 0 - K0| := by
      intro heq
      rcases abs_eq_abs.1 heq with h1 | h2
      · exact hab0_ne (by linarith)
      · have : p₀ a 0 - K0 = 0 := by nlinarith
        have : p₀ b 0 - K0 = 0 := by linarith
        exact hab0_ne (by linarith)
    rcases lt_or_gt_of_ne hne_d with hlt | hgt
    · exact PhaseTwo.regime1_to_leader form F hF hcard hrun hax hinj hba hx' hb1 ha1 hC₀_ba hL'_ba hK0_ba hlt
        (Or.inl (by linarith)) (hmkReg1 b a (Or.inr ⟨rfl, rfl⟩))
    · exact PhaseTwo.regime1_to_leader form F hF hcard hrun hax hinj hab hx' ha1 hb1 hC₀ hL'_ne hK0 hgt
        (Or.inl hsame) (hmkReg1 a b (Or.inl ⟨rfl, rfl⟩))
  · push_neg at hsame
    set sa := if p₀ a 0 < p₀ b 0 then (-1 : ℝ) else 1
    set Ha := PhaseTwo.halfNormSet (((Finset.univ.erase a).erase b).image p₀) x x' K0 sa
    set Hb := PhaseTwo.halfNormSet (((Finset.univ.erase a).erase b).image p₀) x x' K0 (-sa)
    rcases PhaseTwo.finsetLexLt_trichotomy Ha Hb with hlt | heq | hgt
    · exact PhaseTwo.regime2_to_leader form F hF hcard hrun hax hinj hab hx' ha1 hb1 hC₀ hL'_ne hK0 hsame hlt
        (hmkReg2 a b (Or.inl ⟨rfl, rfl⟩))
    · rcases lt_trichotomy |p₀ a 0 - K0| |p₀ b 0 - K0| with hlt_d | heq_d | hgt_d
      · have hdir_ba : (if p₀ b 0 < p₀ a 0 then (-1 : ℝ) else 1) = -sa := by
          by_cases h : p₀ a 0 < p₀ b 0
          · rw [if_neg (not_lt_of_gt h)]; simp [sa, h]
          · have h' : p₀ b 0 < p₀ a 0 := lt_of_le_of_ne (le_of_not_gt h) hab0_ne.symm
            rw [if_pos h']; simp [sa, h]
        exact PhaseTwo.regime1_to_leader form F hF hcard hrun hax hinj hba hx' hb1 ha1 hC₀_ba hL'_ba hK0_ba hlt_d
          (Or.inr (by rw [herase_comm, hdir_ba, neg_neg]; exact heq.symm)) (hmkReg1 b a (Or.inr ⟨rfl, rfl⟩))
      · have hs_pm : sa = 1 ∨ sa = -1 := by by_cases h : p₀ a 0 < p₀ b 0 <;> simp [sa, h]
        have hC₀_sym := PhaseTwo.halfNormSet_eq_sym hx' hs_pm heq
        have hex_K0 : ∃ k, k ≠ a ∧ k ≠ b ∧ p₀ k 0 = K0 := by
          by_contra hnoK; push_neg at hnoK
          have hmir_ab : p₀ b 0 = 2 * K0 - p₀ a 0 := by
            rcases abs_eq_abs.1 heq_d with h1 | h2
            · exact absurd (by linarith) hab0_ne
            · linarith
          exact hnomir (PhaseTwo.mirrorPaired_of_sym_no_K hinj hab ha1_eq_b1 hsame heq_d hC₀_sym hnoK)
        set SK := Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b ∧ p₀ j 0 = K0)
        have hSK_ne : SK.Nonempty := by
          obtain ⟨k, h1, h2, h3⟩ := hex_K0
          exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, h1, h2, h3⟩⟩
        obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := Finset.exists_min_image SK (fun j => p₀ j 1) hSK_ne
        have ⟨hka, hkb, hk0⟩ := (Finset.mem_filter.1 hk₀_mem).2
        have hk_min' : ∀ j, j ≠ a → j ≠ b → p₀ j 0 = K0 → p₀ k₀ 1 ≤ p₀ j 1 := fun j h1 h2 h3 =>
          hk₀_min j (Finset.mem_filter.2 ⟨Finset.mem_univ j, h1, h2, h3⟩)
        exact PhaseTwo.regime3_eq_to_leader form F hF hcard hrun hax hinj hab hka hkb hx' ha1 hb1 hC₀ hL'_ne hK0
          hsame heq_d heq hk0 hk_min' rfl hla hlb hC_lt hnoop0
      · exact PhaseTwo.regime1_to_leader form F hF hcard hrun hax hinj hab hx' ha1 hb1 hC₀ hL'_ne hK0 hgt_d
          (Or.inr heq) (hmkReg1 a b (Or.inl ⟨rfl, rfl⟩))
    · have hdir_ba : (if p₀ b 0 < p₀ a 0 then (-1 : ℝ) else 1) = -sa := by
        by_cases h : p₀ a 0 < p₀ b 0
        · rw [if_neg (not_lt_of_gt h)]; simp [sa, h]
        · have h' : p₀ b 0 < p₀ a 0 := lt_of_le_of_ne (le_of_not_gt h) hab0_ne.symm
          rw [if_pos h']; simp [sa, h]
      exact PhaseTwo.regime2_to_leader form F hF hcard hrun hax hinj hba hx' hb1 ha1 hC₀_ba hL'_ba hK0_ba
        (by linarith) (by rw [herase_comm, hdir_ba, neg_neg]; exact hgt) (hmkReg2 b a (Or.inr ⟨rfl, rfl⟩))

end MobilityMatters.Survey.PatternFormation.BoseOpaque

