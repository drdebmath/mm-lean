module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2Contract
public import Mathlib.Analysis.Convex.Side
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

/-!
# Phase 2, round 2: the endpoint decoder returns {a, b} under EndsGood

Hub task #2074 split (Sharma et al. 2016, pp. 339–342).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

/-- The stationary points (colour `0` or `1`) of a coloured snapshot. -/
def endsStat (S : Finset (P × Fin 4)) : Set P := {x | (x, 0) ∈ S ∨ (x, 1) ∈ S}

/-- `x`, `y` are distinct stationary points whose line has the observer `o` strictly on one
side and every stationary point weakly on the other. -/
def EndsSidePair (o : P) (S : Finset (P × Fin 4)) (x y : P) : Prop :=
  x ∈ endsStat S ∧ y ∈ endsStat S ∧ x ≠ y ∧ o ∉ line[ℝ, x, y] ∧
    ∀ z ∈ endsStat S, (line[ℝ, x, y]).WOppSide o z

open Classical in
/-- The side line read off the snapshot (some side pair; `⊥` if there is none). -/
noncomputable def endsLine (o : P) (S : Finset (P × Fin 4)) : AffineSubspace ℝ P :=
  if h : ∃ x y, EndsSidePair o S x y then line[ℝ, h.choose, h.choose_spec.choose] else ⊥

/-- The seen corners (colour `0`) on the side line. -/
def endsSeen0 (o : P) (S : Finset (P × Fin 4)) : Set P :=
  {x | (x, 0) ∈ S ∧ x ∈ endsLine o S}

/-- The seen scouts (colour `2`) other than the observer, strictly on its side of the side line. -/
def endsBeyond (o : P) (S : Finset (P × Fin 4)) : Set P :=
  {z | (z, 2) ∈ S ∧ z ≠ o ∧ (endsLine o S).SSameSide o z}

open Classical in
/-- **The endpoint decoder.** Two seen corners on the side line are the endpoints; otherwise
the hidden one is where the line from the observer through a scout beyond meets the side line. -/
noncomputable def endsDecode (o : P) (S : Finset (P × Fin 4)) : Set P :=
  if 2 ≤ (endsSeen0 o S).ncard then endsSeen0 o S
  else endsSeen0 o S ∪
    ⋃ z ∈ endsBeyond o S, ((endsLine o S : Set P) ∩ (line[ℝ, o, z] : Set P))

/-- The facts that make the decoder return `{a, b}`. -/
def EndsGood (o : P) (S : Finset (P × Fin 4)) (a b : P) : Prop :=
  ∃ L : AffineSubspace ℝ P,
    (∃ x y, EndsSidePair o S x y) ∧
    (∀ x y, EndsSidePair o S x y → line[ℝ, x, y] = L) ∧
    a ≠ b ∧ a ∈ L ∧ b ∈ L ∧
    (∀ x, (x, 0) ∈ S → x ∈ L → x = a ∨ x = b) ∧
    (a, 0) ∈ S ∧
    ((b, 0) ∈ S ∨ ∃ z, (z, 2) ∈ S ∧ z ≠ o ∧ L.SSameSide o z ∧ b ∈ line[ℝ, o, z] ∧
        ∀ z', (z', 2) ∈ S → z' ≠ o → L.SSameSide o z' → z' = z)

theorem endsDecode_of_good {o : P} {S : Finset (P × Fin 4)} {a b : P}
    (h : EndsGood o S a b) : endsDecode o S = {a, b} := by
  obtain ⟨L, hex, huniq, hab, haL, hbL, h0, ha0, hb⟩ := h
  have hline : endsLine o S = L := by
    unfold endsLine; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact huniq _ _ hex.choose_spec.choose_spec
  have hseen : endsSeen0 o S = {x | (x, 0) ∈ S ∧ x ∈ L} := by
    unfold endsSeen0; rw [hline]
  by_cases hb0 : (b, 0) ∈ S
  · have e : endsSeen0 o S = {a, b} := by
      rw [hseen]; ext x
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact h0 x h1 h2
      · rintro (rfl | rfl)
        · exact ⟨ha0, haL⟩
        · exact ⟨hb0, hbL⟩
    unfold endsDecode; rw [e, Set.ncard_pair hab, ite_eq_left_of_eq_true _ _ (eq_true le_rfl)]
  · obtain ⟨z, hz2, hzo, hzs, hbz, hzu⟩ := hb.resolve_left hb0
    have e : endsSeen0 o S = {a} := by
      rw [hseen]; ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        rcases h0 x h1 h2 with rfl | rfl
        · rfl
        · exact absurd h1 hb0
      · rintro rfl; exact ⟨ha0, haL⟩
    have eb : endsBeyond o S = {z} := by
      unfold endsBeyond; rw [hline]; ext z'
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact hzu z' h1 h2 h3
      · rintro rfl; exact ⟨hz2, hzo, hzs⟩
    have hoL : o ∉ L := hzs.2.1
    have ei : (L : Set P) ∩ (line[ℝ, o, z] : Set P) = {b} := by
      ext w
      simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hwL, hwz⟩
        by_contra hwb
        have hc : Collinear ℝ ({w, b, o, z} : Set P) :=
          collinear_insert_insert_of_mem_affineSpan_pair hwz hbz
        have hom : o ∈ line[ℝ, w, b] :=
          hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hwb
        exact hoL (affineSpan_pair_le_of_mem_of_mem hwL hbL hom)
      · rintro rfl; exact ⟨hbL, hbz⟩
    unfold endsDecode
    rw [e, Set.ncard_singleton, ite_eq_right_of_eq_false _ _ (eq_false (by norm_num)), eb, hline]
    simp only [Set.biUnion_singleton]
    rw [ei, Set.singleton_union]

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
