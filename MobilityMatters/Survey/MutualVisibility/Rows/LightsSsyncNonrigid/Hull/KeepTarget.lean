module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.Sharma2015Optimal.Program
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.Eligible
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.TargetSafe

@[expose] public section

/-!
# hullProg (hub task #1844, piece of #1933): a rigid round keeps the target edge

Status: PROVED (`keep_target`, a configuration lemma of the new program `hullProg`). New program
(#1844), no paper attribution and no row credit (coordinator ruling 28 Nov 2026).

| source | Lean name | status |
|---|---|---|
| a robot not seen is behind a seen `Off` robot or a seen robot is itself | `blocker` | PROVED |
| `Off` robots are not ahead of `i` along its move (Cand last clause) | `off_nonpos` | PROVED |
| no robot is beyond the target line (Cand side clause) | `side_nonpos` | PROVED |
| a rigid round keeps the target edge (new program, no source) | `keep_target` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.KeepTarget

open MobilityMatters MobilityMatters.Plane MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program

/-- Every other robot is seen, or hidden behind a seen `Off` robot in the same direction. -/
theorem blocker {k : ℕ} {c : Config k} {l : Fin k → Fin 2} (hI : Inv c l) {i j : Fin k}
    (hji : j ≠ i) : ∃ j', SeesOpaque c i j' ∧ ∃ μ : ℝ, 0 < μ ∧
      c j' - c i = μ • (c j - c i) ∧ (l j' = cOff ∨ j' = j) := by
  obtain ⟨j', hj'i, hs, μ, h0, h1, he⟩ := SeenFirst.seen_first k c hI.1 i j hji
  refine ⟨j', hs, μ, h0, he, ?_⟩
  rcases TargetSafe.fin2_cases (l j') with h | h
  · exact Or.inl h
  · right
    by_contra hne
    have hμ : μ < 1 := by
      rcases lt_or_eq_of_le h1 with h' | h'
      · exact h'
      · exfalso
        apply hne
        apply hI.1
        rw [h', one_smul] at he
        exact sub_left_injective he
    have hseg : c j' ∈ openSegment ℝ (c i) (c j) := by
      refine ⟨1 - μ, μ, by linarith, h0, by ring, ?_⟩
      rw [show c j' = c i + μ • (c j - c i) by rw [← he]; abel]
      module
    exact absurd (hI.2 j' h) (Eligible.not_ext_of_seg (Ne.symm hj'i) (Ne.symm hne) hseg)

/-- **(B)** No `Off` robot is ahead of `i` in the direction of its target. -/
theorem off_nonpos {k : ℕ} {c : Config k} {l : Fin k → Fin 2} (hI : Inv c l) {i : Fin k} {f : P}
    (hoff : ∀ x ∈ gview c l i, x.2 = cOff → inner ℝ (x.1 - c i) (f - c i) ≤ 0) :
    ∀ j, l j = cOff → inner ℝ (c j - c i) (f - c i) ≤ 0 := by
  intro j hj
  by_cases hji : j = i
  · subst hji
    simp
  obtain ⟨j', hs, μ, h0, he, hor⟩ := blocker hI hji
  have hj' : l j' = cOff := hor.elim id (fun h => by rw [h]; exact hj)
  have h2 : inner ℝ (c j' - c i) (f - c i) ≤ 0 :=
    hoff (c j', l j') (TargetSafe.mem_gview hs) hj'
  rw [he, real_inner_smul_left] at h2
  by_contra hX
  push Not at hX
  linarith [mul_pos h0 hX]

/-- **(A)** No robot is beyond the target line of `i`. -/
theorem side_nonpos {k : ℕ} {c : Config k} {l : Fin k → Fin 2} (hI : Inv c l) {i : Fin k} {f : P}
    (hside : ∀ x ∈ pts (gview c l i), inner ℝ (x - f) (f - c i) ≤ 0)
    (hoff : ∀ x ∈ gview c l i, x.2 = cOff → inner ℝ (x.1 - c i) (f - c i) ≤ 0) :
    ∀ j, inner ℝ (c j - f) (f - c i) ≤ 0 := by
  have hN : 0 ≤ inner ℝ (f - c i) (f - c i) := real_inner_self_nonneg
  intro j
  have e : c j - f = (c j - c i) - (f - c i) := by abel
  by_cases hji : j = i
  · subst hji
    rw [e, sub_self, zero_sub, inner_neg_left]
    linarith
  obtain ⟨j', hs, μ, h0, he, hor⟩ := blocker hI hji
  rcases hor with hj' | rfl
  · have h2 : inner ℝ (c j' - c i) (f - c i) ≤ 0 :=
      hoff (c j', l j') (TargetSafe.mem_gview hs) hj'
    rw [he, real_inner_smul_left] at h2
    have h3 : inner ℝ (c j - c i) (f - c i) ≤ 0 := by
      by_contra hX
      push Not at hX
      linarith [mul_pos h0 hX]
    rw [e, inner_sub_left]
    linarith
  · exact hside _ (TargetSafe.mem_pts (TargetSafe.mem_gview hs))

/-- **A rigid round keeps the target edge**: from a configuration with the invariant, if the
extreme robots stay, `Ext` colours stay, and every robot that is not extreme is translated by the
same vector `w = θ (f - c i)`, `0 ≤ θ < 1`, where `f` is a target of the robot `i` (not extreme),
then `i` still has a target, at most `(1 - θ)` times as far. -/
theorem keep_target {k : ℕ} {c c' : Config k} {l l' : Fin k → Fin 2} (hI : Inv c l)
    (hI' : Inv c' l') (hext : ∀ j, ExtIn c j → c' j = c j)
    (hcol : ∀ j, l j = cExt → l' j = cExt) {w : P} (hw : ∀ j, ¬ ExtIn c j → c' j = c j + w)
    {i : Fin k} (hi : ¬ ExtIn c i) {f : P} (hT : Target (c i) (gview c l i) f) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hwθ : w = θ • (f - c i)) :
    ∃ f', Target (c' i) (gview c' l' i) f' ∧ dist (c' i) f' ≤ (1 - θ) * dist (c i) f := by
  classical
  obtain ⟨c0, d0, hC, hfoot, -⟩ := hT
  have hperp := TargetSafe.cand_perp hC
  rw [← hfoot] at hperp
  have hfp := Eligible.foot_perp (p := c i) hC.2.2.1
  rw [← hfoot] at hfp
  obtain ⟨hc0, hd0, hcd, hfo, hfne, hside, hoff⟩ := hC
  rw [← hfoot] at hfo hfne hside hoff
  have hN : 0 < inner ℝ (f - c i) (f - c i) := real_inner_self_pos.2 (sub_ne_zero.2 hfne)
  have h1θ : 0 < 1 - θ := by linarith
  have hci : c' i = c i + θ • (f - c i) := by rw [hw i hi, hwθ]
  have hB := off_nonpos hI hoff
  have hA := side_nonpos hI hside hoff
  have hoffOf : ∀ j, ¬ ExtIn c j → l j = cOff := fun j hj =>
    (TargetSafe.fin2_cases (l j)).resolve_right (fun h => hj (hI.2 j h))
  obtain ⟨a, ha0, hla⟩ := TargetSafe.of_mem_gview hc0
  obtain ⟨b, hb0, hlb⟩ := TargetSafe.of_mem_gview hd0
  change c a = c0 at ha0
  change l a = cExt at hla
  change c b = d0 at hb0
  change l b = cExt at hlb
  subst ha0 hb0
  have hEa : ExtIn c a := hI.2 a hla
  have hEb : ExtIn c b := hI.2 b hlb
  -- the ends of the edge are still seen
  have hsee : ∀ a b : Fin k, ExtIn c a → ExtIn c b → f ∈ openSegment ℝ (c a) (c b) →
      inner ℝ (c a - f) (f - c i) = 0 → inner ℝ (c b - f) (f - c i) = 0 →
      SeesOpaque c' i a := by
    intro a b hEa hEb hfab hpa hpb m hmi hma hm
    rw [hext a hEa] at hm
    obtain ⟨s, hs0, hs1, hse⟩ := SeenFirst.openSegment_sub hm
    have hval : inner ℝ (c' m - c' i) (f - c i) =
        s * ((1 - θ) * inner ℝ (f - c i) (f - c i)) := by
      rw [hse, real_inner_smul_left]
      congr 1
      have e : c a - c' i = (c a - f) + (1 - θ) • (f - c i) := by rw [hci]; module
      rw [e, inner_add_left, hpa, real_inner_smul_left]
      ring
    have hpos : 0 < (1 - θ) * inner ℝ (f - c i) (f - c i) := mul_pos h1θ hN
    by_cases hEm : ExtIn c m
    · have hcm : c' m = c m := hext m hEm
      have hmb : m ≠ b := by
        rintro rfl
        have h2 : inner ℝ (c' m - c' i) (f - c i) = (1 - θ) * inner ℝ (f - c i) (f - c i) := by
          have e : c' m - c' i = (c m - f) + (1 - θ) • (f - c i) := by rw [hcm, hci]; module
          rw [e, inner_add_left, hpb, real_inner_smul_left]
          ring
        rw [hval] at h2
        nlinarith
      apply hEm
      have hconv := convex_convexHull ℝ (c '' {j | j ≠ m})
      have hai : c i ∈ convexHull ℝ (c '' {j | j ≠ m}) :=
        subset_convexHull ℝ _ ⟨i, Ne.symm hmi, rfl⟩
      have haa : c a ∈ convexHull ℝ (c '' {j | j ≠ m}) :=
        subset_convexHull ℝ _ ⟨a, Ne.symm hma, rfl⟩
      have hab : c b ∈ convexHull ℝ (c '' {j | j ≠ m}) :=
        subset_convexHull ℝ _ ⟨b, Ne.symm hmb, rfl⟩
      have hfS : f ∈ convexHull ℝ (c '' {j | j ≠ m}) := hconv.openSegment_subset haa hab hfab
      have hpS : c' i ∈ convexHull ℝ (c '' {j | j ≠ m}) := by
        rw [hci]
        apply hconv.segment_subset hai hfS
        exact ⟨1 - θ, θ, h1θ.le, hθ0, by ring, by module⟩
      rw [← hcm]
      exact hconv.openSegment_subset hpS haa hm
    · have hBm := hB m (hoffOf m hEm)
      have e : c' m - c' i = c m - c i := by rw [hw m hEm, hw i hi]; abel
      rw [e] at hval
      have := mul_pos hs0 hpos
      linarith
  have hSa := hsee a b hEa hEb hfo hperp.1 hperp.2
  have hSb := hsee b a hEb hEa (by rw [openSegment_symm]; exact hfo) hperp.2 hperp.1
  -- the foot is unchanged
  have hfoot' : foot (c' i) (c a) (c b) = f := by
    obtain ⟨t, -, -, ht⟩ := SeenFirst.openSegment_sub hfo
    refine Eligible.foot_eq hcd t ht ?_
    have e : f - c' i = (1 - θ) • (f - c i) := by rw [hci]; module
    rw [e, real_inner_smul_left, hfp, mul_zero]
  have e : f - c' i = (1 - θ) • (f - c i) := by rw [hci]; module
  have hC' : Cand (c' i) (gview c' l' i) (c a) (c b) := by
    unfold Cand
    rw [hfoot']
    refine ⟨?_, ?_, hcd, hfo, ?_, ?_, ?_⟩
    · have h := Eligible.mem_gview c' l' (Or.inr hSa)
      rwa [hext a hEa, hcol a hla] at h
    · have h := Eligible.mem_gview c' l' (Or.inr hSb)
      rwa [hext b hEb, hcol b hlb] at h
    · intro h
      have h0 : (1 - θ) • (f - c i) = 0 := by rw [← e, h, sub_self]
      rcases smul_eq_zero.1 h0 with h0 | h0
      · linarith
      · exact hfne (sub_eq_zero.1 h0)
    · intro x hx
      obtain ⟨m, rfl⟩ := Eligible.of_mem_pts hx
      rw [e, real_inner_smul_right]
      refine mul_nonpos_of_nonneg_of_nonpos h1θ.le ?_
      by_cases hEm : ExtIn c m
      · rw [hext m hEm]
        exact hA m
      · have hBm := hB m (hoffOf m hEm)
        have e2 : c' m - f = (c m - c i) + (θ - 1) • (f - c i) := by
          rw [hw m hEm, hwθ]; module
        rw [e2, inner_add_left, real_inner_smul_left]
        nlinarith
    · intro x hx hxoff
      obtain ⟨m, hm1, hm2⟩ := TargetSafe.of_mem_gview hx
      rw [← hm1, e, real_inner_smul_right]
      refine mul_nonpos_of_nonneg_of_nonpos h1θ.le ?_
      have hlm : l m = cOff := (TargetSafe.fin2_cases (l m)).resolve_right (fun h => by
        have h2 := hcol m h
        rw [hm2, hxoff] at h2
        exact absurd h2 (by decide))
      have hBm := hB m hlm
      by_cases hEm : ExtIn c m
      · have e2 : c' m - c' i = (c m - c i) - θ • (f - c i) := by
          rw [hext m hEm, hci]; abel
        rw [e2, inner_sub_left, real_inner_smul_left]
        nlinarith
      · have e2 : c' m - c' i = c m - c i := by rw [hw m hEm, hw i hi]; abel
        rw [e2]
        exact hBm
  obtain ⟨f', hf'⟩ := Eligible.target_of_cand hC'
  refine ⟨f', hf', ?_⟩
  obtain ⟨-, -, -, -, hmin⟩ := hf'
  have h := hmin _ _ hC'
  rw [hfoot'] at h
  have e3 : c' i - f = (1 - θ) • (c i - f) := by rw [hci]; module
  have e4 : dist (c' i) f = (1 - θ) * dist (c i) f := by
    rw [dist_eq_norm, dist_eq_norm, e3, norm_smul, Real.norm_eq_abs, abs_of_pos h1θ]
  exact h.trans e4.le

end MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.KeepTarget
