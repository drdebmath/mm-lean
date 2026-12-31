module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets

@[expose] public section

/-!
# Shared helper: radial images keep the clockwise angle sequences

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform arXiv Lemma 5.3.10 pp. 65–66 (proof) | `dup_fg_radial_alphaSeq` | PROVED |

One proof, shared by `AsyncCirclePhaseFinishGeom` (`fg_radial_alphaSeq`) and
`AsyncCircleStdRulesOk` (`sro_radial_alphaSeq`), which apply it.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- Moving every point along its own ray from the common centre keeps the clockwise angle
sequences. -/
theorem dup_fg_radial_alphaSeq {I S : Finset P} {f : P → P} (hc : center S = center I)
    (_hCI : ¬ IsCoRadial I) (hCS : ¬ IsCoRadial S) (h2 : 2 ≤ I.card)
    (himg : I.image f = S) (hinj : Set.InjOn f (I : Set P))
    (hray : ∀ x ∈ I, ∃ t : ℝ, 0 < t ∧ f x - center I = t • (x - center I)) :
    ∀ x ∈ I, alphaSeq S (f x) = alphaSeq I x := by
  have hcard : S.card = I.card := by
    rw [← himg]; exact Finset.card_image_of_injOn hinj
  have hfI : ∀ x ∈ I, f x ∈ S := fun x hx => by
    rw [← himg]; exact Finset.mem_image_of_mem _ hx
  have harg : ∀ x ∈ I, argAt (center I) (f x) = argAt (center I) x := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := hray x hx
    have hz : (⟨(f x - center I).ofLp 0, (f x - center I).ofLp 1⟩ : ℂ) =
        (t : ℂ) * ⟨(x - center I).ofLp 0, (x - center I).ofLp 1⟩ := by
      rw [hxt]; apply Complex.ext <;> simp
    unfold argAt
    rw [hz, Complex.arg_real_mul _ ht]
  have hcwf : ∀ a ∈ I, ∀ b ∈ I, cw (center I) (f a) (f b) = cw (center I) a b := by
    intro a ha b hb
    unfold cw
    rw [harg a ha, harg b hb]
  have hnext : ∀ y ∈ I, cwNext S (f y) = f (cwNext I y) := by
    intro y hy
    have he : (I.erase y).Nonempty :=
      Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hy]; omega)
    obtain ⟨hm, hmin⟩ := fc_next_spec he
    have hmS := Finset.mem_of_mem_erase hm
    have hmy := Finset.ne_of_mem_erase hm
    apply fc_next_eq hCS
    · exact Finset.mem_erase.2 ⟨fun h => hmy (hinj hmS hy h), hfI _ hmS⟩
    · intro z' hz'
      obtain ⟨hz'ne, hz'T⟩ := Finset.mem_erase.1 hz'
      rw [← himg] at hz'T
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'T
      have hzy : z ≠ y := fun h => hz'ne (by rw [h])
      rw [hc, hcwf y hy _ hmS, hcwf y hy z hz]
      exact hmin z (Finset.mem_erase.2 ⟨hzy, hz⟩)
  have htheta : ∀ a ∈ I, ∀ b ∈ I, theta S (f a) (f b) = theta I a b := by
    intro a ha b hb
    obtain ⟨s, hs, has⟩ := hray a ha
    obtain ⟨t, ht, hbt⟩ := hray b hb
    unfold theta EuclideanGeometry.angle
    rw [hc]
    simp only [vsub_eq_sub]
    rw [has, hbt, InnerProductGeometry.angle_smul_left_of_pos _ _ hs,
      InnerProductGeometry.angle_smul_right_of_pos _ _ ht]
  intro x hx
  have hseq : ∀ k, cwSeq S (f x) k = f (cwSeq I x k) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [fc_seq_succ, fc_seq_succ, ih, hnext _ (fc_seq_mem hx k)]
  apply List.ext_getElem
  · simp [alphaSeq, hcard]
  · intro i h1 h2
    simp only [alphaSeq, List.getElem_ofFn]
    rw [hseq, hseq, htheta _ (fc_seq_mem hx _) _ (fc_seq_mem hx _)]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
