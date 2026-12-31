module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleWalkerGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry

@[expose] public section

/-!
# Five robots in ASYNC, ordinary unlocked walkers: the walker targets are a relocation of the middle set

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 73–75, Lemma 5.3.11 pp. 66–67 (subtask of #1657) | `fsuo_reloc` | PROVED |

Proof (the `n > 5` argument `msg_source_target_relocation`, with the radial facts of
`movable_class_radial_geometry` in place of `ManyLinkRadialFacts`). Since `A` is unlocked and
`W = fiveWalker A = walkersOnSEC A` is non-empty, `W` is the picked improvable class: it is
movable, has an unsatisfied point (so a target map exists and `target A` is injective on `A`), and
every walker reaches its target in `A`. The middle set `M` has `SED(M) = SED(A)`,
`I(M) = W.image (antiFoot A)` and `E(M) = A \ W`. The relocation sends `antiFoot A w` to
`target A w`: on `SEC(M)` (`std_target_onSEC`), and in the sector of `E(M) ⊆ A.erase w` of `w`,
since `antiFoot A w` has the argument of `w`. The hypotheses `hvA`, `hvB`, `ht`, `hfix`,
`hguard`, `hb` are not needed.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Relocation step for five robots in ASYNC with an unlocked configuration `A` (Flocchini2017Uniform, Thm 5.4.3, Lemma 5.3.11).

Hypotheses: `h` says `A → B` is a valid chain link for `fiveWalker`/`fiveFinish` with 5 robots (so all points of `A` lie on its smallest enclosing circle and `fiveWalker A` is non-empty); `hu` says `A` is not locked; `hW` says the five-robot walkers are exactly `walkersOnSEC A`. The hypotheses `hvA`, `hvB`, `ht`, `hfix`, `hguard`, `hb` are accepted but unused.

Result: with `W = fiveWalker A` and middle set `M = (A \ W) ∪ W.image (antiFoot A)`, the map sending each anti-footprint `antiFoot A w` to the walker's target `target A w` is a relocation of `M`, whose image is `(fiveWalker A).image (target A)`: it is injective, its values lie on `SEC(M)` in the sector of the same point, and it is onto the walkers' targets.

Proof: `W` is the picked improvable class, hence movable with an unsatisfied point, so a target map exists and `target A` is injective on `A`; the radial facts of `movable_class_radial_geometry` give `SEC(M) = SEC(A)`, `I(M) = W.image (antiFoot A)` and `E(M) = A \ W`; an anti-footprint has the argument of its walker, giving the sector condition. -/
theorem fsuo_reloc {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v) (hvB : IsAxis B v)
    (ht : A.image (target A) = B.image (target B))
    (hfix : ∀ x ∈ A \ fiveWalker A, target A x = target B x)
    (hu : ¬ IsLocked A)
    (hguard :
      let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
      ¬ FiveBiFinishCase (extPts M ∪ principalReloc M) (principalReloc M))
    (hb : ¬ FiveBiWalkerCase (footSet A))
    (hW : fiveWalker A = walkersOnSEC A) :
    IsRelocation ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) ((fiveWalker A).image (target A)) := by
  have _u1 := hvA
  have _u2 := hvB
  have _u3 := ht
  have _u4 := hfix
  have _u5 := hguard
  have _u6 := hb
  obtain ⟨-, hAv, hsec, hWne, -⟩ := h
  have hr := ft_radius_pos hAv
  -- the walkers are the picked improvable class
  have himp : IsImprovable A (fiveWalker A) := by
    have hne : (walkersOnSEC A).Nonempty := hW ▸ hWne
    have hn : ¬ numClasses A ≤ 1 := by
      intro hn
      simp [walkersOnSEC, hn] at hne
    have hwe : walkersOnSEC A = pickClass A (IsImprovable A) := by
      rw [walkersOnSEC, ite_eq_right hn, ite_eq_left hu]
    rw [hW, hwe]
    rw [hwe] at hne
    by_cases hF : (A.filter fun x => IsImprovable A (analogyClass A x)).Nonempty
    · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hF.image (mu A)))
      rw [pickClass, dite_eq_left hF, ← he]
      exact (Finset.mem_filter.mp hx).2
    · exact absurd hne (by rw [pickClass, dite_eq_right hF]; simp)
  have hM : IsMovable A (fiveWalker A) := himp.1
  obtain ⟨-, hinj, -, hcen, -, -, -, -, -, hintEq, hext, -⟩ :=
    movable_class_radial_geometry hAv hsec hM
  set W := fiveWalker A with hWdef
  set M := (A \ W) ∪ W.image (antiFoot A) with hMdef
  have hWsub : W ⊆ A := by
    obtain ⟨x, -, hx⟩ := hM.1
    rw [hx]
    exact Finset.filter_subset _ _
  have hEne : (A \ W).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hM.2.1 (Finset.Subset.antisymm hWsub hsub)
  have hrM : radius M = radius A := by
    obtain ⟨e, he⟩ := hEne
    have h1 : OnSEC M e := (fc_ext_mem (show e ∈ extPts M by rw [hext]; exact he)).2
    have h2 : dist e (center A) = radius A := hsec e (Finset.mem_sdiff.1 he).1
    unfold OnSEC at h1
    rw [hcen] at h1
    linarith
  -- a target map exists, so `target A` is injective on `A`
  have htarget : ∃ τ, IsTargetMap A τ := by
    obtain ⟨w, hw, hns⟩ := himp.2.1
    by_contra hnone
    apply hns
    unfold Satisfied
    rw [mlg_foot_self hr (hsec w (hWsub hw))]
    unfold target
    rw [dite_eq_right hnone]
  have htinj : Set.InjOn (target A) (A : Set P) := by
    intro x hx y hy he
    have htc : target A = Classical.choose htarget := by
      funext z
      unfold target
      rw [dite_eq_left htarget]
    rw [htc] at he
    obtain ⟨σ, φ, τ, hσ, -, hτ, hcomp, -⟩ := Classical.choose_spec htarget
    rw [hcomp x hx, hcomp y hy] at he
    exact hσ.1.injOn hx hy (hτ.1.injOn (hσ.1.mapsTo hx) (hσ.1.mapsTo hy) he)
  -- each walker's target is in the sector of its anti-footprint
  have hsect : ∀ w ∈ W,
      SameSector (center M) (extPts M) (antiFoot A w) (target A w) := by
    intro w hw
    have hreach := himp.2.2 w hw
    have harg : argAt (center A) (antiFoot A w) = argAt (center A) w :=
      mlg_arg (by norm_num : (0 : ℝ) < 1 / 3) (mlg_anti_sub hr (hsec w (hWsub hw)))
    have he : ∀ e ∈ extPts M, e ∈ A.erase w := by
      intro e he
      rw [hext] at he
      obtain ⟨heA, heW⟩ := Finset.mem_sdiff.mp he
      exact Finset.mem_erase.mpr ⟨fun h => heW (by rw [h]; exact hw), heA⟩
    rw [hcen]
    rcases hreach with hreach | hreach
    · exact Or.inl fun e he' => by
        simpa only [cw, harg] using hreach e (he e he')
    · exact Or.inr fun e he' => by
        simpa only [cw, harg] using hreach e (he e he')
  have hwit : ∀ z ∈ intPts M, ∃ w ∈ W, antiFoot A w = z := by
    intro z hz
    rw [hintEq] at hz
    exact Finset.mem_image.mp hz
  choose! src hsrcW hsrcEq using hwit
  refine ⟨fun z => target A (src z), ⟨?_, ?_⟩, ?_⟩
  · intro x hx y hy he
    have hxy : src x = src y :=
      htinj (hWsub (hsrcW x hx)) (hWsub (hsrcW y hy)) he
    calc x = antiFoot A (src x) := (hsrcEq x hx).symm
      _ = antiFoot A (src y) := by rw [hxy]
      _ = y := hsrcEq y hy
  · intro z hz
    refine ⟨?_, ?_⟩
    · show dist (target A (src z)) (center M) = radius M
      rw [hcen, hrM]
      exact std_target_onSEC hAv hsec (hWsub (hsrcW z hz))
    · have hs := hsect _ (hsrcW z hz)
      rw [hsrcEq z hz] at hs
      exact hs
  · ext q
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hz : antiFoot A w ∈ intPts M := by
        rw [hintEq]
        exact Finset.mem_image_of_mem _ hw
      refine ⟨antiFoot A w, hz, ?_⟩
      have hEq : src (antiFoot A w) = w := by
        apply hinj (hWsub (hsrcW _ hz)) (hWsub hw)
        simp only [ite_eq_left (hsrcW _ hz), ite_eq_left hw]
        exact hsrcEq _ hz
      rw [hEq]
    · rintro ⟨z, hz, rfl⟩
      exact ⟨src z, hsrcW z hz, rfl⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
