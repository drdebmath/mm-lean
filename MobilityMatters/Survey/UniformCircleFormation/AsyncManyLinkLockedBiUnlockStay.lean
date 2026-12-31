module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedBiUnlockStayHex
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LteDotNe
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LteReflectInvol

@[expose] public section

/-!
# A class of the fixed points that becomes non-movable was already non-movable

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.12 p. 69 (the n = 6 alternative). Subtask of #1045 (Lemma 5.3.12, Bi-aperiodic
locked case).

Proof. Suppose `K` (the class of `z`) is movable in `A`; then `K ≠ U = {p, q}`, the non-movable
class of `A` (`locked_bi_nonmovable`). With the axis `v` of `A` (`lcl_bi_axis`), `A \ U` lies
strictly on one side of `ℓ'` (`lcl_bi_side`). `B \ K` lies in an open half-plane
(`lcl_nonmovable_halfplane`); since `B` keeps the axis and `B \ K` is symmetric, adding the mirror
inequality bounds it by `ℓ'` too, on the side of `U`. So no point of `A \ W` outside `K ∪ U` exists:
`A = W ∪ K ∪ U`, three classes of at most two points, so `n = 6` and no point is on the axis. The
walker next to `U` then reaches its target (`mllbs_hex_reachable`, subtask #1081), reachability
spreads over its class (`lct_transport`), and `W` is improvable, contradicting that `A` is locked.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.12 p. 69 (the n = 6 alternative) | `mllb_nonmovable_stays` | PROVED (through subtask #1081 `mllbs_hex_reachable`; standard axioms only) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- A nonzero vector `v` has nonzero self dot product `dot v v`. -/
private theorem mllbs_dot_self_ne {v : P} (hv : v ≠ 0) : dot v v ≠ 0 := by
  exact ucf_dot_self_ne hv

/-- Reflection in the line through `c` with axis direction `v` (where `dot v v ≠ 0`) is an involution: reflecting any point `y` twice returns `y`. -/
private theorem mllbs_reflect_invol {c v : P} (hs : dot v v ≠ 0) (y : P) :
    reflect c v (reflect c v y) = y :=
  ucf_reflect_invol hs y

/-- For `dot v v ≠ 0`, the sum of `dot d` applied to `x - c` and to its mirror image `reflect c v x - c` equals `(2 * dot d v / dot v v) * dot v (x - c)`: the symmetrised half-plane quantity depends only on the component of `x - c` along `v`. -/
private theorem mllbs_dot_reflect_add (c v d x : P) (hs : dot v v ≠ 0) :
    dot d (reflect c v x - c) + dot d (x - c) = (2 * dot d v / dot v v) * dot v (x - c) := by
  simp only [dot] at hs
  simp only [reflect, dot, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hs]
  ring

/-- Real-number sign contradiction: `s * dp > 0` and `t * dp ≤ 0` force `s` and `t` to have opposite signs (or `t = 0`), so `s * dx > 0` and `t * dx > 0` cannot both hold. -/
private theorem mllbs_sign {s t dp dx : ℝ} (h1 : 0 < s * dp) (h2 : t * dp ≤ 0)
    (h3 : 0 < s * dx) (h4 : 0 < t * dx) : False := by
  rcases lt_trichotomy dp 0 with hd | hd | hd
  · have hs : s < 0 := by nlinarith
    have ht : 0 ≤ t := by nlinarith
    have hx : dx < 0 := by nlinarith
    nlinarith
  · rw [hd, mul_zero] at h1
    exact lt_irrefl _ h1
  · have hs : 0 < s := by nlinarith
    have ht : t ≤ 0 := by nlinarith
    have hx : 0 < dx := by nlinarith
    nlinarith

/-- If `y` lies in the analogy class of `x` in `S`, then the analogy classes of `y` and `x` in `S` coincide. -/
private theorem mllbs_class_eq {S : Finset P} {x y : P} (h : y ∈ analogyClass S x) :
    analogyClass S y = analogyClass S x := by
  have hy := (Finset.mem_filter.1 h).2
  ext u
  simp only [analogyClass, Finset.mem_filter, hy]

/-- A point `x` of `S` belongs to its own analogy class in `S`. -/
private theorem mllbs_self_mem {S : Finset P} {x : P} (hx : x ∈ S) : x ∈ analogyClass S x :=
  Finset.mem_filter.2 ⟨hx, rfl⟩

/-- Lemma 5.3.12, Bi-aperiodic locked case: if `T = E(M) ∪ P = B` is locked, a class of `A \ W`
that is non-movable in `B` was non-movable in `A` (the alternative forces `n = 6` and makes the
walkers improvable in `A`, contradicting `hl`). -/
theorem mllb_nonmovable_stays {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (hl : IsLocked A) (hc : numClasses B = numClasses A)
    (hsep : ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e)
    (hR : tentativeFinish (manyLinkMiddle A) = principalReloc (manyLinkMiddle A))
    (hbi : alphaMin A = betaMin A)
    (hBT : B = extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A))
    (hT : IsLocked B)
    (hWU : IsUnlocking A (stdWalker A))
    (hPL : principalReloc (manyLinkMiddle A) = manyLinkLanding A)
    (hPm : IsMovable B (principalReloc (manyLinkMiddle A)))
    (hcl : ∀ x ∈ A \ stdWalker A, analogyClass B x = analogyClass A x)
    {z : P} (hz : z ∈ A \ stdWalker A) (hK : ¬ IsMovable B (analogyClass B z)) :
    ¬ IsMovable A (analogyClass A z) := by
  intro hKm
  obtain ⟨hcardA, hAv, hAsec, -, -⟩ := h
  have hBi : IsBiAperiodic A := ⟨locked_sec_aperiodic hAv hAsec hl, hbi⟩
  obtain ⟨v, hax, hclv⟩ := lcl_bi_axis hAv hAsec hBi
  have hs : dot v v ≠ 0 := mllbs_dot_self_ne hax.1
  obtain ⟨p, hpA, q, hqA, -, hUcl, hUnm, hUuniq⟩ := locked_bi_nonmovable hAv hAsec hl hbi
  have hUnm' : ¬ IsMovable A (analogyClass A p) := by rw [hUcl]; exact hUnm
  have hnotU : ∀ y, IsMovable A (analogyClass A y) → y ∉ analogyClass A p := by
    intro y hmv hy
    rw [mllbs_class_eq hy] at hmv
    exact hUnm' hmv
  have hnotU' : ∀ y, IsMovable A (analogyClass A y) → p ∉ analogyClass A y := by
    intro y hmv hpy
    rw [← mllbs_class_eq hpy] at hmv
    exact hUnm' hmv
  obtain ⟨w, hwA, hWeq⟩ := hm.movable.1
  have hWm : IsMovable A (analogyClass A w) := hWeq ▸ hm.movable
  have hzA : z ∈ A := (Finset.mem_sdiff.1 hz).1
  have hzW : z ∉ stdWalker A := (Finset.mem_sdiff.1 hz).2
  have hpW : p ∉ stdWalker A := by rw [hWeq]; exact hnotU' w hWm
  have hpK : p ∉ analogyClass A z := hnotU' z hKm
  set c := center A with hcdef
  -- the half-plane of `U` in `A`
  obtain ⟨t, ht1, ht2⟩ := lcl_bi_side hAv hAsec hax hclv hpA hUnm'
  -- the half-plane of `K` in `B`
  have hext : extPts (manyLinkMiddle A) = A \ stdWalker A := hm.external
  have hAWB : ∀ x ∈ A \ stdWalker A, x ∈ B := by
    intro x hx
    rw [hBT, hext]
    exact Finset.mem_union_left _ hx
  have hzB : z ∈ B := hAWB z hz
  have hpB : p ∈ B := hAWB p (Finset.mem_sdiff.2 ⟨hpA, hpW⟩)
  have hKB : analogyClass B z = analogyClass A z := hcl z hz
  have hproper : analogyClass B z ≠ B := by
    intro heq
    apply hpK
    rw [← hKB, heq]
    exact hpB
  obtain ⟨d, hd⟩ := (lcl_nonmovable_halfplane hg.valid hg.onSEC ⟨z, hzB, rfl⟩ hproper).1 hK
  have hcB : center B = c := hg.center_eq
  have hBax : B.image (reflect c v) = B := by
    have := (hg.axes v hax).2
    rwa [hcB] at this
  have hKz : analogyClass A z = {z, reflect c v z} := hclv z hzA
  -- symmetrised half-plane: `s * dot v (x - c) > 0` on `B \ K`
  have hsym : ∀ x ∈ A \ stdWalker A, x ∉ analogyClass A z →
      0 < (2 * dot d v / dot v v) * dot v (x - c) := by
    intro x hx hxK
    have hxB := hAWB x hx
    have hrB : reflect c v x ∈ B := by
      rw [← hBax]
      exact Finset.mem_image_of_mem _ hxB
    have hrK : reflect c v x ∉ analogyClass A z := by
      intro hr
      apply hxK
      rw [hKz] at hr ⊢
      rcases Finset.mem_insert.1 hr with h1 | h1
      · rw [← mllbs_reflect_invol hs x, h1]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · rw [Finset.mem_singleton] at h1
        rw [← mllbs_reflect_invol hs x, h1, mllbs_reflect_invol hs z]
        exact Finset.mem_insert_self _ _
    have h1 := hd x (Finset.mem_sdiff.2 ⟨hxB, by rw [hKB]; exact hxK⟩)
    have h2 := hd (reflect c v x) (Finset.mem_sdiff.2 ⟨hrB, by rw [hKB]; exact hrK⟩)
    rw [hcB] at h1 h2
    rw [← mllbs_dot_reflect_add c v d x hs]
    linarith
  have hp1 := hsym p (Finset.mem_sdiff.2 ⟨hpA, hpW⟩) hpK
  have hp2 := ht2 p (mllbs_self_mem hpA)
  -- every point of `A` lies in `W ∪ K ∪ U`
  have hcov : A ⊆ analogyClass A w ∪ analogyClass A z ∪ analogyClass A p := by
    intro x hx
    by_cases hxW : x ∈ stdWalker A
    · rw [hWeq] at hxW
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hxW)
    by_cases hxK : x ∈ analogyClass A z
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxK)
    by_cases hxU : x ∈ analogyClass A p
    · exact Finset.mem_union_right _ hxU
    exfalso
    exact mllbs_sign hp1 hp2 (hsym x (Finset.mem_sdiff.2 ⟨hx, hxW⟩) hxK) (ht1 x hx hxU)
  have hc2 : ∀ y ∈ A, (analogyClass A y).card ≤ 2 := by
    intro y hy
    rw [hclv y hy]
    exact Finset.card_le_two
  have hle : A.card ≤ (analogyClass A w).card + (analogyClass A z).card +
      (analogyClass A p).card :=
    (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hw2 := hc2 w hwA
  have hz2 := hc2 z hzA
  have hp2' := hc2 p hpA
  have hcard6 : A.card = 6 := by omega
  have hoff : ∀ x ∈ A, reflect (center A) v x ≠ x := by
    intro x hx hrx
    have h1 : (analogyClass A x).card = 1 := by
      rw [hclv x hx, hrx, Finset.insert_eq_of_mem (Finset.mem_singleton_self x)]
      exact Finset.card_singleton x
    rcases Finset.mem_union.1 (hcov hx) with hx' | hx'
    · rcases Finset.mem_union.1 hx' with hx'' | hx''
      · rw [mllbs_class_eq hx''] at h1
        omega
      · rw [mllbs_class_eq hx''] at h1
        omega
    · rw [mllbs_class_eq hx'] at h1
      omega
  -- the walker next to `U`
  obtain ⟨-, -, a, haW, y, hyA, hcons, hynm⟩ := hWU
  have hyU : analogyClass A y = analogyClass A p := (hUuniq y hyA hynm).trans hUcl.symm
  have haA : a ∈ A := by rw [hWeq] at haW; exact (Finset.mem_filter.1 haW).1
  have haW' : a ∈ analogyClass A w := by rw [← hWeq]; exact haW
  have haM : IsMovable A (analogyClass A a) := by rw [mllbs_class_eq haW']; exact hWm
  have hap : a ≠ reflect (center A) v y := by
    intro hay
    apply hnotU a haM
    rw [← hyU, hclv y hyA, hay]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hpos : ∀ x ∈ A, x ≠ y → x ≠ reflect (center A) v y →
      0 < t * dot v (x - center A) := by
    intro x hx hxy hxr
    apply ht1 x hx
    rw [← hyU, hclv y hyA]
    intro hm'
    rcases Finset.mem_insert.1 hm' with h1 | h1
    · exact hxy h1
    · exact hxr (Finset.mem_singleton.1 h1)
  have hneg : t * dot v (y - center A) ≤ 0 := by
    apply ht2
    rw [← hyU]
    exact mllbs_self_mem hyA
  have hcons' : Consecutive A y a := ⟨hcons.1.symm, hcons.2.symm⟩
  have hreach := mllbs_hex_reachable hAv hAsec hBi hcard6 hax hclv hoff hyA haA hcons' hap
    hpos hneg
  -- transport to the whole walker class
  have hex : ∃ τ, IsTargetMap A τ := lct_axis_exists_target hAv hAsec ⟨v, hax⟩
  have htgt : ∀ x, target A x = Classical.choose hex x := by
    intro x
    unfold target
    simp only [hex, dite_true]
  have hspec := Classical.choose_spec hex
  apply hl.2
  refine ⟨stdWalker A, hm.movable, hm.some_unsatisfied, ?_⟩
  intro x hx
  have hxA : x ∈ A := by rw [hWeq] at hx; exact (Finset.mem_filter.1 hx).1
  have hmu : mu A a = mu A x := by
    rw [hWeq] at hx haW
    exact (Finset.mem_filter.1 haW).2.trans (Finset.mem_filter.1 hx).2.symm
  have := (lct_transport hAv hAsec hspec haA hxA hmu).2.1
  rw [htgt] at hreach ⊢
  exact this hreach

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
