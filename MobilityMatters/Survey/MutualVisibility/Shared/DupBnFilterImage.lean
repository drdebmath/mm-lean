module

public import Mathlib.Tactic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

/-!
# Shared finset-image helpers (mutual visibility, one axis)

Status: PROVED.  One proof each of the six helpers formerly proved twice:
as `bn_*` in `LightsAsyncOneAxis/Poudel2021FaultTolerant/BridgeNC` and as
`sf_*` in `LightsAsyncOneAxis/Poudel2021FaultTolerant/SafetyFrame`.  The
`bn_*` names are now thin applications of these; the private `sf_*` copies
are deleted.  No survey claim.
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared

/-- Filtering the image of a finset commutes with applying `f` to a filtered
finset, when the predicates match under `f`: the hypothesis `h` says that for
every `x`, `b (f x)` holds exactly when `a x` holds. Hence the elements of
`A.image f` satisfying `b` are exactly the images of the elements of `A`
satisfying `a`. -/
theorem dup_bn_filter_image {α β : Type*} [DecidableEq β] (A : Finset α)
    (f : α → β) (a : α → Prop) (b : β → Prop) [DecidablePred a] [DecidablePred b]
    (h : ∀ x, b (f x) ↔ a x) :
    (A.image f).filter b = (A.filter a).image f := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, (h x).mp hy⟩, rfl⟩
  · rintro ⟨x, ⟨hx, ha⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, (h x).mpr ha⟩

/-- The image of a finset under `f` is nonempty exactly when the finset
itself is nonempty: an image element comes from some element of `A`, and any
element of `A` gives an image element `f x`. -/
theorem dup_bn_image_nonempty {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β) :
    (A.image f).Nonempty ↔ A.Nonempty := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hy
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨f x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩

/-- The infimum of `g'` over `B` is `s` times the infimum of `g` over `A`,
when `B` is the image of `A` under `f`, both finsets are nonempty, `s > 0`,
and `g' (f x) = s * g x` for every `x ∈ A`. Scaling the values by the
positive factor `s` scales the infimum by the same factor. -/
theorem dup_bn_inf_image {α β : Type*} [DecidableEq β] {A : Finset α} {B : Finset β}
    {f : α → β} (hAB : B = A.image f) (hA : A.Nonempty) (hB : B.Nonempty)
    (g : α → ℝ) (g' : β → ℝ) (s : ℝ) (hs : 0 < s)
    (hg : ∀ x ∈ A, g' (f x) = s * g x) :
    B.inf' hB g' = s * A.inf' hA g := by
  subst B
  apply le_antisymm
  · have hb : (A.image f).inf' hB g' / s ≤ A.inf' hA g := by
      apply Finset.le_inf'
      intro x hx
      apply (div_le_iff₀ hs).mpr
      have him : f x ∈ A.image f := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      have hm : (A.image f).inf' hB g' ≤ g' (f x) := Finset.inf'_le g' him
      rw [hg x hx] at hm
      simpa only [mul_comm (g x) s] using hm
    simpa only [mul_comm (A.inf' hA g) s] using (div_le_iff₀ hs).mp hb
  · apply Finset.le_inf'
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [hg x hx]
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le g hx) hs.le

/-- The supremum of `g'` over `B` is `s` times the supremum of `g` over `A`,
plus `t`, when `B` is the image of `A` under `f`, both finsets are nonempty,
`s > 0`, and `g' (f x) = s * g x + t` for every `x ∈ A`. An affine rescaling
of the values by `s` (with shift `t`) rescales the supremum the same way. -/
theorem dup_bn_sup_image {α β : Type*} [DecidableEq β] {A : Finset α} {B : Finset β}
    {f : α → β} (hAB : B = A.image f) (hA : A.Nonempty) (hB : B.Nonempty)
    (g : α → ℝ) (g' : β → ℝ) (s t : ℝ) (hs : 0 < s)
    (hg : ∀ x ∈ A, g' (f x) = s * g x + t) :
    B.sup' hB g' = s * A.sup' hA g + t := by
  subst B
  apply le_antisymm
  · apply Finset.sup'_le
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [hg x hx]
    have hm : s * g x ≤ s * A.sup' hA g :=
      mul_le_mul_of_nonneg_left (Finset.le_sup' g hx) hs.le
    linarith only [hm]
  · have hb : A.sup' hA g ≤ ((A.image f).sup' hB g' - t) / s := by
      apply Finset.sup'_le
      intro x hx
      apply (le_div_iff₀ hs).mpr
      have him : f x ∈ A.image f := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      have hm : g' (f x) ≤ (A.image f).sup' hB g' := Finset.le_sup' g' him
      rw [hg x hx] at hm
      nlinarith only [hm]
    nlinarith only [(le_div_iff₀ hs).mp hb]

/-- For `s > 0`, `s * a < 0` holds exactly when `a < 0`. -/
theorem dup_bn_mul_lt_zero {s a : ℝ} (hs : 0 < s) :
    s * a < 0 ↔ a < 0 := by
  constructor
  · intro h
    exact lt_of_not_ge (fun ha => (not_lt_of_ge (mul_nonneg hs.le ha)) h)
  · intro h
    exact mul_neg_of_pos_of_neg hs h

/-- The `dite` selecting `Nat.find` for a decidable predicate is unchanged
when the predicate is replaced by an equivalent one (the decidability data
are irrelevant, being subsingletons). -/
theorem dup_bn_find_eq (A B : ℕ → Prop) (dA : DecidablePred A) (dB : DecidablePred B)
    (eA : Decidable (∃ k, A k)) (eB : Decidable (∃ k, B k))
    (h : ∀ k, A k ↔ B k) :
    @dite ℕ (∃ k, A k) eA (fun hex => @Nat.find A dA hex) (fun _ => 0) =
      @dite ℕ (∃ k, B k) eB (fun hex => @Nat.find B dB hex) (fun _ => 0) := by
  have hAB : A = B := funext fun k => propext (h k)
  subst B
  have hd : dA = dB := funext fun _ => Subsingleton.elim _ _
  have he : eA = eB := Subsingleton.elim _ _
  cases hd
  cases he
  rfl

end MobilityMatters.Survey.MutualVisibility.Shared
