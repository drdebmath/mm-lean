module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image

@[expose] public section

/-!
# Shared `lac_half_card` for the Uniform Circle Formation `lac*` development

| Source | Lean name | Status |
| --- | --- | --- |
| [Flocchini2017Uniform] §4.1 (target map on the half-step grid), helper | `ucf_lac_half_card` | PROVED |

The proof of `lac_half_card` was copied in eight files, each over its own private structure
`LacAngles`. Here it is proved once, with the three fields of `LacAngles` (injectivity of the angle
`q`, bounds `0 < q < 2π` with `q ≠ π`, and the mirror `f` sending `q` to `2π - q`) as separate
hypotheses. Each file keeps `lac_half_card` as a one-line specialization
`ucf_lac_half_card h.inj h.bounds h.mirror`.

Statement: exactly half of the points have angle below `π`, and the cardinality is even.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
open Classical

/-- Mirror-symmetric angles split a set into two halves: the points with angle below `π`
number `|A| / 2`, and `|A|` is even. -/
theorem ucf_lac_half_card {α : Type*} {A : Finset α} {q : α → ℝ} {f : α → α}
    (hinj : Set.InjOn q (A : Set α))
    (hb : ∀ x ∈ A, 0 < q x ∧ q x < 2 * Real.pi ∧ q x ≠ Real.pi)
    (hmir : ∀ x ∈ A, f x ∈ A ∧ q (f x) = 2 * Real.pi - q x) :
    (A.filter fun x => q x < Real.pi).card = A.card / 2 ∧
      A.card = 2 * (A.card / 2) := by
  let L := A.filter fun x => q x < Real.pi
  let R := A.filter fun x => Real.pi < q x
  have himg : L.image f = R := by
    ext x
    simp only [L, R, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨y, ⟨hy, hqy⟩, rfl⟩
      obtain ⟨hfy, he⟩ := hmir y hy
      exact ⟨hfy, by linarith⟩
    · rintro ⟨hx, hqx⟩
      obtain ⟨hfx, he⟩ := hmir x hx
      obtain ⟨hffx, he'⟩ := hmir (f x) hfx
      exact ⟨f x, ⟨hfx, by linarith⟩, hinj hffx hx (by linarith)⟩
  have hinjf : Set.InjOn f (L : Set α) := by
    intro x hx y hy he
    have hxA := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1
    have hyA := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).1
    have ex := (hmir x hxA).2
    have ey := (hmir y hyA).2
    apply hinj hxA hyA
    rw [he] at ex
    linarith
  have hcard : R.card = L.card := by
    rw [← himg, Finset.card_image_of_injOn hinjf]
  have hu : L ∪ R = A := by
    ext x
    simp only [L, R, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
    · intro hx
      rcases lt_or_gt_of_ne (hb x hx).2.2 with he | he
      · exact Or.inl ⟨hx, he⟩
      · exact Or.inr ⟨hx, he⟩
  have hd : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have h1 := (Finset.mem_filter.1 hx).2
    have h2 := (Finset.mem_filter.1 hy).2
    exact (not_lt_of_ge h1.le) h2
  have he := Finset.card_union_of_disjoint hd
  rw [hu, hcard] at he
  change L.card = A.card / 2 ∧ A.card = 2 * (A.card / 2)
  omega

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
