module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixRule
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixFamilyHex

@[expose] public section

/-!
# n = 6 companion continuum: a hexagon with the right edge incidences gives a companion completion
(#1204 piece B)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.30 pp. 53-54, Lemma 5.2.31. Subtask of
#1204 (#1185 G2): the converse construction of Lemma 5.2.30 (handoff of #1185, outline (iii)).

| Source | Lean name | Status |
| --- | --- | --- |
| a marked hexagon carrying the still pairs on edges 0, 2 and two radial movers on edge 4 gives a companion completion | `sixFamily_build` | PROVED |
| marked-edge index and edge filter helpers | `bld_idx`, `bld_filter` | PROVED |

Proof: `A1`, `A2`, `{qa, qb}` lie on the marked edges 0, 2, 4, pairwise disjoint (`supUnique_idx`), so
`|S \ M| = 4`, `qa, qb ∉ S \ M`, `|T| = 6`, and counting gives `M ⊆ S`; every even edge's filter is
the pair on it (`bld_filter`), odd open edges are empty (`hex_edge_not_open`); `g` is injective on
`S` because `|S.image g| = |T| = 6`. The hypotheses `hC`, `h4`, `hjob`, `hinf` are not needed.
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Marked edges of a hexagon (even indices) sharing a point have the same index mod 6. -/
theorem bld_idx (o : P) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) {k l : ℕ} (hk2 : k % 2 = 0) (hl2 : l % 2 = 0)
    {x : P} (hk : x ∈ supEdge o ρ φ 6 k) (hl : x ∈ supEdge o ρ φ 6 l) : l % 6 = k % 6 :=
  supUnique_idx o φ (by norm_num) (by norm_num) hρ (by omega) hk hl

/-- The points of `T` on a marked edge `k` are exactly `X` when every other point of `T` lies on
another marked edge. -/
theorem bld_filter {T X : Finset P} {o : P} {ρ φ : ℝ} (hρ : 0 < ρ) {k : ℕ} (hk : k % 2 = 0)
    (hX : ∀ x ∈ X, x ∈ supEdge o ρ φ 6 k) (hXT : X ⊆ T)
    (hother : ∀ x ∈ T, x ∉ X → ∃ l, l % 2 = 0 ∧ l % 6 ≠ k % 6 ∧ x ∈ supEdge o ρ φ 6 l) :
    (T.filter fun x => x ∈ supEdge o ρ φ 6 k).card = X.card := by
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hxT, hxe⟩
    by_contra hxX
    obtain ⟨l, hl2, hlk, hxl⟩ := hother x hxT hxX
    exact hlk (bld_idx o hρ φ hk hl2 hxe hxl)
  · intro hx
    exact ⟨hXT hx, hX x hx⟩

/-- n = 6, class 4, moving class `{a, b}`, the four still points split as `A1 ∪ A2` (two on each
marked edge): if a hexagon `(o, ρ, φ0)` carries `A1` on edge 0, `A2` on edge 2 and two distinct
points `qa`, `qb` of the rays of `a`, `b` (levels in the window `[radius S / 3, radius S]`) on
edge 4, then `(S \ M) ∪ {qa, qb}` is a companion completion with moved points `qa`, `qb`.
Proof route: `T` has six points (marked edges of one parity are disjoint, `supUnique_idx`), the
map `g` fixing `S \ M` and sending `a ↦ qa`, `b ↦ qb` is injective; `IsMarkedSupporting T o ρ φ0 0`:
every even edge holds exactly its two points (`supUnique_idx` excludes the others), every odd open
edge is empty (`hex_edge_not_open`); the moved points are on edge `2 * 2 + 0`. -/
theorem sixFamily_build {S M : Finset P} {dir : Bool} (h6 : S.card = 6) (hC : ¬ IsCoRadial S)
    (h4 : ucfClass S = 4) (hjob : cautiousJob stdWalker stdFinish S = some (dir, M))
    (hinf : ¬ (radialCompletions S M).Finite)
    {a b : P} (hab : a ≠ b) (hM : M = {a, b})
    {φ0 : ℝ} {A1 A2 : Finset P} (hA1 : A1.card = 2) (hA2 : A2.card = 2)
    (hA : A1 ∪ A2 = S \ M)
    {o : P} {ρ : ℝ} (hρ : 0 < ρ) {qa qb : P} (hqab : qa ≠ qb)
    (hA1e : ∀ x ∈ A1, x ∈ supEdge o ρ φ0 6 0) (hA2e : ∀ x ∈ A2, x ∈ supEdge o ρ φ0 6 2)
    (hqae : qa ∈ supEdge o ρ φ0 6 4) (hqbe : qb ∈ supEdge o ρ φ0 6 4)
    (hqa : (∃ k : ℝ, 0 < k ∧ qa - center S = k • (a - center S) ∧
      radius S / 3 ≤ dist qa (center S) ∧ dist qa (center S) ≤ radius S))
    (hqb : (∃ k : ℝ, 0 < k ∧ qb - center S = k • (b - center S) ∧
      radius S / 3 ≤ dist qb (center S) ∧ dist qb (center S) ≤ radius S)) :
    insert qa (insert qb (S \ M)) ∈ sixCompanion S M ∧
      insert qa (insert qb (S \ M)) \ (S \ M) = {qa, qb} := by
  subst hM
  have hidx := fun {k l : ℕ} {x : P} (hk2 : k % 2 = 0) (hl2 : l % 2 = 0)
    (hk : x ∈ supEdge o ρ φ0 6 k) (hl : x ∈ supEdge o ρ φ0 6 l) => bld_idx o hρ φ0 hk2 hl2 hk hl
  have hdisj : Disjoint A1 A2 := Finset.disjoint_left.2 fun x h1 h2 =>
    absurd (hidx (by norm_num) (by norm_num) (hA1e x h1) (hA2e x h2)) (by norm_num)
  have hcard4 : (S \ {a, b}).card = 4 := by
    rw [← hA, Finset.card_union_of_disjoint hdisj, hA1, hA2]
  have hqaS : qa ∉ S \ {a, b} := by
    rw [← hA]
    intro h
    rcases Finset.mem_union.1 h with h | h
    · exact absurd (hidx (by norm_num) (by norm_num) (hA1e _ h) hqae) (by norm_num)
    · exact absurd (hidx (by norm_num) (by norm_num) (hA2e _ h) hqae) (by norm_num)
  have hqbS : qb ∉ S \ {a, b} := by
    rw [← hA]
    intro h
    rcases Finset.mem_union.1 h with h | h
    · exact absurd (hidx (by norm_num) (by norm_num) (hA1e _ h) hqbe) (by norm_num)
    · exact absurd (hidx (by norm_num) (by norm_num) (hA2e _ h) hqbe) (by norm_num)
  -- `M ⊆ S` by counting
  have hMS : ({a, b} : Finset P) ⊆ S := by
    have h1 := Finset.card_sdiff_add_card S {a, b}
    rw [hcard4, Finset.card_pair hab] at h1
    have h2 : S = S ∪ {a, b} :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
    exact Finset.union_eq_left.1 h2.symm
  have haS : a ∈ S := hMS (by simp)
  have hbS : b ∈ S := hMS (by simp)
  have hdiff : insert qa (insert qb (S \ {a, b})) \ (S \ {a, b}) = {qa, qb} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h | h, hn⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hn
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by simpa using hqaS⟩
      · exact ⟨Or.inr (Or.inl rfl), by simpa using hqbS⟩
  refine ⟨?_, hdiff⟩
  set T := insert qa (insert qb (S \ {a, b})) with hT
  have hqa_nin : qa ∉ insert qb (S \ {a, b}) := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hqab, hqaS⟩
  have hT6 : T.card = 6 := by
    rw [hT, Finset.card_insert_of_notMem hqa_nin, Finset.card_insert_of_notMem hqbS, hcard4]
  have hSM_T : S \ {a, b} ⊆ T := fun x hx => by
    rw [hT]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  have hA1T : A1 ⊆ T := fun x hx => hSM_T (hA ▸ Finset.mem_union_left _ hx)
  have hA2T : A2 ⊆ T := fun x hx => hSM_T (hA ▸ Finset.mem_union_right _ hx)
  have hqaT : qa ∈ T := by rw [hT]; exact Finset.mem_insert_self _ _
  have hqbT : qb ∈ T := by
    rw [hT]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hloc : ∀ x ∈ T, x = qa ∨ x = qb ∨ x ∈ A1 ∨ x ∈ A2 := by
    intro x hx
    rw [hT, Finset.mem_insert, Finset.mem_insert] at hx
    rcases hx with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rw [← hA, Finset.mem_union] at h
      exact Or.inr (Or.inr h)
  have hedge : ∀ x ∈ T, ∃ k, k % 2 = 0 ∧ x ∈ supEdge o ρ φ0 6 k := by
    intro x hx
    rcases hloc x hx with rfl | rfl | h | h
    · exact ⟨4, by norm_num, hqae⟩
    · exact ⟨4, by norm_num, hqbe⟩
    · exact ⟨0, by norm_num, hA1e x h⟩
    · exact ⟨2, by norm_num, hA2e x h⟩
  have hMk : IsMarkedSupporting T o ρ φ0 0 := by
    refine ⟨hρ, by rw [hT6]; exact ⟨3, rfl⟩, fun j => ⟨?_, ?_⟩⟩
    · unfold EdgePair
      rw [hT6]
      show (T.filter fun x => x ∈ supEdge o ρ φ0 6 (2 * j + 0)).card = 2
      have hE : supEdge o ρ φ0 6 (2 * j + 0) = supEdge o ρ φ0 6 ((2 * j + 0) % 6) :=
        supUnique_edge_mod o ρ φ0 (by norm_num) (by omega)
      rw [hE]
      have hr : (2 * j + 0) % 6 = 0 ∨ (2 * j + 0) % 6 = 2 ∨ (2 * j + 0) % 6 = 4 := by omega
      rcases hr with h | h | h <;> rw [h]
      · rw [bld_filter hρ (by norm_num) hA1e hA1T ?_, hA1]
        intro x hx hxX
        rcases hloc x hx with rfl | rfl | h | h
        · exact ⟨4, by norm_num, by norm_num, hqae⟩
        · exact ⟨4, by norm_num, by norm_num, hqbe⟩
        · exact absurd h hxX
        · exact ⟨2, by norm_num, by norm_num, hA2e x h⟩
      · rw [bld_filter hρ (by norm_num) hA2e hA2T ?_, hA2]
        intro x hx hxX
        rcases hloc x hx with rfl | rfl | h | h
        · exact ⟨4, by norm_num, by norm_num, hqae⟩
        · exact ⟨4, by norm_num, by norm_num, hqbe⟩
        · exact ⟨0, by norm_num, by norm_num, hA1e x h⟩
        · exact absurd h hxX
      · have hX : ∀ x ∈ ({qa, qb} : Finset P), x ∈ supEdge o ρ φ0 6 4 := by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hqae
          · rw [Finset.mem_singleton.1 hx]; exact hqbe
        have hXT : ({qa, qb} : Finset P) ⊆ T := by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hqaT
          · rw [Finset.mem_singleton.1 hx]; exact hqbT
        rw [bld_filter hρ (by norm_num) hX hXT ?_, Finset.card_pair hqab]
        intro x hx hxX
        rcases hloc x hx with rfl | rfl | h | h
        · exact absurd (Finset.mem_insert_self _ _) hxX
        · exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hxX
        · exact ⟨0, by norm_num, by norm_num, hA1e x h⟩
        · exact ⟨2, by norm_num, by norm_num, hA2e x h⟩
    · unfold EdgeEmpty
      rw [hT6]
      intro x hx
      obtain ⟨k, hk2, hxk⟩ := hedge x hx
      exact hex_edge_not_open o hρ φ0 (by omega) hxk
  obtain ⟨g, hga, hgb, hgx⟩ : ∃ g : P → P, g a = qa ∧ g b = qb ∧
      ∀ x, x ≠ a → x ≠ b → g x = x :=
    ⟨fun x => if x = a then qa else if x = b then qb else x, by simp, by simp [hab.symm],
      fun x h1 h2 => by simp [h1, h2]⟩
  have hgSM : (S \ {a, b}).image g = S \ {a, b} := by
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' := hx
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx'
      rw [hgx x hx'.2.1 hx'.2.2]
      exact hx
    · intro hy
      have hy' := hy
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hy'
      exact ⟨y, hy, hgx y hy'.2.1 hy'.2.2⟩
  have hSdec : insert a (insert b (S \ {a, b})) = S := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | ⟨h, _⟩)
      · exact haS
      · exact hbS
      · exact h
    · intro hx
      tauto
  have hTimg : T = S.image g := by
    rw [← hSdec, Finset.image_insert, Finset.image_insert, hgSM, hga, hgb]
  have hinj : Set.InjOn g S := by
    rw [← Finset.card_image_iff, ← hTimg, hT6, h6]
  refine ⟨⟨⟨by rw [hT6]; norm_num, o, ρ, φ0, 0, hMk⟩, g, hinj, hTimg, ?_, ?_⟩, ?_⟩
  · intro x _ hxM
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxM
    exact hgx x hxM.1 hxM.2
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [hga]; exact hqa
    · rw [Finset.mem_singleton.1 hx, hgb]; exact hqb
  · refine ⟨o, ρ, φ0, 0, 2, hMk, ?_⟩
    rw [hdiff, hT6]
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hqae
    · rw [Finset.mem_singleton.1 hz]; exact hqbe

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
