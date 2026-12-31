module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverRadialSmall

@[expose] public section

/-!
# Uniform circle formation in ASYNC: n = 8 companion completions with a given lead (Lemma 5.2.21)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.21 pp. 48-49, Obs. 5.2.13 and
Lemma 5.2.14 p. 44. Subtask of #1345 (#1282).

The set is the lead half of `d8_comp_finite` with `d8_nc` and `d8_lead` unfolded (that file
imports this one) and the lead value generalised to any `L`.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.21 (fixing the lead leaves finitely many companion completions) | `d8_lead_fin` | PROVED |
| candidate positions of the lead mover (`R ∓ l`, `R/3 ∓ l` on a mover's ray) | `d8LeadPts`, `d8l_mem` | DEFINITION / PROVED |
| a marked edge with two points of `T` holds no third one | `d8l_full` | PROVED |
| polygon data of `pfsGood` from three distinct marked edges | `d8l_good` | PROVED |

Proof. Let `K = S \ M` (four still points) and `T` a completion. Not-nc gives, on a marked
supporting polygon of `T`, a marked edge `E` with two distinct still points `p, q`. Every point of
`T` lies on a marked edge holding exactly two points (`supUnique_cover`, `EdgePair`). If the other
still points `r₁, r₂` lie on distinct marked edges, `(p, q, r₁, r₂)` is polygon data in `S⁴`.
Otherwise `r₁, r₂` fill one marked edge `E₂`; `T \ K` is nonempty and the lead `L = l` is attained
by a mover image `y = g m`, at distance `|ρ - R| = l` (`dir = true`) or `|ρ - R/3| = l` from the
centre, `ρ = dist y c ≥ R/3 > 0`, so `y ∈ d8LeadPts S M l`; `y` lies on a third marked edge
(`E`, `E₂` are full), so `(p, q, r₁, y)` is polygon data. `pfs_unique` gives at most one completion
per datum in the finite set `S³ × (S ∪ d8LeadPts) × range 8 × range 8`.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The candidate positions of the mover attaining the lead `l`: on the ray of a mover, at
distance `R ∓ l` or `R/3 ∓ l` from the centre. -/
def d8LeadPts (S M : Finset P) (l : ℝ) : Finset P :=
  M.biUnion fun m =>
    ({radius S - l, radius S + l, radius S / 3 - l, radius S / 3 + l} : Finset ℝ).image
      fun d => center S + (d / dist m (center S)) • (m - center S)

/-- A point on the ray of a mover `m ∈ M` from the centre, at distance `d` from the centre, belongs to `d8LeadPts S M l` whenever `d` is one of `R - l`, `R + l`, `R/3 - l`, `R/3 + l` (`R = radius S`). -/
theorem d8l_mem {S M : Finset P} {l : ℝ} {m : P} (hm : m ∈ M) {d : ℝ}
    (hd : d = radius S - l ∨ d = radius S + l ∨ d = radius S / 3 - l ∨ d = radius S / 3 + l) :
    center S + (d / dist m (center S)) • (m - center S) ∈ d8LeadPts S M l :=
  Finset.mem_biUnion.2 ⟨m, hm, Finset.mem_image.2 ⟨d, by
    rcases hd with h | h | h | h <;> simp [h], rfl⟩⟩

/-- A marked edge holding two distinct points `u ≠ v` of `T` holds no third point of `T`. -/
theorem d8l_full {T : Finset P} {o : P} {ρ φ : ℝ} {pm : ℕ} (hms : IsMarkedSupporting T o ρ φ pm)
    (hn : 0 < T.card) {a k : ℕ} (hk : k % T.card = (2 * a + pm) % T.card) {u v w : P}
    (hu : u ∈ T) (hv : v ∈ T) (huv : u ≠ v) (hue : u ∈ supEdge o ρ φ T.card (2 * a + pm))
    (hve : v ∈ supEdge o ρ φ T.card (2 * a + pm)) (hw : w ∈ T)
    (hwe : w ∈ supEdge o ρ φ T.card k) : w = u ∨ w = v := by
  rw [supUnique_edge_mod o ρ φ hn hk] at hwe
  have h2 : (T.filter fun x => x ∈ supEdge o ρ φ T.card (2 * a + pm)).card = 2 := (hms.2.2 a).1
  exact supUnique_two h2 (Finset.mem_filter.2 ⟨hu, hue⟩) (Finset.mem_filter.2 ⟨hv, hve⟩) huv
    (Finset.mem_filter.2 ⟨hw, hwe⟩)

/-- Polygon data from three distinct marked edges of a marked supporting polygon of `T`: if `p1 ≠ p2` lie on edge `2a+pm`, `p3` on a different edge `2b+pm` and `p5` on a third edge `2e+pm`, then `pfsGood T p1 p2 p3 p5` holds with the offsets of `b` and `e` relative to `a` (taken mod `T.card`). -/
theorem d8l_good {T : Finset P} {o : P} {ρ φ : ℝ} {pm : ℕ} (hms : IsMarkedSupporting T o ρ φ pm)
    {a b e : ℕ} {p1 p2 p3 p5 : P}
    (hba : (2 * b + pm) % T.card ≠ (2 * a + pm) % T.card)
    (hea : (2 * e + pm) % T.card ≠ (2 * a + pm) % T.card)
    (heb : (2 * e + pm) % T.card ≠ (2 * b + pm) % T.card) (h12 : p1 ≠ p2)
    (hp1 : p1 ∈ supEdge o ρ φ T.card (2 * a + pm)) (hp2 : p2 ∈ supEdge o ρ φ T.card (2 * a + pm))
    (hp3 : p3 ∈ supEdge o ρ φ T.card (2 * b + pm)) (hp5 : p5 ∈ supEdge o ρ φ T.card (2 * e + pm)) :
    pfsGood T p1 p2 p3 p5 ((2 * b + pm + T.card * (2 * a + pm) - (2 * a + pm)) % T.card)
      ((2 * e + pm + T.card * (2 * a + pm) - (2 * a + pm)) % T.card) :=
  ⟨o, ρ, φ, pm, 2 * a + pm, 2 * b + pm, 2 * e + pm, hms, by omega, by omega, hba, hea, heb, h12,
    hp1, hp2, hp3, hp5, rfl, rfl⟩

/-- Lemma 5.2.21: for `|S| = 8`, `S` not a half-disk, `M ⊆ S` with `|S \ M| = 4` and a fixed lead value `L`, the set of completions `T ∈ pfsComp S M` that are not nc (no marked supporting polygon separating the still points) and whose lead (the minimum distance of a mover image to its foot, or anti-foot if `dir` is false) equals `L` is finite. -/
theorem d8_lead_fin {S M : Finset P} (dir : Bool) (h8 : S.card = 8) (hH : ¬ IsHalfDisk S)
    (hMS : M ⊆ S) (hK : (S \ M).card = 4) (L : WithTop ℝ) :
    {T : Finset P | T ∈ pfsComp S M ∧
      ¬ (∃ (o : P) (ρ φ : ℝ) (pm : ℕ), IsMarkedSupporting T o ρ φ pm ∧
        ∀ (i : ℕ) (p q : P), p ∈ S → q ∈ S → p ∉ M → q ∉ M →
          p ∈ supEdge o ρ φ T.card (2 * i + pm) → q ∈ supEdge o ρ φ T.card (2 * i + pm) → p = q) ∧
      ((T \ (S \ M)).image fun y => dist y (if dir then foot S y else antiFoot S y)).min = L}.Finite := by
  set D : Finset (P × P × P × P × ℕ × ℕ) :=
    S ×ˢ S ×ˢ S ×ˢ (S ∪ d8LeadPts S M (WithTop.untopD 0 L)) ×ˢ Finset.range 8 ×ˢ
      Finset.range 8
  refine Set.Finite.subset (D.finite_toSet.biUnion (t := fun d =>
      {T | T ∈ pfsComp S M ∧
        pfsGood T d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2}) fun d _ => ?_) ?_
  · apply Set.Subsingleton.finite
    intro T1 h1 T2 h2
    exact pfs_unique (by omega) hH h1.1 h2.1 h1.2 h2.2
  intro T hT
  obtain ⟨hTc, hnc, hL⟩ := hT
  suffices h : ∃ p1 ∈ S, ∃ p2 ∈ S, ∃ p3 ∈ S, ∃ p5 ∈ S ∪ d8LeadPts S M (WithTop.untopD 0 L),
      ∃ dj < 8, ∃ dk < 8, pfsGood T p1 p2 p3 p5 dj dk by
    obtain ⟨p1, hp1, p2, hp2, p3, hp3, p5, hp5, dj, hdj, dk, hdk, hg⟩ := h
    simp only [Set.mem_iUnion]
    refine ⟨(p1, p2, p3, p5, dj, dk), ?_, hTc, hg⟩
    simp only [D, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
    exact ⟨hp1, hp2, hp3, hp5, hdj, hdk⟩
  have hcard : T.card = 8 := (pfs_card hTc).trans h8
  have h6 : 6 ≤ T.card := by omega
  have hn0 : 0 < T.card := by omega
  have hmod : ∀ z, z % T.card < 8 := fun z => by rw [← hcard]; exact Nat.mod_lt _ hn0
  obtain ⟨-, o, ρ, φ, pm, hms⟩ := hTc.1
  obtain ⟨g, -, hTe, hfix, hray⟩ := hTc.2
  have hKT : ∀ x ∈ S, x ∉ M → x ∈ T := fun x hx hm => by
    rw [hTe]; exact Finset.mem_image.2 ⟨x, hx, hfix x hx hm⟩
  have hnc' : ¬ ∀ (i : ℕ) (p q : P), p ∈ S → q ∈ S → p ∉ M → q ∉ M →
      p ∈ supEdge o ρ φ T.card (2 * i + pm) → q ∈ supEdge o ρ φ T.card (2 * i + pm) → p = q :=
    fun h => hnc ⟨o, ρ, φ, pm, hms, h⟩
  simp only [not_forall] at hnc'
  obtain ⟨a, p, q, hpS, hqS, hpM, hqM, hpe, hqe, hpq⟩ := hnc'
  have hpK : p ∈ S \ M := Finset.mem_sdiff.2 ⟨hpS, hpM⟩
  have hqK : q ∈ S \ M := Finset.mem_sdiff.2 ⟨hqS, hqM⟩
  have hpT := hKT p hpS hpM
  have hqT := hKT q hqS hqM
  have hc2 : (((S \ M).erase p).erase q).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨fun h => hpq h.symm, hqK⟩),
      Finset.card_erase_of_mem hpK, hK]
  obtain ⟨r1, r2, hr12, hreq⟩ := Finset.card_eq_two.1 hc2
  have hr1 : r1 ∈ ((S \ M).erase p).erase q := by rw [hreq]; simp
  have hr2 : r2 ∈ ((S \ M).erase p).erase q := by rw [hreq]; simp
  simp only [Finset.mem_erase, Finset.mem_sdiff] at hr1 hr2
  obtain ⟨hr1q, hr1p, hr1S, hr1M⟩ := hr1
  obtain ⟨hr2q, hr2p, hr2S, hr2M⟩ := hr2
  have hr1T := hKT r1 hr1S hr1M
  have hr2T := hKT r2 hr2S hr2M
  obtain ⟨b, hb⟩ := supUnique_cover h6 hms hr1T
  obtain ⟨e, he⟩ := supUnique_cover h6 hms hr2T
  have hba : (2 * b + pm) % T.card ≠ (2 * a + pm) % T.card := fun h => by
    rcases d8l_full hms hn0 h hpT hqT hpq hpe hqe hr1T hb with h' | h'
    · exact hr1p h'
    · exact hr1q h'
  have hea : (2 * e + pm) % T.card ≠ (2 * a + pm) % T.card := fun h => by
    rcases d8l_full hms hn0 h hpT hqT hpq hpe hqe hr2T he with h' | h'
    · exact hr2p h'
    · exact hr2q h'
  by_cases heb : (2 * e + pm) % T.card = (2 * b + pm) % T.card
  swap
  · exact ⟨p, hpS, q, hqS, r1, hr1S, r2, Finset.mem_union_left _ hr2S, _, hmod _, _, hmod _,
      d8l_good hms hba hea heb hpq hpe hqe hb he⟩
  -- r1, r2 fill one marked edge: the mover attaining the lead lies on a third one
  rw [supUnique_edge_mod o ρ φ hn0 heb] at he
  have hsub : S \ M ⊆ T := fun x hx => hKT x (Finset.mem_sdiff.1 hx).1 (Finset.mem_sdiff.1 hx).2
  have hTK : (T \ (S \ M)).Nonempty := by
    have := Finset.card_sdiff_add_card_eq_card hsub
    exact Finset.card_pos.1 (by omega)
  obtain ⟨l, hl⟩ := Finset.min_of_nonempty
    (s := (T \ (S \ M)).image fun y => dist y (if dir then foot S y else antiFoot S y))
    (hTK.image _)
  have hlm := Finset.mem_of_min hl
  rw [hL] at hl
  have hlu : WithTop.untopD 0 L = l := by rw [hl, WithTop.untopD_coe]
  obtain ⟨y, hyTK, hyl⟩ := Finset.mem_image.1 hlm
  obtain ⟨hyT, hyK⟩ := Finset.mem_sdiff.1 hyTK
  have hyT' := hyT
  rw [hTe] at hyT'
  obtain ⟨m, hmS, rfl⟩ := Finset.mem_image.1 hyT'
  have hmM : m ∈ M := by
    by_contra hm
    exact hyK (by rw [hfix m hmS hm]; exact Finset.mem_sdiff.2 ⟨hmS, hm⟩)
  obtain ⟨k, hk, hkm, hlo, -⟩ := hray m hmM
  have hR : 0 < radius S := radius_pos hpS hqS hpq
  have hρ : 0 < dist (g m) (center S) := by linarith [div_pos hR (by norm_num : (0 : ℝ) < 3)]
  have hmc : m ≠ center S := fun h => by
    have h0 : g m = center S := sub_eq_zero.1 (by rw [hkm, h, sub_self, smul_zero])
    rw [h0, dist_self] at hρ
    exact lt_irrefl _ hρ
  have hdm : dist (g m) (center S) = k * dist m (center S) := by
    rw [dist_eq_norm, hkm, norm_smul, Real.norm_eq_abs, abs_of_pos hk, ← dist_eq_norm]
  have hyeq : center S + (dist (g m) (center S) / dist m (center S)) • (m - center S) = g m := by
    rw [hdm, mul_div_assoc, div_self (dist_ne_zero.2 hmc), mul_one, ← hkm]
    abel
  have key : ∀ A : ℝ, |dist (g m) (center S) - A| = l →
      dist (g m) (center S) = A - l ∨ dist (g m) (center S) = A + l := fun A h => by
    rcases abs_choice (dist (g m) (center S) - A) with h' | h'
    · right; linarith
    · left; linarith
  have hdist : dist (g m) (center S) = radius S - l ∨ dist (g m) (center S) = radius S + l ∨
      dist (g m) (center S) = radius S / 3 - l ∨ dist (g m) (center S) = radius S / 3 + l := by
    cases dir
    · simp only [Bool.false_eq_true, ↓reduceIte, antiFoot] at hyl
      rw [pcd_dist_x, div_mul_cancel₀ _ hρ.ne'] at hyl
      rcases key _ hyl with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · simp only [↓reduceIte, foot] at hyl
      rw [pcd_dist_x, div_mul_cancel₀ _ hρ.ne'] at hyl
      rcases key _ hyl with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hyQ : g m ∈ d8LeadPts S M (WithTop.untopD 0 L) := by
    rw [hlu, ← hyeq]; exact d8l_mem hmM hdist
  obtain ⟨c', hc'⟩ := supUnique_cover h6 hms hyT
  have hca : (2 * c' + pm) % T.card ≠ (2 * a + pm) % T.card := fun h => by
    rcases d8l_full hms hn0 h hpT hqT hpq hpe hqe hyT hc' with h' | h'
    · rw [h'] at hyK; exact hyK hpK
    · rw [h'] at hyK; exact hyK hqK
  have hcb : (2 * c' + pm) % T.card ≠ (2 * b + pm) % T.card := fun h => by
    rcases d8l_full hms hn0 h hr1T hr2T hr12 hb he hyT hc' with h' | h'
    · rw [h'] at hyK; exact hyK (Finset.mem_sdiff.2 ⟨hr1S, hr1M⟩)
    · rw [h'] at hyK; exact hyK (Finset.mem_sdiff.2 ⟨hr2S, hr2M⟩)
  exact ⟨p, hpS, q, hqS, r1, hr1S, g m, Finset.mem_union_right _ hyQ, _, hmod _, _, hmod _,
    d8l_good hms hba hca hcb hpq hpe hqe hb hc'⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
