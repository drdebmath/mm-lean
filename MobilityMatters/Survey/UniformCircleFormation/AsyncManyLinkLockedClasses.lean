module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedGap
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedOrbit
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedTarget

@[expose] public section

/-!
# Locked Valid sets on `SEC`: Proposition 4.1.18 and Observation 4.1.10

Source: [Flocchini2017Uniform] (arXiv version), Observations 4.1.2 and 4.1.10 pp. 22–27 and
Proposition 4.1.18 pp. 27–28, for Valid sets all of whose points lie on `SEC` (such sets are
Waiting). Subtask of #985 (Lemma 5.3.12), shared with its other subtasks.

| Source | Lean name | Status |
| --- | --- | --- |
| Prop. 4.1.18 p. 27 (locked sets are Aperiodic) | `locked_sec_aperiodic` | PROVED |
| Obs. 4.1.2 p. 22 (Uni-aperiodic classes are single points) | `uni_aperiodic_class` | PROVED |
| Obs. 4.1.10 p. 25 (a single point class is non-movable iff its neighbours span more than `π`) | `sec_singleton_nonmovable_iff` | PROVED |
| Prop. 4.1.18 p. 27, Uni-aperiodic case (with Prop. 4.1.17) | `locked_uni_nonmovable` | PROVED |
| Prop. 4.1.18 pp. 27–28, Bi-aperiodic case | `locked_bi_nonmovable` | PROVED |

All five rows are PROVED through subtasks #1030 (`AsyncManyLinkLockedGap`), #1031
(`AsyncManyLinkLockedOrbit`) and #1032 (`AsyncManyLinkLockedTarget`); axioms: propext,
Classical.choice, Quot.sound only.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Proposition 4.1.18, first claim: a locked Valid set on its `SEC` is Aperiodic. -/
theorem locked_sec_aperiodic {S : Finset P} (hS : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    (hl : IsLocked S) : IsAperiodic S := by
  change period S = S.card
  have hle : period S ≤ S.card := Finset.card_image_le
  by_contra hne
  obtain ⟨x, hx, hnm⟩ := lcl_locked_has_nonmovable hS hsec hl
  exact hnm (lcl_periodic_movable hS hsec (lt_of_le_of_ne hle hne) hl.1 hx)

/-- Observation 4.1.2: every analogy class of a Valid Uni-aperiodic set is a single point. -/
theorem uni_aperiodic_class {S : Finset P} (hS : IsValid S) (hU : IsUniAperiodic S) {x : P}
    (hx : x ∈ S) : analogyClass S x = {x} := by
  exact lcl_uni_class hS hU hx

/-- Observation 4.1.10 for a single-point class of a Valid set on its `SEC`: `{c}` is
non-movable iff the clockwise angle from its counterclockwise neighbour `p` to its clockwise
neighbour exceeds `π`. -/
theorem sec_singleton_nonmovable_iff {S : Finset P} (hS : IsValid S)
    (hsec : ∀ x ∈ S, OnSEC S x) {p c : P} (hp : p ∈ S) (hc : c ∈ S) (hpc : cwNext S p = c)
    (hcl : analogyClass S c = {c}) :
    ¬ IsMovable S {c} ↔ Real.pi < cw (center S) p (cwNext S c) := by
  have hproper : ({c} : Finset P) ≠ S := by
    intro heq
    have hcard := hS.1
    rw [← heq, Finset.card_singleton] at hcard
    omega
  have ht : (S.erase c).Nonempty := Finset.card_pos.1 (by
    rw [Finset.card_erase_of_mem hc]
    have := hS.1
    omega)
  have hmove : IsMovable S {c} ↔ IsSED (S.erase c) (center S) (radius S) := by
    have hd : S \ ({c} : Finset P) = S.erase c := by
      ext x
      simp [and_comm]
    constructor
    · rintro ⟨-, -, hcenter, hradius⟩
      rw [hd] at hcenter hradius
      rw [← hcenter, ← hradius]
      exact isSED_center ht
    · intro hsed
      refine ⟨⟨c, hc, hcl.symm⟩, hproper, ?_⟩
      rw [hd]
      exact isSED_unique (isSED_center ht) hsed
  rw [hmove, lcl_erase_sed_iff hS hsec hp hc hpc, not_le]

/-- Proposition 4.1.18, Uni-aperiodic case: some single point is non-movable, and two distinct
non-movable points are consecutive. -/
theorem locked_uni_nonmovable {S : Finset P} (hS : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    (hl : IsLocked S) (hU : alphaMin S ≠ betaMin S) :
    (∃ p ∈ S, ¬ IsMovable S {p}) ∧
      ∀ p ∈ S, ∀ q ∈ S, ¬ IsMovable S {p} → ¬ IsMovable S {q} → p ≠ q → Consecutive S p q := by
  have hUni : IsUniAperiodic S := ⟨locked_sec_aperiodic hS hsec hl, hU⟩
  obtain ⟨p, hp, hpn⟩ := lcl_locked_has_nonmovable hS hsec hl
  refine ⟨⟨p, hp, ?_⟩, ?_⟩
  · simpa only [uni_aperiodic_class hS hUni hp] using hpn
  · intro a ha b hb hna hnb hab
    exact lcl_nonmovable_singletons_consecutive hS hsec ha hb
      (uni_aperiodic_class hS hUni ha) (uni_aperiodic_class hS hUni hb) hna hnb hab

/-- Proposition 4.1.18, Bi-aperiodic case: the unique non-movable analogy class consists of two
consecutive points. -/
theorem locked_bi_nonmovable {S : Finset P} (hS : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    (hl : IsLocked S) (hB : alphaMin S = betaMin S) :
    ∃ p ∈ S, ∃ q ∈ S, Consecutive S p q ∧ analogyClass S p = {p, q} ∧
      ¬ IsMovable S {p, q} ∧
      ∀ x ∈ S, ¬ IsMovable S (analogyClass S x) → analogyClass S x = {p, q} := by
  have hBi : IsBiAperiodic S := ⟨locked_sec_aperiodic hS hsec hl, hB⟩
  obtain ⟨p, hp, hpn⟩ := lcl_locked_has_nonmovable hS hsec hl
  obtain ⟨hshape, huniq⟩ := lcl_bi_nonmovable_shape hS hsec hBi hp hpn
  rcases hshape with hcl | ⟨q, hq, hcon, hcl⟩
  · exfalso
    apply hl.2
    have hn : ¬ IsMovable S {p} := by simpa only [hcl] using hpn
    refine lcl_bi_singleton_improves hS hsec hBi hp hcl hn ?_
    intro x hx hxp
    by_contra hxm
    have heq := (huniq x hx hxm).trans hcl
    have hmem : x ∈ analogyClass S x := Finset.mem_filter.2 ⟨hx, rfl⟩
    rw [heq, Finset.mem_singleton] at hmem
    exact hxp hmem
  · refine ⟨p, hp, q, hq, hcon, hcl, ?_, ?_⟩
    · simpa only [hcl] using hpn
    · intro x hx hnm
      exact (huniq x hx hnm).trans hcl

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
