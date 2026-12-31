module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixRule

@[expose] public section

/-!
# Uniform circle formation in ASYNC: finitely many n = 6 companion completions through a fixed moved point

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.31 pp. 54-56, Lemma 5.2.30 pp. 53-54,
§4.2.1 pp. 33-34. Subtask of #1137 (sixLaggard_envelope, #1134).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.30 / 5.2.31 (`|A| = 1` case after fixing one mover) | `sixCompanion_anchor_finite` | PROVED |
| Obs. 5.2.13 / Lemma 5.2.14 data: two fixed points on one marked edge, one on another, the fixed moved point on the companions' edge | `six_anchor_good` | PROVED |

Proof. Let `T` be a companion completion (`T ∈ sixCompanion S M`) with the moved point
`p ∈ T \ (S \ M)`. `T` has six points and its marked supporting polygon `(o, ρ, φ, pm)` (the one
witnessing `OnMarkedEdge`) has three marked edges, each holding exactly two points of `T`
(`EdgePair`). All moved points of `T` lie on the companions' marked edge `2j + pm`. A point on
another marked edge `2a + pm` (`a ≢ j mod 3`) is therefore not moved (two marked edges sharing a
point coincide, `supUnique_idx`), so it is a non-mover of `S`. Taking the two points `p₁ ≠ p₂` of
edge `2((j+1) mod 3) + pm`, a point `p₃` of edge `2((j+2) mod 3) + pm` and `p` itself on edge
`2j + pm` gives the data of `pfsGood` (`six_anchor_good`); by `pfs_unique` (Obs. 5.2.13,
Lemma 5.2.14: a full edge and three edge lines fix the polygon, each mover is the unique point of
its ray on it) the data determine `T`. The data range over the finite set
`S³ × {p} × range 6 × range 6`. This is the paper's argument with the second mover free on its
ray (`|A| = 1`); the case "radial completions finite" needs no separate treatment. The hypotheses
`hC`, `h4` and the selected direction are not used; `hjob` is used only to exclude Half-disk sets
(`ucf_not_halfDisk_of_cautiousJob`), as `pfs_unique` requires.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A companion completion of a six-point set through the moved point `p` carries the polygon
data of `pfsGood` with `p` on the companions' marked edge and the other three points fixed. -/
theorem six_anchor_good {S M T : Finset P} (h6 : S.card = 6) (hT : T ∈ sixCompanion S M)
    {p : P} (hp : p ∈ T \ (S \ M)) :
    ∃ p1 ∈ S, ∃ p2 ∈ S, ∃ p3 ∈ S, ∃ dj < S.card, ∃ dk < S.card,
      pfsGood T p1 p2 p3 p dj dk := by
  obtain ⟨hrc, o, ρ, φ, pm, j, hms, hA⟩ := hT
  have hP : T ∈ pfsComp S M := hrc
  have hc : T.card = 6 := (pfs_card hP).trans h6
  have hρ : 0 < ρ := hms.1
  have he2 : 2 ∣ T.card := ⟨3, by omega⟩
  have hpE : p ∈ supEdge o ρ φ T.card (2 * j + pm) := hA p hp
  set E : ℕ → Finset P := fun a => T.filter fun x => x ∈ supEdge o ρ φ T.card (2 * a + pm)
  have hE2 : ∀ a, (E a).card = 2 := fun a => (hms.2.2 a).1
  have hfixed : ∀ a, a % 3 ≠ j % 3 → ∀ x ∈ E a, x ∈ S := by
    intro a ha x hx
    simp only [E, Finset.mem_filter] at hx
    by_contra hxS
    have hxm : x ∈ T \ (S \ M) :=
      Finset.mem_sdiff.2 ⟨hx.1, fun h => hxS (Finset.mem_sdiff.1 h).1⟩
    have e := supUnique_idx o φ (by omega) he2 hρ (k := 2 * a + pm) (l := 2 * j + pm)
      (by omega) hx.2 (hA x hxm)
    rw [hc] at e
    omega
  have ha : ((j + 1) % 3) % 3 ≠ j % 3 := by omega
  have hb : ((j + 2) % 3) % 3 ≠ j % 3 := by omega
  obtain ⟨p1, p2, h12, hpair⟩ := Finset.card_eq_two.1 (hE2 ((j + 1) % 3))
  have hp1 : p1 ∈ E ((j + 1) % 3) := by rw [hpair]; simp
  have hp2 : p2 ∈ E ((j + 1) % 3) := by rw [hpair]; simp
  obtain ⟨p3, hp3⟩ : (E ((j + 2) % 3)).Nonempty :=
    Finset.card_pos.1 (by rw [hE2]; norm_num)
  have hTpos : 0 < T.card := by omega
  refine ⟨p1, hfixed _ ha p1 hp1, p2, hfixed _ ha p2 hp2, p3, hfixed _ hb p3 hp3,
    (2 * ((j + 2) % 3) + pm + T.card * (2 * ((j + 1) % 3) + pm) - (2 * ((j + 1) % 3) + pm))
      % T.card, by rw [h6, ← hc]; exact Nat.mod_lt _ hTpos,
    (2 * j + pm + T.card * (2 * ((j + 1) % 3) + pm) - (2 * ((j + 1) % 3) + pm)) % T.card,
      by rw [h6, ← hc]; exact Nat.mod_lt _ hTpos,
    o, ρ, φ, pm, 2 * ((j + 1) % 3) + pm, 2 * ((j + 2) % 3) + pm, 2 * j + pm, hms,
    by omega, by omega, ?_, ?_, ?_, h12, (Finset.mem_filter.1 hp1).2,
    (Finset.mem_filter.1 hp2).2, (Finset.mem_filter.1 hp3).2, hpE, rfl, rfl⟩
  · rw [hc]; omega
  · rw [hc]; omega
  · rw [hc]; omega

/-- Lemma 5.2.30 / 5.2.31 (n = 6): fixing one moved point leaves finitely many companion
completions (the other mover is then alone, the `|A| = 1` case). -/
theorem sixCompanion_anchor_finite {S M : Finset P} {dir : Bool} (h6 : S.card = 6)
    (hC : ¬ IsCoRadial S) (h4 : ucfClass S = 4)
    (hjob : cautiousJob stdWalker stdFinish S = some (dir, M)) (p : P) :
    {T | T ∈ sixCompanion S M ∧ p ∈ T \ (S \ M)}.Finite := by
  clear hC h4
  have hH : ¬ IsHalfDisk S := ucf_not_halfDisk_of_cautiousJob hjob
  set D : Finset (P × P × P × P × ℕ × ℕ) :=
    S ×ˢ S ×ˢ S ×ˢ ({p} : Finset P) ×ˢ Finset.range S.card ×ˢ Finset.range S.card
  refine Set.Finite.subset (D.finite_toSet.biUnion (t := fun d =>
      {T | T ∈ pfsComp S M ∧
        pfsGood T d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2}) fun d _ => ?_) ?_
  · apply Set.Subsingleton.finite
    intro T1 h1 T2 h2
    exact pfs_unique (by omega) hH h1.1 h2.1 h1.2 h2.2
  · intro T hT
    obtain ⟨p1, hp1, p2, hp2, p3, hp3, dj, hdj, dk, hdk, hg⟩ := six_anchor_good h6 hT.1 hT.2
    have hP : T ∈ pfsComp S M := hT.1.1
    simp only [Set.mem_iUnion]
    refine ⟨(p1, p2, p3, p, dj, dk), ?_, hP, hg⟩
    simp [D, hp1, hp2, hp3, hdj, hdk]

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
