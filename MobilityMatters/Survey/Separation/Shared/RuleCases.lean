module

public import MobilityMatters.Survey.Separation.Async.FrameTwo

@[expose] public section

/-!
# Shared proof of `rule_cases` for the third, fourth and fifth revisions

Hub task 7050.  `Async/ThreeEarly.lean`, `Async/FourStart.lean`, `Async/FiveStart.lean`
and `Async/FiveKeep.lean` proved the same lemma `rule_cases`: with distinct abscissae,
two colours and at least five robots, one of three rules applies.  The statements agree
word for word, but the three revisions do not share the proof directly: each redefines
`Step`, `OnFrame` and `InFrame` (with the same text, but different constants).  This file
therefore proves the lemma once, for abstract predicates `S` (the step), `F` (the move
in a frame) and `IFr` (a frame whose break is not complete), from one hypothesis `hS`:
the unfolding of `S` as the `Sel` tree of the program, with `F` in place of `OnFrame`
and `IFr` in place of `InFrame`.  `Line`, `Rise`, `Spread`, `Four`, `AllRow`, `AllCol`,
`Shared`, `Sel`, `pal`, `pos`, `Equi` and `Two` are the same declarations in all four
files, so they are used directly.

| source | Lean name | status |
|---|---|---|
| p. 187, the rules that apply (ours) | `rule_cases_of` | PROVED, from `hS`; `5 ≤ n`, two colours, distinct abscissae |
-/

namespace MobilityMatters.Survey.Separation.Shared

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel
open MobilityMatters.Survey.Separation.Async

noncomputable section

open scoped Classical

/-- **The case analysis of a step of the program.**  With distinct abscissae, two colours
and at least five robots, one of three rules applies: rule C (`Line`), the grid rules
(`F` in a frame `IFr`), or rule B (`Rise`) when there is no frame.  The hypothesis `hS`
is the unfolding of the revision's `Step`, with its `OnFrame` and `InFrame`. -/
theorem rule_cases_of {m : ℕ} {S F : ℝ → P → Seen m → P → Prop}
    {IFr : ℕ → ℝ → ℝ → Finset P → Prop}
    {n : ℕ} (hn : 5 ≤ n) {p : Fin n → P} {col : Fin n → Fin m} {i : Fin n} {O : Seen m}
    (hv : MobilityMatters.Survey.Separation.Async.Revised.Two.ViewOf p col i O) (h2 : ∃ i j, col i ≠ col j)
    (hx : Function.Injective fun i => p i 0) {σ : ℝ} {D : P} (h : S σ (p i) O D)
    (hS : ∀ {σ : ℝ} {own : P} {O : Seen m} {t : P}, S σ own O t ↔
      Sel ((pal O).card ≤ 1 ∧ (AllRow own O ∨ AllCol own O)) (t = own)
        (Sel (Shared own O) (Spread σ own O t)
          (Sel ((pal O).card ≤ 1) (Rise own O t)
            (Sel (O.card = 3) (Four own O t)
              (Sel (AllRow own O ∧ ¬ ∃ α c, Equi (O.card + 1) α c (pos own O)) (MobilityMatters.Survey.Separation.Async.Line own O t)
                (Sel (∃ α c, IFr (O.card + 1) α c (pos own O)) (F σ own O t)
                  (Rise own O t))))))) :
    (MobilityMatters.Survey.Separation.Async.Revised.Two.Uneven n p ∧ MobilityMatters.Survey.Separation.Async.Line (p i) O D) ∨ (¬ MobilityMatters.Survey.Separation.Async.Revised.Two.Uneven n p ∧
      ((∃ α c, IFr n α c (Finset.univ.image p)) ∧ F σ (p i) O D ∨
        (¬ ∃ α c, IFr n α c (Finset.univ.image p)) ∧ Rise (p i) O D)) := by
  have hK : ¬ (pal O).card ≤ 1 := by
    rw [hv.pal_iff]; obtain ⟨a, b, hab⟩ := h2; exact fun h => hab (h a b)
  have hs : ¬ Shared (p i) O := by
    rw [hv.shared]; rintro ⟨a, b, hab, e⟩; exact hab (hx e)
  have h3 : ¬ O.card = 3 := by have := hv.card; omega
  have hu : (AllRow (p i) O ∧ ¬ ∃ α c, Equi (O.card + 1) α c (pos (p i) O)) ↔ MobilityMatters.Survey.Separation.Async.Revised.Two.Uneven n p := by
    rw [hv.row, hv.card, hv.pos_eq]; rfl
  rw [hS] at h
  rw [hu, hv.card, hv.pos_eq] at h
  simpa only [Sel, hK, hs, h3, false_and, not_false_eq_true, true_and, false_or] using h

end

end MobilityMatters.Survey.Separation.Shared
