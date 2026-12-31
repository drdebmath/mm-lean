module

public import MobilityMatters.Survey.PatternSequences.Lights.SymmetricPlan
public import MobilityMatters.Survey.PatternSequences.Das2015.LeaderClass

@[expose] public section

/-!
# `pattern-sequences/lights-async`, step S4: equal rank means equal class

Hub task #6867.  The rule of `SymmetricDesign.lean` gives the colours of the set-up by the `rank` of a
class (`SymmetricPlan.lean`).  This file proves that two robots' points have the same rank iff they
are in one symmetricity class ([Das2020Luminous] p. 90580), and that the ranks are `0, …, α(V) - 1`.
It is a separate file because it imports `Das2015/LeaderClass.lean`.

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| `cls V x = cls V y` iff `x`, `y` are in one class | `cls_eq_iff_mem_orbit` | PROVED |
| the hypothesis `Ranks` of the set-up piece P0, for every `V` with a free centre | `ranks` | PROVED |
-/

namespace MobilityMatters.Survey.PatternSequences.Lights.SymmetricDesign

open MobilityMatters.Plane
open MobilityMatters.Formalization.Symmetricity
open MobilityMatters.Survey.PatternSequences.Das2015 (viewKey viewKey_dirSim
  viewKey_eq_iff_mem_orbit)

noncomputable section

open Classical

theorem viewKey_eq_of_cls_eq {V W : Finset P} (hV : V.Nonempty) {x y : P}
    (h : cls V x = cls W y) : viewKey V x = viewKey W y := by
  let f : Finset P × P → Option (ℝ ×ₗ List (ℝ ×ₗ ℝ)) := fun a =>
    if a.1.Nonempty then some (viewKey a.1 a.2) else none
  have hf : ∀ a b, SamePair a b → f a = f b := by
    rintro ⟨A, a⟩ _ ⟨r, hr, θ, t, rfl⟩
    by_cases hA : A.Nonempty
    · simp only [f, hA, hA.image, ite_true, viewKey_dirSim hA hr]
    · simp only [f, hA, Finset.image_nonempty, ite_false]
  have h' : f (V, x) = f (W, y) := congrArg (Quot.lift f hf) h
  by_cases hW : W.Nonempty
  · simpa only [f, hV, hW, ite_true, Option.some.injEq] using h'
  · simp [f, hV, hW] at h'

/-- **One class iff the same point up to direct similarity**, when the centre is free. -/
theorem cls_eq_iff_mem_orbit {V : Finset P} (hc : centroid V ∉ V) {x y : P} (hx : x ∈ V)
    (hy : y ∈ V) : cls V x = cls V y ↔ y ∈ orbit V x := by
  have hV : V.Nonempty := ⟨x, hx⟩
  refine ⟨fun h => (viewKey_eq_iff_mem_orbit hc hx hy).1 (viewKey_eq_of_cls_eq hV h), fun h => ?_⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
  set φ : ℝ := 2 * Real.pi * j / symQ V
  have e : ∀ z, rotAbout (centroid V) φ z = dirSim 1 φ (rotAbout (centroid V) φ 0) z := by
    intro z
    ext i
    fin_cases i <;> simp [rotAbout, dirSim] <;> ring
  have hi : V.image (dirSim 1 φ (rotAbout (centroid V) φ 0)) = V := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun z hz => ?_) ?_
    · rw [← e]; exact rot_mem hV j hz
    · rw [Finset.card_image_of_injective _ (dirSim_injective one_pos _ _)]
  have := cls_dirSim V one_pos φ (rotAbout (centroid V) φ 0) x
  rw [hi, ← e] at this
  exact this.symm

/-- **The ranks number the classes**: equal rank iff one class, every rank is less than `α(V)`, and
every number less than `α(V)` is a rank. -/
theorem ranks : Ranks := by
  intro V hc
  let := linearOrderOfSTO (WellOrderingRel (α := Quot SamePair))
  have hr : ∀ x, rank V x = ((V.image (cls V)).filter (· < cls V x)).card := fun x => by
    unfold rank; congr!
  have mono : ∀ a ∈ V.image (cls V), ∀ b, a < b →
      ((V.image (cls V)).filter (· < a)).card < ((V.image (cls V)).filter (· < b)).card := by
    intro a ha b hab
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨a, ?_, ?_⟩)
    · exact fun z hz => Finset.mem_filter.2
        ⟨(Finset.mem_filter.1 hz).1, (Finset.mem_filter.1 hz).2.trans hab⟩
    · exact Finset.mem_filter.2 ⟨ha, hab⟩
    · simp
  have inj : ∀ x ∈ V, ∀ y ∈ V, rank V x = rank V y ↔ y ∈ orbit V x := by
    intro x hx y hy
    rw [← cls_eq_iff_mem_orbit hc hx hy, hr, hr]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    rcases lt_trichotomy (cls V x) (cls V y) with h' | h' | h'
    · exact absurd h (mono _ (Finset.mem_image_of_mem _ hx) _ h').ne
    · exact h'
    · exact absurd h (mono _ (Finset.mem_image_of_mem _ hy) _ h').ne'
  have hcard : (V.image (cls V)).card = alpha V := by
    refine Finset.card_bij' (fun c _ => if h : ∃ x ∈ V, cls V x = c then orbit V h.choose else ∅)
      (fun o _ => if h : ∃ x ∈ V, orbit V x = o then cls V h.choose else cls V 0) ?_ ?_ ?_ ?_
    all_goals
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    · have h : ∃ y ∈ V, cls V y = cls V x := ⟨x, hx, rfl⟩
      rw [dite_eq_left h]; exact Finset.mem_image_of_mem _ h.choose_spec.1
    · have h : ∃ y ∈ V, orbit V y = orbit V x := ⟨x, hx, rfl⟩
      rw [dite_eq_left h]; exact Finset.mem_image_of_mem _ h.choose_spec.1
    · have h : ∃ y ∈ V, cls V y = cls V x := ⟨x, hx, rfl⟩
      simp only [dite_eq_left h]
      have h2 : ∃ y ∈ V, orbit V y = orbit V h.choose := ⟨_, h.choose_spec.1, rfl⟩
      rw [dite_eq_left h2]
      refine Eq.trans ?_ h.choose_spec.2
      refine (cls_eq_iff_mem_orbit hc h2.choose_spec.1 h.choose_spec.1).2 ?_
      rw [h2.choose_spec.2]; exact self_mem_orbit ⟨x, hx⟩ _
    · have h : ∃ y ∈ V, orbit V y = orbit V x := ⟨x, hx, rfl⟩
      simp only [dite_eq_left h]
      have h2 : ∃ y ∈ V, cls V y = cls V h.choose := ⟨_, h.choose_spec.1, rfl⟩
      rw [dite_eq_left h2]
      refine Eq.trans ?_ h.choose_spec.2
      exact (orbit_eq_of_mem ⟨x, hx⟩
        ((cls_eq_iff_mem_orbit hc h2.choose_spec.1 h.choose_spec.1).1 h2.choose_spec.2)).symm
  have lt : ∀ x ∈ V, rank V x < alpha V := by
    intro x hx
    rw [hr, ← hcard]
    refine Finset.card_lt_card (Finset.filter_ssubset.2 ⟨cls V x, Finset.mem_image_of_mem _ hx, ?_⟩)
    simp
  refine ⟨inj, lt, fun k hk => ?_⟩
  have hs : (V.image (rank V)) = Finset.range (alpha V) := by
    refine Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.2 fun x hx => Finset.mem_range.2 (lt x hx)) ?_
    rw [Finset.card_range, ← hcard]
    refine Finset.card_le_card_of_injOn (fun c => ((V.image (cls V)).filter (· < c)).card) ?_ ?_
    · intro c h
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_image.2 ⟨x, hx, hr x⟩
    · intro a ha b hb h
      rcases lt_trichotomy a b with h' | h' | h'
      · exact absurd h (mono a ha b h').ne
      · exact h'
      · exact absurd h (mono b hb a h').ne'
  have := Finset.mem_range.2 hk
  rw [← hs] at this
  exact Finset.mem_image.1 this

end

end MobilityMatters.Survey.PatternSequences.Lights.SymmetricDesign
