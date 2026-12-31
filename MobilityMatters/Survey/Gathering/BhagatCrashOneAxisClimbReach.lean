module

public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisCapture
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisClimbMono
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisClimbStrip

@[expose] public section

/-!
# `GatheringObstructed`: under a fixed single top point, every correct robot reaches it

Hub task #1169 (part of #1164, #772), core of the climb (#1196): [Bhagat2016Faulttolerant] §4.3,
Lemma 7 and Theorem 3 p.60-61.  Hypotheses as in `BhagatCrashOneAxisClimb.climb`.

Conclusion `reach`: every correct robot is at `g` from some time on.  PROVED: an induction on the
finitely many levels (crashed heights and `g 1`) above the lowest height (`reach_levels`), each
step by `BhagatCrashOneAxisClimbStrip.strip` (one strip emptied, including the Zeno case), with
heights monotone by `BhagatCrashOneAxisClimbMono.climb_mono`.
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisClimbReach

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram

theorem reach_levels {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (d : PlaneEventCrash r)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    (hfair : ∀ i, i ∉ d.crashed → ∀ T, ∃ t ≥ T, r.Completes t i)
    (T : ℕ) (g : P)
    (htop : ∀ t ≥ T,
      ((∃ j, r.posAt t j = g) ∧
        ∀ j, r.posAt t j 1 ≤ g 1 ∧ (r.posAt t j 1 = g 1 → r.posAt t j = g)) ∧
      (∀ j, j ∉ d.crashed → ∀ y : P, (r.state t).phase j = .moving y →
        y 1 ≤ g 1 ∧ (y 1 = g 1 → y = g)) ∧
      (∀ j, j ∉ d.crashed → ∀ a cf, (r.state t).phase j = .looked a cf →
        (∃ l, (show P from (cf l).1) = g) ∧
          ∀ l, (show P from (cf l).1) 1 ≤ g 1 ∧ ((show P from (cf l).1) 1 = g 1 → (show P from (cf l).1) = g)))
    (T₂ : ℕ) (hT₂ : T ≤ T₂) (hcr : ∀ j ∈ d.crashed, d.crashAt j ≤ T₂) (Lv : Finset ℝ)
    (hLv : ∀ x ∈ Lv, x = g 1 ∨ ∃ j ∈ d.crashed, r.posAt T₂ j 1 = x)
    (hgLv : g 1 ∈ Lv) (hcLv : ∀ j ∈ d.crashed, r.posAt T₂ j 1 ∈ Lv) :
    ∀ n : ℕ, ∀ lo : ℝ, (Lv.filter (fun x => lo < x)).card ≤ n →
      (∃ T₄ : ℕ, ∀ t ≥ T₄, ∀ i, i ∉ d.crashed → lo ≤ r.posAt t i 1) →
      ∃ T₃ : ℕ, ∀ t ≥ T₃, ∀ i, i ∉ d.crashed → g 1 ≤ r.posAt t i 1 := by
  classical
  intro n
  induction n with
  | zero =>
    intro lo hcard hlo
    have hgle : g 1 ≤ lo := by
      by_contra hlt
      have hmem : g 1 ∈ Lv.filter (fun x => lo < x) :=
        Finset.mem_filter.2 ⟨hgLv, lt_of_not_ge hlt⟩
      have hpos := Finset.card_pos.2 ⟨_, hmem⟩
      omega
    obtain ⟨T₄, hT₄⟩ := hlo
    exact ⟨T₄, fun t ht i hi => hgle.trans (hT₄ t ht i hi)⟩
  | succ n ih =>
    intro lo hcard hlo
    by_cases hgle : g 1 ≤ lo
    · obtain ⟨T₄, hT₄⟩ := hlo
      exact ⟨T₄, fun t ht i hi => hgle.trans (hT₄ t ht i hi)⟩
    have hF : (Lv.filter (fun x => lo < x)).Nonempty :=
      ⟨g 1, Finset.mem_filter.2 ⟨hgLv, lt_of_not_ge hgle⟩⟩
    let ℓ := (Lv.filter (fun x => lo < x)).min' hF
    have hℓmem : ℓ ∈ Lv.filter (fun x => lo < x) := Finset.min'_mem _ hF
    obtain ⟨hℓLv, hloℓ⟩ := Finset.mem_filter.1 hℓmem
    have hgap : ∀ j ∈ d.crashed, ¬ (lo < r.posAt T₂ j 1 ∧ r.posAt T₂ j 1 < ℓ) := by
      rintro j hj ⟨hlo', hlt⟩
      have hmem : r.posAt T₂ j 1 ∈ Lv.filter (fun x => lo < x) :=
        Finset.mem_filter.2 ⟨hcLv j hj, hlo'⟩
      exact (not_lt_of_ge (Finset.min'_le _ _ hmem)) hlt
    have hstrip := BhagatCrashOneAxisClimbStrip.strip r d hrule hfair T g htop T₂ hT₂ hcr lo ℓ
      (hLv ℓ hℓLv) hgap hlo
    refine ih ℓ ?_ hstrip
    have hsub : Lv.filter (fun x => ℓ < x) ⊆ (Lv.filter (fun x => lo < x)).erase ℓ := by
      intro x hx
      obtain ⟨hxLv, hℓx⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_erase.2 ⟨ne_of_gt hℓx, Finset.mem_filter.2 ⟨hxLv, hloℓ.trans hℓx⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hℓmem] at hle
    omega

theorem reach {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (d : PlaneEventCrash r)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    (hfair : ∀ i, i ∉ d.crashed → ∀ T, ∃ t ≥ T, r.Completes t i)
    (T : ℕ) (g : P)
    (htop : ∀ t ≥ T,
      ((∃ j, r.posAt t j = g) ∧
        ∀ j, r.posAt t j 1 ≤ g 1 ∧ (r.posAt t j 1 = g 1 → r.posAt t j = g)) ∧
      (∀ j, j ∉ d.crashed → ∀ y : P, (r.state t).phase j = .moving y →
        y 1 ≤ g 1 ∧ (y 1 = g 1 → y = g)) ∧
      (∀ j, j ∉ d.crashed → ∀ a cf, (r.state t).phase j = .looked a cf →
        (∃ l, (show P from (cf l).1) = g) ∧
          ∀ l, (show P from (cf l).1) 1 ≤ g 1 ∧ ((show P from (cf l).1) 1 = g 1 → (show P from (cf l).1) = g))) :
    ∀ i, i ∉ d.crashed → ∃ T' : ℕ, ∀ t ≥ T', r.posAt t i = g := by
  classical
  intro i₀ hi₀
  obtain ⟨T₁, hT₁, hmono⟩ :=
    BhagatCrashOneAxisClimbMono.climb_mono r d hrule hfair T g htop
  have hup : ∀ j, j ∉ d.crashed → ∀ t ≥ T₁, r.posAt T₁ j 1 ≤ r.posAt t j 1 := by
    intro j hj t ht
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih => exact ih.trans (hmono t ht j hj).1
  let T₂ := T₁ ⊔ Finset.univ.sup d.crashAt
  have hT₂ : T ≤ T₂ := hT₁.trans le_sup_left
  have hcr : ∀ j ∈ d.crashed, d.crashAt j ≤ T₂ := fun j _ =>
    le_trans (Finset.le_sup (f := d.crashAt) (Finset.mem_univ j)) le_sup_right
  let Lv : Finset ℝ := insert (g 1)
    ((Finset.univ.filter (fun j => j ∈ d.crashed)).image fun j => r.posAt T₂ j 1)
  have hLv : ∀ x ∈ Lv, x = g 1 ∨ ∃ j ∈ d.crashed, r.posAt T₂ j 1 = x := by
    intro x hx
    rcases Finset.mem_insert.1 hx with h | h
    · exact Or.inl h
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
      exact Or.inr ⟨j, (Finset.mem_filter.1 hj).2, rfl⟩
  have hgLv : g 1 ∈ Lv := Finset.mem_insert_self _ _
  have hcLv : ∀ j ∈ d.crashed, r.posAt T₂ j 1 ∈ Lv := fun j hj =>
    Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩, rfl⟩)
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let lo := Finset.univ.inf' hne (fun j => r.posAt T₁ j 1)
  have hlo : ∃ T₄ : ℕ, ∀ t ≥ T₄, ∀ i, i ∉ d.crashed → lo ≤ r.posAt t i 1 :=
    ⟨T₁, fun t ht j hj =>
      le_trans (Finset.inf'_le _ (Finset.mem_univ j)) (hup j hj t ht)⟩
  obtain ⟨T₃, hT₃⟩ := reach_levels r d hrule hfair T g htop T₂ hT₂ hcr Lv hLv hgLv hcLv
    _ lo le_rfl hlo
  refine ⟨T₃ ⊔ T, fun t ht => ?_⟩
  have h1 := hT₃ t (le_trans le_sup_left ht) i₀ hi₀
  have h2 := (htop t (le_trans le_sup_right ht)).1.2 i₀
  exact h2.2 (le_antisymm h2.1 h1)

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisClimbReach
