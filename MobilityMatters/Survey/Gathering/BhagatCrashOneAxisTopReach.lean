module

public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisReachMono
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisReachStrip

@[expose] public section

/-!
# `GatheringObstructed`: correct robots reach the maximal height again and again

Hub task #1222 piece ([Bhagat2016Faulttolerant] §4.3, Lemma 6 and Theorem 3): at arbitrarily late times some correct robot stands at height `h`.

| Source | Lean name | Status |
|---|---|---|
| [Bhagat2016Faulttolerant] §4.3, step of Lemma 6 / Theorem 3 | `correct_reach` | PROVED (from `ReachMono.reach_mono` and `ReachStrip.reach_strip`) |
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopReach

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram

theorem correct_reach {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (d : PlaneEventCrash r)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    (hfair : ∀ i, i ∉ d.crashed → ∀ T, ∃ t ≥ T, r.Completes t i)
    (T₀ : ℕ) (h : ℝ)
    (hh : ∀ t ≥ T₀, (∃ j, r.posAt t j 1 = h) ∧ ∀ j, r.posAt t j 1 ≤ h)
    (hcor : ∃ i, i ∉ d.crashed) :
    ∀ T, ∃ t ≥ T, ∃ c, c ∉ d.crashed ∧ r.posAt t c 1 = h := by
  classical
  by_contra hneg
  push Not at hneg
  obtain ⟨T', hT'⟩ := hneg
  set T := T' ⊔ T₀ with hTdef
  have hT : T₀ ≤ T := le_sup_right
  have hlow : ∀ t ≥ T, ∀ c, c ∉ d.crashed → r.posAt t c 1 < h := fun t ht c hc =>
    lt_of_le_of_ne ((hh t (le_trans hT ht)).2 c) (hT' t (le_trans le_sup_left ht) c hc)
  obtain ⟨T₁, hT₁, hmono⟩ := BhagatCrashOneAxisReachMono.reach_mono r d hrule hfair T₀ h hh T hT hlow
  have hup : ∀ j, j ∉ d.crashed → ∀ t ≥ T₁, r.posAt T₁ j 1 ≤ r.posAt t j 1 := by
    intro j hj t ht
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih => exact le_trans ih (hmono t ht j hj).1
  set T₂ := T₁ ⊔ Finset.univ.sup d.crashAt with hT₂def
  have hT₂ : T₁ ≤ T₂ := le_sup_left
  have hcr : ∀ j ∈ d.crashed, d.crashAt j ≤ T₂ := fun j _ =>
    le_trans (Finset.le_sup (f := d.crashAt) (Finset.mem_univ j)) le_sup_right
  set Lv : Finset ℝ := insert h
    ((Finset.univ.filter (fun j => j ∈ d.crashed)).image fun j => r.posAt T₂ j 1) with hLvdef
  have hLv : ∀ x ∈ Lv, x = h ∨ ∃ j ∈ d.crashed, r.posAt T₂ j 1 = x := by
    intro x hx
    rcases Finset.mem_insert.1 hx with hx' | hx'
    · exact Or.inl hx'
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx'
      exact Or.inr ⟨j, (Finset.mem_filter.1 hj).2, rfl⟩
  have hhLv : h ∈ Lv := Finset.mem_insert_self _ _
  have hcLv : ∀ j ∈ d.crashed, r.posAt T₂ j 1 ∈ Lv := fun j hj =>
    Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩, rfl⟩)
  have levels : ∀ n : ℕ, ∀ lo : ℝ, (Lv.filter (fun x => lo < x)).card ≤ n →
      (∃ T₄ : ℕ, ∀ t ≥ T₄, ∀ i, i ∉ d.crashed → lo ≤ r.posAt t i 1) →
      ∃ T₃ : ℕ, ∀ t ≥ T₃, ∀ i, i ∉ d.crashed → h ≤ r.posAt t i 1 := by
    intro n
    induction n with
    | zero =>
      intro lo hcard hlo
      have hle : h ≤ lo := by
        by_contra hlt
        push Not at hlt
        have hm : h ∈ Lv.filter (fun x => lo < x) := Finset.mem_filter.2 ⟨hhLv, hlt⟩
        have hpos := Finset.card_pos.2 ⟨_, hm⟩
        omega
      obtain ⟨T₄, hT₄⟩ := hlo
      exact ⟨T₄, fun t ht i hi => le_trans hle (hT₄ t ht i hi)⟩
    | succ n ih =>
      intro lo hcard hlo
      by_cases hle : h ≤ lo
      · obtain ⟨T₄, hT₄⟩ := hlo
        exact ⟨T₄, fun t ht i hi => le_trans hle (hT₄ t ht i hi)⟩
      push Not at hle
      have hF : (Lv.filter (fun x => lo < x)).Nonempty := ⟨h, Finset.mem_filter.2 ⟨hhLv, hle⟩⟩
      set ℓ := (Lv.filter (fun x => lo < x)).min' hF with hℓdef
      have hℓmem : ℓ ∈ Lv.filter (fun x => lo < x) := Finset.min'_mem _ hF
      have hℓLv : ℓ ∈ Lv := (Finset.mem_filter.1 hℓmem).1
      have hloℓ : lo < ℓ := (Finset.mem_filter.1 hℓmem).2
      have hgap : ∀ j ∈ d.crashed, ¬ (lo < r.posAt T₂ j 1 ∧ r.posAt T₂ j 1 < ℓ) := by
        rintro j hj ⟨h1, h2⟩
        have hm : r.posAt T₂ j 1 ∈ Lv.filter (fun x => lo < x) :=
          Finset.mem_filter.2 ⟨hcLv j hj, h1⟩
        have hmin : ℓ ≤ r.posAt T₂ j 1 := Finset.min'_le _ _ hm
        exact (not_lt_of_ge hmin) h2
      have hstrip := BhagatCrashOneAxisReachStrip.reach_strip r d hrule hfair T₀ h hh T hT hlow
        T₁ hT₁ hmono T₂ hT₂ hcr lo ℓ (hLv ℓ hℓLv) hgap hlo
      apply ih ℓ _ hstrip
      have hsub : Lv.filter (fun x => ℓ < x) ⊂ Lv.filter (fun x => lo < x) := by
        refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨ℓ, hℓmem, ?_⟩
        · intro x hx
          obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_filter.2 ⟨hx1, lt_trans hloℓ hx2⟩
        · intro hx
          exact lt_irrefl ℓ (Finset.mem_filter.1 hx).2
      have := Finset.card_lt_card hsub
      omega
  obtain ⟨i₀, hi₀⟩ := hcor
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  set lo := Finset.univ.inf' hne (fun j => r.posAt T₁ j 1) with hlodef
  have hlo : ∃ T₄ : ℕ, ∀ t ≥ T₄, ∀ i, i ∉ d.crashed → lo ≤ r.posAt t i 1 :=
    ⟨T₁, fun t ht j hj =>
      le_trans (Finset.inf'_le _ (Finset.mem_univ j)) (hup j hj t ht)⟩
  obtain ⟨T₃, hT₃⟩ := levels _ lo le_rfl hlo
  exact (hlow (T₃ ⊔ T) le_sup_right i₀ hi₀).not_ge
    (hT₃ (T₃ ⊔ T) le_sup_left i₀ hi₀)

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopReach
