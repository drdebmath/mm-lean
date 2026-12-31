module

public import MobilityMatters.Variants.Gathering.ThreeColourPhases

@[expose] public section

/-!
# The mixed A/B phase

Starting with at least one robot of colour A and one of colour B, the global
three-colour rule cannot remain in the A/B phase forever under a fair schedule.
The fixed B support supplies the target; an A robot eventually reaches it and
changes to C on its next activation.

**Survey linkage (artifact audit, hub task 335, 21 Nov 2026).** Classification (b), supporting lemma file. `mixedAB_eventually_C` is used by `Survey.Gathering.ThreeColourSolves.global_gathers` (`Survey/Gathering/ThreeColourSolves.lean`), which yields `ThreeColourSolves.algorithm_solves`, the solver witness of the generated full-light SSYNC model `model_lights_ssync`. That witness is the non-vacuity certificate `Survey.Gathering.OneColourLower.nonvacuous` of record `gathering/lights-ssync/lower_bound/Prencipe2007Impossibility` (`Claims.gathering.obligation_lb_Prencipe2007Impossibility_lights_ssync_0`, proved as `Survey.Gathering.Proofs.obligation_lb_Prencipe2007Impossibility_lights_ssync_0_discharged`), and is also used by `TwoColourCounterexampleModel` and `LightsAsyncSolves`. It does not prove the two-colour upper bound `obligation_Terai2023Gathering_lights_ssync_0`.
-/

namespace MobilityMatters.Variants.Gathering.ThreeColourMixed

open Classical
open MobilityMatters
open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Variants.Gathering.ThreeColourPhases
open MobilityMatters.Variants.Gathering.ThreeColourWitness

private theorem mixed_rule_B {cfg : Config} (hc : support cfg C = ∅)
    (hb : (support cfg B).Nonempty) (ha : (support cfg A).Nonempty)
    {i : Fin 3} (hi : (cfg i).2 = B) :
    globalRule cfg i = (B, (cfg i).1) := by
  simp [globalRule, hc, Finset.nonempty_iff_ne_empty.mp hb,
    Finset.nonempty_iff_ne_empty.mp ha, hi]

private theorem mixed_rule_A {cfg : Config} (hc : support cfg C = ∅)
    (hb : (support cfg B).Nonempty) (ha : (support cfg A).Nonempty)
    {i : Fin 3} (hi : (cfg i).2 = A) :
    globalRule cfg i = (if (cfg i).1 = centre (support cfg B)
      then (C, (cfg i).1) else (A, centre (support cfg B))) := by
  have hAB : A ≠ B := by decide
  simp [globalRule, hc, Finset.nonempty_iff_ne_empty.mp hb, Finset.nonempty_iff_ne_empty.mp ha, hi, hAB]

private theorem support_nonempty_of_robot {cfg : Config} {c : Fin 3}
    (h : ∃ i, (cfg i).2 = c) : (support cfg c).Nonempty := by
  obtain ⟨i, hi⟩ := h
  refine ⟨(cfg i).1, ?_⟩
  simpa only [support, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] using (show ∃ j, (cfg j).2 = c ∧ (cfg j).1 = (cfg i).1 from ⟨i, hi, rfl⟩)

/-- In every fair execution starting with both A and B present, some robot
eventually changes to C. The contradiction hypothesis is used only to derive
the invariants from the real rule table: it forces the A robot not to take the
rule's C transition when it first reaches the fixed B centre. -/
theorem mixedAB_eventually_C {σ : RoundSchedule (Fin 3)} (hfair : σ.Fair)
    (cfg : ℕ → Config) (τ : ℕ → Fin 3 → ℝ)
    (hA : ∃ i, (cfg 0 i).2 = A) (hB : ∃ i, (cfg 0 i).2 = B)
    (hrec : ∀ t, cfg (t + 1) = globalStep (σ t) (τ t) (cfg t)) :
    ∃ t i, (cfg t i).2 = C := by
  classical
  by_contra hnever
  have hnC : ∀ t i, (cfg t i).2 ≠ C := by
    intro t i hci
    exact hnever ⟨t, i, hci⟩
  have hinv : ∀ t i,
      ((cfg 0 i).2 = A → (cfg t i).2 = A) ∧
      ((cfg 0 i).2 = B → (cfg t i).2 = B ∧ (cfg t i).1 = (cfg 0 i).1) := by
    intro t
    induction t with
    | zero => intro i; simp
    | succ t ih =>
      intro i
      have hc : support (cfg t) C = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        intro ⟨p, hp⟩
        simp only [support, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at hp
        obtain ⟨j, hj, _⟩ := hp
        exact hnC t j hj
      have hb : (support (cfg t) B).Nonempty := by
        obtain ⟨j, hj⟩ := hB
        apply support_nonempty_of_robot
        exact ⟨j, (ih j).2 hj |>.1⟩
      have ha : (support (cfg t) A).Nonempty := by
        obtain ⟨j, hj⟩ := hA
        apply support_nonempty_of_robot
        exact ⟨j, (ih j).1 hj⟩
      constructor
      · intro hiA
        have ownA : (cfg t i).2 = A := (ih i).1 hiA
        have hr := mixed_rule_A hc hb ha ownA
        by_cases hactive : i ∈ σ t
        · have heq : (cfg (t + 1) i).2 = (globalRule (cfg t) i).1 := by
            rw [hrec t]
            simp only [globalStep, ite_eq_left hactive]
          rw [hr] at heq
          by_cases ht : (cfg t i).1 = centre (support (cfg t) B)
          · simp only [ite_eq_left ht] at heq
            exact False.elim (hnC (t + 1) i heq)
          · simpa only [ite_eq_right ht] using heq
        · simpa only [hrec t, globalStep, ite_eq_right hactive] using ownA
      · intro hiB
        have ownB : (cfg t i).2 = B := (ih i).2 hiB |>.1
        have posB : (cfg t i).1 = (cfg 0 i).1 := (ih i).2 hiB |>.2
        have hr := mixed_rule_B hc hb ha ownB
        by_cases hactive : i ∈ σ t
        · rw [hrec t]
          simp only [globalStep, ite_eq_left hactive, hr]
          constructor
          · trivial
          · exact (stopPoint_eq_target_of_dist_le one_pos (by simp)).trans posB
        · simpa only [hrec t, globalStep, ite_eq_right hactive] using And.intro ownB posB
  obtain ⟨a, ha0⟩ := hA
  let g : P := centre (support (cfg 0) B)
  have hbpos : ∀ t j, (cfg 0 j).2 = B → (cfg t j).1 = (cfg 0 j).1 :=
    fun t j hj => (hinv t j).2 hj |>.2
  have hBsupport : ∀ t, support (cfg t) B = support (cfg 0) B := by
    intro t
    ext p
    simp only [support, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi0 : (cfg 0 i).2 = B := by
        have hnotC := hnC 0 i
        have hstartAorB : (cfg 0 i).2 = A ∨ (cfg 0 i).2 = B := by
          change (cfg 0 i).2 ≠ (2 : Fin 3) at hnotC
          change (cfg 0 i).2 = (0 : Fin 3) ∨ (cfg 0 i).2 = (1 : Fin 3)
          omega
        rcases hstartAorB with hA0 | hB0
        · have hnowA := (hinv t i).1 hA0
          exact False.elim (by rw [hnowA] at hi; exact (by decide : A ≠ B) hi)
        · exact hB0
      exact ⟨i, hi0, (hbpos t i hi0).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, (hinv t i).2 hi |>.1, hbpos t i hi⟩
  let pos : ℕ → Fin 3 → P := fun t i =>
    if (cfg 0 i).2 = A then (cfg t i).1 else g
  have hstep : ∀ t i,
      (i ∈ σ t → pos (t + 1) i = stopPoint (pos t i) g (τ t i) 1) ∧
      (i ∉ σ t → pos (t + 1) i = pos t i) := by
    intro t i
    by_cases hi : (cfg 0 i).2 = A
    · have own : (cfg t i).2 = A := (hinv t i).1 hi
      have hc : support (cfg t) C = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        intro ⟨p, hp⟩
        simp only [support, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at hp
        obtain ⟨j, hj, _⟩ := hp
        exact hnC t j hj
      have hb : (support (cfg t) B).Nonempty := by
        rw [hBsupport t]
        exact support_nonempty_of_robot hB
      have ha : (support (cfg t) A).Nonempty := by
        apply support_nonempty_of_robot
        exact ⟨a, (hinv t a).1 ha0⟩
      have hr := mixed_rule_A hc hb ha own
      constructor
      · intro hactive
        rw [hBsupport t] at hr
        have hd : (globalRule (cfg t) i).2 = g := by
          rw [hr]
          split_ifs with ht
          · exact ht
          · rfl
        simp only [pos, ite_eq_left hi]
        rw [hrec t]
        simp only [globalStep, ite_eq_left hactive, hd]
      · intro hinactive
        simp only [pos, ite_eq_left hi, hrec t, globalStep, ite_eq_right hinactive]
    · constructor
      · intro _
        simp only [pos, ite_eq_right hi]
        exact (stopPoint_eq_target_of_dist_le one_pos (by simp)).symm
      · intro _
        simp [pos, hi]
  obtain ⟨T, hT⟩ := fair_fixed_target_capture σ hfair pos g
    (fun t i => τ t i) (δ := 1) one_pos hstep
  obtain ⟨u, hu, hactive⟩ := hfair a T
  have haA : (cfg 0 a).2 = A := ha0
  have hpos : (cfg u a).1 = g := by
    have := hT u hu a
    simpa [pos, haA] using this
  have haColor : (cfg u a).2 = A := (hinv u a).1 haA
  have hc : support (cfg u) C = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    intro ⟨p, hp⟩
    simp only [support, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp
    obtain ⟨j, hj, _⟩ := hp
    exact hnC u j hj
  have hb : (support (cfg u) B).Nonempty := by
    rw [hBsupport u]
    exact support_nonempty_of_robot hB
  have ha : (support (cfg u) A).Nonempty := by
    apply support_nonempty_of_robot
    exact ⟨a, (hinv u a).1 ha0⟩
  have hr := mixed_rule_A hc hb ha haColor
  rw [hBsupport u] at hr
  have hnext := congrArg (fun q : Config => (q a).2) (hrec u)
  simp only [globalStep, ite_eq_left hactive] at hnext
  have : (globalRule (cfg u) a).1 = C := by
    rw [hr]
    simp only [show (cfg u a).1 = centre (support (cfg 0) B) from hpos, ite_eq_left]
  change (cfg (u + 1) a).2 = (globalRule (cfg u) a).1 at hnext
  exact hnC (u + 1) a (hnext.trans this)

#print axioms mixedAB_eventually_C

end MobilityMatters.Variants.Gathering.ThreeColourMixed
