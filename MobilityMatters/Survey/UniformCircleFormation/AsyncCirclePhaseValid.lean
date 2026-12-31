module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseReadyFinish
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseMoveAll
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseWalkers

@[expose] public section

/-!
# Uniform circle formation in ASYNC: from a frozen Valid swarm to the first walker configuration

Source: [Flocchini2017Uniform] (arXiv version), Lemmas 5.3.7-5.3.10 pp. 62-66 and the first
paragraph of the proof of Lemma 5.3.13 p. 70 (the time `t_1`). Subtask of #963. The conclusion is
the property `LinkAt W r t'` of `AsyncCirclePhaseStart`, written out.

**Proof.** Lemma 5.3.10 takes a Ready configuration to a Valid and Waiting configuration
with its internal robots on their finish lines. If some internal robot is not a walker,
Lemma 5.3.9 moves robots to SEC. Its partial outcome decreases the internal count and returns
to the Ready procedure, which cannot increase that count. Strong induction on the internal
count therefore suffices. When every internal robot is a walker, Lemma 5.3.8 reaches `t_1`.
Every phase also allows an exit at a frozen Regular or Pre-regular configuration.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.3.7-5.3.10, proof of Lemma 5.3.13 p. 70 (first paragraph) | `valid_reaches_link` | PROVED (CONDITIONAL: `RulesOk`, `CritOk`, `GenSpec`, and collision freedom) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- Lemmas 5.3.7-5.3.10 and the first paragraph of the proof of Lemma 5.3.13: frozen in a Valid
(not Central, not Regular, not Pre-regular) configuration, a fair collision-free run that never
reaches the goal either freezes later in a Regular or Pre-regular configuration or reaches a time
`t_1`: frozen, Valid and Waiting and Ready, the walkers on `SEC/3`, every other robot on `SEC`. -/
theorem valid_reaches_link {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    (hG : ¬ UniformCircleFormation.Goal r.posAt) {t : ℕ} (hz : FrozenAt r t)
    (hV : IsValid (cfgAt r t)) (hNR : ¬ IsRegular (cfgAt r t))
    (hNP : ¬ IsPreRegular (cfgAt r t)) (hNC : ¬ IsCentral (cfgAt r t)) :
    (∃ t', t ≤ t' ∧ FrozenAt r t' ∧ (IsRegular (cfgAt r t') ∨ IsPreRegular (cfgAt r t'))) ∨
    ∃ t', t ≤ t' ∧ FrozenAt r t' ∧ (cfgAt r t').card = n ∧ IsValid (cfgAt r t') ∧
      IsWaiting (cfgAt r t') ∧ IsReady (cfgAt r t') ∧
      ∀ x ∈ cfgAt r t', (x ∈ W (cfgAt r t') → OnSEC3 (cfgAt r t') x) ∧
        (x ∉ W (cfgAt r t') → OnSEC (cfgAt r t') x) := by
  classical
  let escaped : Prop :=
    ∃ t', t ≤ t' ∧ FrozenAt r t' ∧ (IsRegular (cfgAt r t') ∨ IsPreRegular (cfgAt r t'))
  let reached : Prop :=
    escaped ∨ ∃ t', t ≤ t' ∧ FrozenAt r t' ∧ (cfgAt r t').card = n ∧ IsValid (cfgAt r t') ∧
      IsWaiting (cfgAt r t') ∧ IsReady (cfgAt r t') ∧
      ∀ x ∈ cfgAt r t', (x ∈ W (cfgAt r t') → OnSEC3 (cfgAt r t') x) ∧
        (x ∉ W (cfgAt r t') → OnSEC (cfgAt r t') x)
  change reached
  have walk : ∀ u, t ≤ u → FrozenAt r u → IsValid (cfgAt r u) → IsWaiting (cfgAt r u) →
      (IsReady (cfgAt r u) → ∀ x ∈ intPts (cfgAt r u), OnFinishLine Fs (cfgAt r u) x) →
      intPts (cfgAt r u) ⊆ W (cfgAt r u) → ¬ IsRegular (cfgAt r u) →
      ¬ IsPreRegular (cfgAt r u) → ¬ IsCentral (cfgAt r u) →
      reached := by
    intro u hu hzu hVu hWu hLu hsub hru hpu hcu
    have hcard : (cfgAt r u).card = n := by
      simp [cfgAt, Finset.card_image_of_injective _ (hI u)]
    have hne : (W (cfgAt r u)).Nonempty := by
      by_cases hi : (intPts (cfgAt r u)).Nonempty
      · obtain ⟨x, hx⟩ := hi
        exact ⟨x, hsub hx⟩
      have hall : ∀ x ∈ cfgAt r u, OnSEC (cfgAt r u) x := by
        intro x hx
        by_contra h
        exact hi ⟨x, Finset.mem_filter.2 ⟨hx, h⟩⟩
      by_cases hk : numClasses (cfgAt r u) = 1
      · rcases single_class_regular_or_preRegular (by rw [hcard]; exact hn) hall hk with h | h
        · exact absurd h hru
        · exact absurd h hpu
      have hpos : 0 < numClasses (cfgAt r u) := by
        unfold numClasses
        exact Finset.card_pos.2
          ((Finset.card_pos.1 (by rw [hcard]; omega : 0 < (cfgAt r u).card)).image _)
      obtain ⟨⟨x, hx, hxC⟩, -⟩ := hR.walker_movable _ hcard hVu hWu hall (by omega)
      refine ⟨x, ?_⟩
      rw [hxC]
      exact Finset.mem_filter.2 ⟨hx, rfl⟩
    rcases waiting_moves_walkers hn hR hC hT r h0 hI hF hG hzu hVu hWu hLu hsub hne hru hpu hcu
      with ⟨t', h1, h2⟩ | ⟨t', h1, h2⟩
    · exact Or.inl ⟨t', hu.trans h1, h2⟩
    · exact Or.inr ⟨t', hu.trans h1, h2⟩
  have reach : ∀ k u, (intPts (cfgAt r u)).card = k → t ≤ u → FrozenAt r u →
      IsValid (cfgAt r u) → ¬ IsRegular (cfgAt r u) → ¬ IsPreRegular (cfgAt r u) →
      ¬ IsCentral (cfgAt r u) → reached := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro u hku htu hzu hv hr hp hc
      have prepared : escaped ∨ ∃ v, t ≤ v ∧ FrozenAt r v ∧ IsValid (cfgAt r v) ∧
          IsWaiting (cfgAt r v) ∧
          (IsReady (cfgAt r v) → ∀ x ∈ intPts (cfgAt r v), OnFinishLine Fs (cfgAt r v) x) ∧
          ¬ IsRegular (cfgAt r v) ∧ ¬ IsPreRegular (cfgAt r v) ∧ ¬ IsCentral (cfgAt r v) ∧
          (intPts (cfgAt r v)).card ≤ k := by
        by_cases hd : IsReady (cfgAt r u)
        · obtain ⟨v, huv, hzv, hout⟩ :=
            ready_reaches_finish_card hn hR hC hT r h0 hI hF hG hzu hv hd
          rcases hout with hreg | hpre | ⟨hvv, -, hwv, hcv, hf, hle⟩
          · exact Or.inl ⟨v, htu.trans huv, hzv, Or.inl hreg⟩
          · exact Or.inl ⟨v, htu.trans huv, hzv, Or.inr hpre⟩
          · by_cases he : IsRegular (cfgAt r v) ∨ IsPreRegular (cfgAt r v)
            · exact Or.inl ⟨v, htu.trans huv, hzv, he⟩
            obtain ⟨hrv, hpv⟩ := not_or.mp he
            exact Or.inr ⟨v, htu.trans huv, hzv, hvv, hwv, fun _ => hf, hrv, hpv, hcv,
              hle.trans_eq hku⟩
        · exact Or.inr ⟨u, htu, hzu, hv, hv.2.2.2.resolve_left hd, fun h => (hd h).elim,
            hr, hp, hc, hku.le⟩
      rcases prepared with he | ⟨v, htv, hzv, hvv, hwv, hf, hrv, hpv, hcv, hle⟩
      · exact Or.inl he
      by_cases hsub : intPts (cfgAt r v) ⊆ W (cfgAt r v)
      · exact walk v htv hzv hvv hwv hf hsub hrv hpv hcv
      obtain ⟨s, hvs, hzs, hout⟩ :=
        waiting_moves_all hn hR hC hT r h0 hI hF hG hzv hvv hwv hf hsub hrv hpv hcv
      have hts := htv.trans hvs
      rcases hout with hreg | hpre | ⟨hvs', hws, hcs, hSEC⟩ |
        ⟨hvs', -, hcs, -, hlt⟩
      · exact Or.inl ⟨s, hts, hzs, Or.inl hreg⟩
      · exact Or.inl ⟨s, hts, hzs, Or.inr hpre⟩
      · by_cases he : IsRegular (cfgAt r s) ∨ IsPreRegular (cfgAt r s)
        · exact Or.inl ⟨s, hts, hzs, he⟩
        obtain ⟨hrs, hps⟩ := not_or.mp he
        have hempty : intPts (cfgAt r s) = ∅ :=
          Finset.filter_eq_empty_iff.2 fun x hx h => h (hSEC x hx)
        exact walk s hts hzs hvs' hws (fun _ x hx => by simp [hempty] at hx)
          (by rw [hempty]; exact Finset.empty_subset _) hrs hps hcs
      · by_cases he : IsRegular (cfgAt r s) ∨ IsPreRegular (cfgAt r s)
        · exact Or.inl ⟨s, hts, hzs, he⟩
        obtain ⟨hrs, hps⟩ := not_or.mp he
        exact ih _ (hlt.trans_le hle) s rfl hts hzs hvs' hrs hps hcs
  exact reach _ t rfl le_rfl hz hV hNR hNP hNC

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
