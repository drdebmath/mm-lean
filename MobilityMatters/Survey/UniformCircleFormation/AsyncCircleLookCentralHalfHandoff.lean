module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularSED3
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfCoRadial

@[expose] public section

/-!
# ASYNC uniform circle formation: continuation with a Half-disk turn pending

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemmas 5.3.4–5.3.6, pp. 59–63 | `centralHalf_handoff` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The robots stand at pairwise distinct positions when their paths are pairwise disjoint. -/
theorem chh_injective {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P)
    (pos_mem : ∀ u i, r.posAt u i ∈ path u i) (u : ℕ)
    (hD : ∀ i j, i ≠ j → Disjoint (path u i) (path u j)) : Function.Injective (r.posAt u) := by
  intro i j hij
  by_contra hne
  exact Set.disjoint_left.1 (hD i j hne) (pos_mem u i) (hij ▸ pos_mem u j)

/-- Continue from the first exit, including the exceptional pending turn of Lemma 5.3.5. -/
theorem centralHalf_handoff {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (laws : CentralHalfPathLaws r W Fs Cr path)
    (start t : ℕ) (hst : start ≤ t)
    (hD : ∀ s ≤ t, ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (hstart : CentralHalfExit r path start) :
    centralHalfSafe r path t ∨ ∃ u ≤ t, centralHalfEntry r path u := by
  classical
  by_cases hco : IsCoRadial (cfgAt r start)
  · exact centralHalf_handoff_coRadial hn r path laws start t hst hD hstart hco
  · right
    refine ⟨start, hst, ?_⟩
    have hI : Function.Injective (r.posAt start) := by
      intro i j hij
      by_contra hne
      have hj : r.posAt start i ∈ path start j := by
        rw [hij]
        exact laws.pos_mem start j
      exact Set.disjoint_left.1 (hD start hst i j hne) (laws.pos_mem start i) hj
    have hmem (i : Fin n) : r.posAt start i ∈ cfgAt r start :=
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hcard : 5 ≤ (cfgAt r start).card := by
      unfold cfgAt
      rw [Finset.card_image_of_injective _ hI, Finset.card_univ, Fintype.card_fin]
      exact hn
    have hreg := centralHalfExit_not_regular hn r path start hI hstart
    unfold CentralHalfExit at hstart
    obtain ⟨hH, hC, -, ⟨k, hk3⟩, hray, haway, a, b, s, -, hpaths⟩ := hstart
    left
    refine ⟨hreg, fun hP => preRegular_not_inSED3 hcard hP _ (hmem k) hk3, hC, hH, hco,
      ?_, ?_⟩
    · intro i
      rcases hpaths i with h | ⟨-, h3, hseg⟩ | ⟨-, hturn⟩ | ⟨hcl, -⟩
      · exact Or.inl h
      · exact Or.inr ⟨h3, hseg⟩
      · unfold CentralHalfWaitingTurn at hturn
        obtain ⟨-, hcl, -, -⟩ := hturn
        exact (hco ⟨_, hmem s, hcl.1⟩).elim
      · exact (hco ⟨_, hmem i, hcl.1⟩).elim
    · intro i j hij q hq q' hq' hqq
      obtain ⟨h1, h2⟩ := hray i j hij q hq q' hq' hqq
      have hq0 : q - center (cfgAt r start) ≠ 0 := sub_ne_zero.2 (haway i q hq)
      have hq0' : q' - center (cfgAt r start) ≠ 0 := sub_ne_zero.2 (haway j q' hq')
      have hij' : SameRay ℝ (r.posAt start i - center (cfgAt r start))
          (r.posAt start j - center (cfgAt r start)) :=
        (h1.trans hqq fun h => absurd h hq0).trans h2.symm fun h => absurd h hq0'
      exact hco ⟨_, hmem i, _, hmem j, fun e => hij (hI e), hij'⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
