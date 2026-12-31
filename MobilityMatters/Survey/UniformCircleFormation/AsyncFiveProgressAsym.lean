module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveAsymClassify
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveAsymCount
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveAsymWalker
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveAsymMiddle
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveAsymOnePairReach
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveAsymTwoPairAxis
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveAsymSymFinish
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveAsymUniFinish
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveAsymGrow
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleStdRulesOk

@[expose] public section

/-!
# Uniform circle formation in ASYNC, five robots: asymmetric progress

Source: [Flocchini2017Uniform] (arXiv version), Theorem 5.4.3 (pp. 73-75). Subtask of #731.

| Source | Lean name | Status |
| --- | --- | --- |
| Theorem 5.4.3, asymmetric case (p. 75) | `five_chain_asym` | PROVED (via subtasks #1336-#1344) |

On each link whose endpoints have no axis, a singleton walker reaches the antipode of an
external point. Existing antipodal pairs persist. Five points support at most two pairs,
so three successive links cannot all have asymmetric endpoints.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- If a valid chain link takes `A` to `B`, the walker of `A` is the singleton `{w}`, `A` has the asymmetric middle configuration `fiveAsymMid A w`, and the finish set of that middle is `{z}` with a relocation to `{z}`, then `B` is `A` with `w` replaced by `z`. -/
private theorem five_asym_finish_link {A B : Finset P} {w p z : P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) (hW : fiveWalker A = {w})
    (hm : FiveAsymMiddle A w p) (hF : finishSet5 (fiveAsymMid A w) = {z})
    (hr : IsRelocation (fiveAsymMid A w) {z}) :
    B = insert z (A.erase w) := by
  let M := fiveAsymMid A w
  let u := antiFoot A w
  have hu : u ∈ intPts M := by rw [hm.internal]; exact Finset.mem_singleton_self u
  obtain ⟨g, hg⟩ := fs_corr_of_reloc hm.middle_valid hr
  have hg' : IsFinishCorr M g (finishSet5 M) := by rw [hF]; exact hg
  have hvalue (f : P → P) (hf : IsFinishCorr M f (finishSet5 M)) : f u = z := by
    have hv := (sro_corr_mem hf hu).1
    rw [hF] at hv
    exact Finset.mem_singleton.1 hv
  have hex : ∃! y, ∃ f, IsFinishCorr M f (finishSet5 M) ∧ f u = y :=
    ⟨z, ⟨g, hg', hvalue g hg'⟩, fun y ⟨f, hf, hy⟩ => hy.symm.trans (hvalue f hf)⟩
  have hz : fiveFinish M u = z := by
    unfold fiveFinish
    rw [dite_eq_left hex]
    obtain ⟨f, hf, heq⟩ := Classical.choose_spec hex.exists
    exact heq.symm.trans (hvalue f hf)
  have hM : (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A) = M := by
    rw [hW, Finset.image_singleton]
    ext x
    simp [M, fiveAsymMid, and_comm]
  have he := h.2.2.2.2
  unfold nextS at he
  rw [hM] at he
  change B = extPts M ∪ (intPts M).image (fiveFinish M) at he
  rw [hm.external, hm.internal, Finset.image_singleton, hz] at he
  simpa [Finset.union_comm] using he

/-- On a valid chain link from `A` to `B`, if neither `A` nor `B` has an axis of symmetry, then the number of antipodal points strictly increases from `A` to `B`. -/
private theorem five_asym_link_increase {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B)
    (hna : ¬ HasAxis A) (hnb : ¬ HasAxis B) :
    (antipodalPts A).card < (antipodalPts B).card := by
  have hn := h.1
  have hv := h.2.1
  have hs := h.2.2.1
  have hU := (five_asym_axis_type hn hv hs).2 hna
  have hc := five_asym_antipodal_cases hn hv hs
  obtain ⟨w, hw, hW, hm, hwa, hzero, hone⟩ :=
    five_asym_one_walker hn hv hs hU h.2.2.2.1 hc
  obtain ⟨p, hp⟩ := five_asym_middle hn hv hs hw hm
  have ht : ¬ HasAxis (insert p (A.erase w)) := by
    intro ha
    have htype := (five_asym_axis_type hp.projected_card hp.projected_valid hp.projected_sec).1 ha
    obtain ⟨hF, hr⟩ := five_asym_symmetric_finish hp htype
    exact hnb ((five_asym_finish_link h hW hp hF hr).symm ▸ ha)
  have hreach : ∃ q ∈ A.erase w, Reachable A w (antipode A q) := by
    rcases hc with h0 | h2 | h4
    · exact hzero h0
    · exact five_asym_one_pair_reaches hn hv hs hw h2 hwa (hone h2)
    · exact (ht (five_asym_two_pair_axis hn hv hs hw h4 hwa hp)).elim
  have hu := (five_asym_axis_type hp.projected_card hp.projected_valid hp.projected_sec).2 ht
  obtain ⟨q, hq, hF, hr⟩ := five_asym_unilateral_finish hp hu hreach
  exact five_asym_antipodal_grows hv hs hp hwa hq hr (five_asym_finish_link h hW hp hF hr)

/-- Theorem 5.4.3, asymmetric case (p. 75): every chain of frozen Valid configurations of the
five-robot algorithm reaches a set with an axis of symmetry. -/
theorem five_chain_asym (S : ℕ → Finset P)
    (h : ∀ i, ValidChainLink fiveWalker fiveFinish 5 (S i) (S (i + 1))) :
    ∃ i, HasAxis (S i) := by
  by_contra hnone
  have hna (i : ℕ) : ¬ HasAxis (S i) := fun hi => hnone ⟨i, hi⟩
  have h01 := five_asym_link_increase (h 0) (hna 0) (hna 1)
  have h12 := five_asym_link_increase (h 1) (hna 1) (hna 2)
  have h23 := five_asym_link_increase (h 2) (hna 2) (hna 3)
  norm_num at h01 h12 h23
  have hbound (i : ℕ) :
      (antipodalPts (S i)).card = 0 ∨ (antipodalPts (S i)).card = 2 ∨
        (antipodalPts (S i)).card = 4 := by
    rcases five_asym_antipodal_cases (h i).1 (h i).2.1 (h i).2.2.1 with h0 | h2 | h4
    · left
      simp [h0]
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h4)
  have h0 := hbound 0
  have h1 := hbound 1
  have h2 := hbound 2
  have h3 := hbound 3
  omega

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
