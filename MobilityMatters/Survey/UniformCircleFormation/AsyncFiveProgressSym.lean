module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymTransport
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymLocked
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymUnlocked
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymFinish
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymBiWalk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymFinal
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerOk

@[expose] public section

/-!
# Uniform circle formation in ASYNC, five robots: symmetric progress

Source: [Flocchini2017Uniform] (arXiv version), Theorem 5.4.3 (pp. 73-75). Subtask of #731.

| Source | Lean statement | Status |
| --- | --- | --- |
| Thm 5.4.3, symmetric case | `five_chain_sym` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Theorem 5.4.3, symmetric case (pp. 74-75): no chain of frozen Valid configurations of the
five-robot algorithm contains a set with an axis of symmetry. -/
theorem five_chain_sym (S : ℕ → Finset P)
    (h : ∀ i, ValidChainLink fiveWalker fiveFinish 5 (S i) (S (i + 1))) (s : ℕ)
    (hs : HasAxis (S s)) : False := by
  obtain ⟨v, hv⟩ := hs
  have axis_at (i : ℕ) : IsAxis (S (s + i)) v := by
    induction i with
    | zero => simpa using hv
    | succ i ih => exact (five_link_sym_transport (h (s + i)) ih).1
  have ends_after_special (i : ℕ) (ha : IsAxis (S i) v) (hb : FiveBiWalkerCase (S i)) :
      False := by
    obtain ⟨ha₁, ht₁, hf₁⟩ := five_link_sym_transport (h i) ha
    obtain ⟨hpair, hsat⟩ := five_link_sym_bi_walker (h i) ha ha₁ ht₁ hf₁ hb
    obtain ⟨ha₂, ht₂, hf₂⟩ := five_link_sym_transport (h (i + 1)) ha₁
    have hclass := (five_link_sym_finish_antipodes (h (i + 1)) ha₁ ha₂ ht₂ hf₂ hpair hsat).2
    obtain ⟨hn, hval, hon, hw, -⟩ := h ((i + 1) + 1)
    have hwait : IsWaiting (S ((i + 1) + 1)) := by
      refine ⟨fun x hx hlt => ?_, fun x hx => ?_⟩
      · have hd : dist x (center (S ((i + 1) + 1))) = radius (S ((i + 1) + 1)) := hon x hx
        unfold InInt3 at hlt
        linarith [ft_radius_pos hval]
      · exact False.elim ((fc_int_mem hx).2 (hon x (fc_int_mem hx).1))
    rw [fiveWalker_none _ hn hval hwait hclass] at hw
    exact Finset.not_nonempty_empty hw
  let count (T : Finset P) := (T.filter (Satisfied T)).card
  let rank (i : ℕ) := 5 - count (S (s + i))
  have attained : ∃ k, ∃ i, rank i = k := ⟨rank 0, 0, rfl⟩
  obtain ⟨i, hi⟩ := Nat.find_spec attained
  let m := s + i
  have ha : IsAxis (S m) v := axis_at i
  obtain ⟨hb, ht, hfix⟩ := five_link_sym_transport (h m) ha
  let M := (S m \ fiveWalker (S m)) ∪ (fiveWalker (S m)).image (antiFoot (S m))
  by_cases hguard : FiveBiFinishCase (extPts M ∪ principalReloc M) (principalReloc M)
  · exact ends_after_special (m + 1) hb
      (five_link_sym_finish_override (h m) ha hb ht hfix hguard)
  · have hu : ¬ IsLocked (S m) := fun hl => hguard (five_link_sym_locked_guard (h m) ha hl)
    have hlt : count (S m) < count (S (m + 1)) :=
      five_link_sym_unlocked_gain (h m) ha hb ht hfix hu hguard
    have hle : count (S (m + 1)) ≤ 5 := by
      calc
        count (S (m + 1)) ≤ (S (m + 1)).card := Finset.card_filter_le _ _
        _ = 5 := (h (m + 1)).1
    have hrank : rank (i + 1) < rank i := by
      change 5 - count (S (m + 1)) < 5 - count (S m)
      omega
    have hmin := Nat.find_min' attained (show ∃ j, rank j = rank (i + 1) from ⟨i + 1, rfl⟩)
    omega

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
