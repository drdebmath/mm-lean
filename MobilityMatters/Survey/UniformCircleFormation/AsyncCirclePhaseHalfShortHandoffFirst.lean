module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortDepart

@[expose] public section

/-!
# The departure and the first effective Look after it

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.6, pp. 61–62 | `halfShort_handoff_first` | PROVED |

Departure `u` comes from `halfShort_depart`; `t2` is the first time at or after `u` at which some
robot looks while idle (`Nat.find` on the set made nonempty by `pc_look_after`).  Between `u` and
`t2` no effective Look happens, so `pc_other` keeps every pending path and moves each robot on its
pending segment: the other robots stay at their time-`t` positions with `pcPend = posAt`, and the
mover stays on the chord `[x, pcPend r t i]` off `x`.  Injectivity of `posAt` turns the position
equalities into the set equality `cfgAt r t2 = insert y ((cfgAt r t).erase x)`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- `y' ∈ [y, d]` and `q ∈ [y', d]` give `q ∈ [y, d]`. -/
theorem hf_seg_trans {y y' d q : P} (hy' : y' ∈ segment ℝ y d) (hq : q ∈ segment ℝ y' d) :
    q ∈ segment ℝ y d :=
  mem_segment_iff_wbtw.2 ((mem_segment_iff_wbtw.1 hy').trans_right (mem_segment_iff_wbtw.1 hq))

/-- `y' ∈ [y, d]` and `y ∈ [y', d]` force `y = y'`. -/
theorem hf_seg_back {y y' d : P} (hy' : y' ∈ segment ℝ y d) (hy : y ∈ segment ℝ y' d) :
    y = y' :=
  (wbtw_swap_left_iff ℝ d).1 ⟨mem_segment_iff_wbtw.1 hy', mem_segment_iff_wbtw.1 hy⟩

theorem halfShort_handoff_first {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    {t : ℕ} {v : P} {i : Fin n} {q : P} (hturn : HalfShortTurn r t v 2 i q) :
    ∃ u, t < u ∧
      (∀ s, t ≤ s → s < u → r.posAt s = r.posAt t) ∧
      ∃ t2, u ≤ t2 ∧
        (∃ j, r.ev t2 = .look j ∧ (r.state t2).phase j = .idle) ∧
        (∀ s, u ≤ s → s < t2 → ¬ ∃ j, r.ev s = .look j ∧ (r.state s).phase j = .idle) ∧
        (∀ j, j ≠ i → r.posAt t2 j = r.posAt t j) ∧
        (∀ j, j ≠ i → pcPend r t2 j = r.posAt t2 j) ∧
        pcPend r t2 i = pcPend r t i ∧
        r.posAt t2 i ∈ segment ℝ (r.posAt t i) (pcPend r t i) ∧
        r.posAt t2 i ≠ r.posAt t i ∧
        cfgAt r t2 = insert (r.posAt t2 i) ((cfgAt r t).erase (r.posAt t i)) := by
  classical
  obtain ⟨u, hu, hup, hoth, hseg, hne, hpi⟩ := halfShort_depart hn hT r hI hF hturn
  have hex : ∃ s, u ≤ s ∧ ∃ j, r.ev s = .look j ∧ (r.state s).phase j = .idle := by
    obtain ⟨L, hL, h1, h2⟩ := pc_look_after r hF i u
    exact ⟨L, hL, i, h1, h2⟩
  obtain ⟨t2, ⟨hut2, hlook⟩, hmin⟩ : ∃ t2, (u ≤ t2 ∧ ∃ j, r.ev t2 = .look j ∧
      (r.state t2).phase j = .idle) ∧ ∀ s, s < t2 → ¬ (u ≤ s ∧ ∃ j, r.ev s = .look j ∧
      (r.state s).phase j = .idle) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun s hs => Nat.find_min hex hs⟩
  have hno : ∀ s, u ≤ s → s < t2 → ¬ ∃ j, r.ev s = .look j ∧ (r.state s).phase j = .idle :=
    fun s h1 h2 h3 => hmin s h2 ⟨h1, h3⟩
  have inv : ∀ m, u + m ≤ t2 →
      (∀ j, j ≠ i → r.posAt (u + m) j = r.posAt t j ∧ pcPend r (u + m) j = r.posAt (u + m) j) ∧
      pcPend r (u + m) i = pcPend r t i ∧
      r.posAt (u + m) i ∈ segment ℝ (r.posAt u i) (pcPend r t i) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun j hj => hoth j hj, hpi, left_mem_segment ℝ _ _⟩
    | succ m ih =>
      intro hm
      obtain ⟨ih1, ih2, ih3⟩ := ih (by omega)
      have hno' := hno (u + m) (by omega) (by omega)
      have hk := fun (k : Fin n) => pc_other r (u + m) k (fun h => hno' ⟨k, h⟩)
      rw [show u + (m + 1) = u + m + 1 by omega]
      refine ⟨fun j hj => ?_, (hk i).1.trans ih2, ?_⟩
      · obtain ⟨h1, h2⟩ := hk j
        rw [(ih1 j hj).2, segment_same, Set.mem_singleton_iff] at h2
        exact ⟨h2.trans (ih1 j hj).1, h1.trans ((ih1 j hj).2.trans h2.symm)⟩
      · have h := (hk i).2
        rw [ih2] at h
        exact hf_seg_trans ih3 h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hut2
  obtain ⟨I1, I2, I3⟩ := inv d le_rfl
  have hcfg : cfgAt r (u + d) = insert (r.posAt (u + d) i) ((cfgAt r t).erase (r.posAt t i)) := by
    ext z
    simp only [cfgAt, Finset.mem_insert, Finset.mem_erase, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : j = i
      · exact Or.inl (by rw [hj])
      · refine Or.inr ⟨?_, j, (I1 j hj).1.symm⟩
        rw [(I1 j hj).1]
        intro h
        exact hj (hI t h)
    · rintro (rfl | ⟨hz, j, rfl⟩)
      · exact ⟨i, rfl⟩
      · have hj : j ≠ i := by
          rintro rfl
          exact hz rfl
        exact ⟨j, (I1 j hj).1⟩
  refine ⟨u, hu, hup, u + d, by omega, hlook, hno, fun j hj => (I1 j hj).1,
    fun j hj => (I1 j hj).2, I2, hf_seg_trans hseg I3, ?_, hcfg⟩
  intro h
  rw [h] at I3
  exact hne (hf_seg_back hseg I3).symm

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
