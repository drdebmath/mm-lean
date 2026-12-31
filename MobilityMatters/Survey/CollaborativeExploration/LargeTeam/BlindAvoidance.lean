module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Hard trees: count and avoid long blind runs. [Dereniowski2015Fast] Thm 4.1 (ii), pp. 47–48. -/

namespace MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree

/-- Avoid every length-L interval of prefix-constrained events. -/
theorem exists_avoid_blind_intervals {α : Type*} [Fintype α] {D Δ T L : ℕ}
    (hΔ : 1 ≤ Δ) (bad : (ℕ → Fin Δ) → ℕ → α → ℕ → Prop)
    (hunique : ∀ q q' j a t, 1 ≤ j → j < D → (∀ l < j, q l = q' l) →
      bad q j a t → bad q' j a t → q j = q' j)
    (hmass : D * Fintype.card α * (T + 1) ^ L < Δ ^ L) :
    ∃ q : ℕ → Fin Δ, ∀ j, j + L < D → ∀ a : α, ∀ τ : Fin L → Fin (T + 1),
      ¬ (∀ l : Fin L, bad q (j + l.val + 1) a (τ l).val) := by
  classical
  let zero : Fin Δ := ⟨0, by omega⟩
  by_cases hLD : L ≤ D
  swap
  · exact ⟨fun _ => zero, fun j hj => by omega⟩
  let Word := Fin D → Fin Δ
  let Index := Fin D × α × (Fin L → Fin (T + 1))
  let extend (w : Word) (n : ℕ) : Fin Δ :=
    if hn : n < D then w ⟨n, hn⟩ else zero
  let event (i : Index) (w : Word) : Prop :=
    i.1.val + L < D ∧
      ∀ l : Fin L, bad (extend w) (i.1.val + l.val + 1) i.2.1 (i.2.2 l).val
  let family (i : Index) : Finset Word := Finset.univ.filter (event i)
  have hfamily (i : Index) : (family i).card ≤ Δ ^ (D - L) := by
    by_cases hi : i.1.val + L < D
    swap
    · simp [family, event, hi]
    -- Skip the constrained interval when selecting the free coordinates.
    let outside (k : Fin (D - L)) : Fin D :=
      ⟨if k.val ≤ i.1.val then k.val else k.val + L, by split <;> omega⟩
    let restrict (w : ↥(family i)) (k : Fin (D - L)) : Fin Δ := w.val (outside k)
    have hinj : Function.Injective restrict := by
      intro w w' heq
      have hw : event i w.val := (Finset.mem_filter.mp w.property).2
      have hw' : event i w'.val := (Finset.mem_filter.mp w'.property).2
      have hagree (n : ℕ) : n < D → extend w.val n = extend w'.val n := by
        induction n using Nat.strong_induction_on with
        | h n ih =>
          intro hn
          by_cases hinterval : i.1.val < n ∧ n ≤ i.1.val + L
          · let l : Fin L := ⟨n - (i.1.val + 1), by omega⟩
            have he : i.1.val + l.val + 1 = n := by dsimp [l]; omega
            have hwbad := hw.2 l
            have hw'bad := hw'.2 l
            rw [he] at hwbad hw'bad
            exact hunique (extend w.val) (extend w'.val) n i.2.1 (i.2.2 l).val
              (by omega) hn (fun m hm => ih m hm (by omega)) hwbad hw'bad
          · have hfree : ∃ k : Fin (D - L), outside k = ⟨n, hn⟩ := by
              by_cases hleft : n ≤ i.1.val
              · refine ⟨⟨n, by omega⟩, Fin.ext ?_⟩
                simp [outside, hleft]
              · have hright : i.1.val < n - L := by omega
                refine ⟨⟨n - L, by omega⟩, Fin.ext ?_⟩
                simp [outside, not_le.mpr hright, Nat.sub_add_cancel (show L ≤ n by omega)]
            obtain ⟨k, hk⟩ := hfree
            have h := congrFun heq k
            change w.val (outside k) = w'.val (outside k) at h
            rw [hk] at h
            simpa [extend, hn] using h
      apply Subtype.ext
      funext k
      simpa [extend, k.isLt] using hagree k.val k.isLt
    simpa [Fintype.card_coe, Fintype.card_fun] using
      Fintype.card_le_of_injective restrict hinj
  let allBad : Finset Word := Finset.univ.biUnion family
  have htotal : allBad.card ≤ (D * Fintype.card α * (T + 1) ^ L) * Δ ^ (D - L) := by
    calc
      allBad.card ≤ ∑ i : Index, (family i).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Index, Δ ^ (D - L) := Finset.sum_le_sum fun i _ => hfamily i
      _ = _ := by simp [Index, Fintype.card_fun, mul_assoc]
  have hstrict : (D * Fintype.card α * (T + 1) ^ L) * Δ ^ (D - L) < Δ ^ D := by
    calc
      _ < Δ ^ L * Δ ^ (D - L) :=
        mul_lt_mul_of_pos_right hmass (pow_pos (by omega) _)
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hLD]
  have hcard : allBad.card < (Finset.univ : Finset Word).card := by
    simpa [Word, Fintype.card_fun] using lt_of_le_of_lt htotal hstrict
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨extend w, fun j hj a τ hbad => hw ?_⟩
  let i : Index := (⟨j, by omega⟩, a, τ)
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hj, hbad⟩⟩

end MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree
