module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHDests

@[expose] public section

/-!
# Algorithm `A_H`: Task T7 is dead code (13 Nov 2026, session 5)

Task T7 of [Cicerone2025Gathering] §5.2 is the branch of `coreBig` taken when `L1 = ∅`, the
bounding sub-cube `Q_b` is not full, and no robot on the `S`-side of a cut of `L0` has an empty
neighbour across it.  **That branch is never taken** (`T6_of_not_L1`): if `L1 = ∅`, every free
coordinate splits the occupied nodes evenly, so `L0` holds every cut, and the T6 condition can
fail only if the occupied set is closed under every free flip, i.e. it is all of `Q_b`
(`card_ge_of_closed`).  So the proof of `A_H` never needs a lemma about T7 (the source's
Lemma 10), and `coreBig_of_not_L1` gives the moves when `L1 = ∅`: T6 or T8.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

open MobilityMatters.Assemble.ObliviousGraphGathering

variable {d : ℕ}

/-! ## Counting on the two sides of a cut -/

theorem oS_add_oD (S : Finset (W d)) (pr : Fin d × Bool) : oS S pr + oD S pr = S.card :=
  Finset.card_filter_add_card_filter_not _

theorem oS_eq_oD_not (S : Finset (W d)) (i : Fin d) (s : Bool) : oS S (i, s) = oD S (i, !s) := by
  unfold oS oD
  congr 1
  apply Finset.filter_congr
  intro v _
  cases v i <;> cases s <;> simp

theorem oD_le_mx {S : Finset (W d)} {pr : Fin d × Bool} (h : pr ∈ pairs S) : oD S pr ≤ mx S :=
  Finset.le_sup (f := oD S) h

theorem mem_pairs {S : Finset (W d)} {i : Fin d} {s : Bool} : (i, s) ∈ pairs S ↔ i ∈ free S := by
  simp [pairs]

/-- **If `L1 = ∅`, every cut of a free coordinate is in `L0`.** -/
theorem mem_L0_of_not_L1 {S : Finset (W d)} (hL1 : ¬ (L1 S).Nonempty) (hb : (free S).Nonempty)
    {i : Fin d} (hi : i ∈ free S) (s : Bool) : (i, s) ∈ L0 S := by
  have hpne : (pairs S).Nonempty := by
    obtain ⟨j, hj⟩ := hb; exact ⟨(j, true), mem_pairs.2 hj⟩
  obtain ⟨pr0, hpr0, hmx⟩ := Finset.exists_mem_eq_sup (pairs S) hpne (oD S)
  have hL0 : pr0 ∈ L0 S := Finset.mem_filter.2 ⟨hpr0, hmx.symm⟩
  have hle : oD S pr0 ≤ oS S pr0 := by
    by_contra hlt
    exact hL1 ⟨pr0, Finset.mem_filter.2 ⟨hL0, by omega⟩⟩
  obtain ⟨i0, s0⟩ := pr0
  have h1 := oS_add_oD S (i0, s0)
  have h2 : oS S (i0, s0) ≤ mx S := by
    rw [oS_eq_oD_not]; exact oD_le_mx (mem_pairs.2 (mem_pairs.1 hpr0))
  have hc : S.card = 2 * mx S := by unfold mx at *; omega
  have h3 := oS_add_oD S (i, s)
  have h4 : oD S (i, s) ≤ mx S := oD_le_mx (mem_pairs.2 hi)
  have h5 : oS S (i, s) ≤ mx S := by rw [oS_eq_oD_not]; exact oD_le_mx (mem_pairs.2 hi)
  exact Finset.mem_filter.2 ⟨mem_pairs.2 hi, by omega⟩

/-! ## A set closed under the free flips fills `Q_b` -/

/-- `v` with the coordinates of `A` flipped. -/
def flipAll (v : W d) (A : Finset (Fin d)) : W d := fun i => xor (v i) (decide (i ∈ A))

theorem flipAll_insert (v : W d) {A : Finset (Fin d)} {a : Fin d} (ha : a ∉ A) :
    flipAll v (insert a A) = flip (flipAll v A) a := by
  funext i
  by_cases hia : i = a
  · subst hia; rw [flip_apply_self]; simp [flipAll, ha]
  · rw [flip_apply_ne _ hia]; simp [flipAll, hia]

theorem flipAll_injective (v : W d) : Function.Injective (flipAll v) := by
  intro A B h
  ext i
  have := congrFun h i
  simp only [flipAll] at this
  cases hv : v i <;> rw [hv] at this <;> simpa using this

theorem flipAll_mem {S : Finset (W d)} (hcl : ∀ i ∈ free S, ∀ v ∈ S, flip v i ∈ S) {v : W d}
    (hv : v ∈ S) {A : Finset (Fin d)} (hA : A ⊆ free S) : flipAll v A ∈ S := by
  induction A using Finset.induction_on with
  | empty => convert hv; funext i; simp [flipAll]
  | insert a A ha ih =>
    rw [flipAll_insert v ha]
    exact hcl a (hA (Finset.mem_insert_self _ _)) _ (ih ((Finset.subset_insert _ _).trans hA))

/-- **A nonempty set closed under the flips of its free coordinates has `2^b` nodes.** -/
theorem card_ge_of_closed {S : Finset (W d)} (hne : S.Nonempty)
    (hcl : ∀ i ∈ free S, ∀ v ∈ S, flip v i ∈ S) : 2 ^ (free S).card ≤ S.card := by
  obtain ⟨v, hv⟩ := hne
  rw [← Finset.card_powerset]
  exact Finset.card_le_card_of_injOn (flipAll v)
    (fun A hA => flipAll_mem hcl hv (Finset.mem_powerset.1 hA))
    (fun A _ B _ h => flipAll_injective v h)

/-! ## T7 is never taken -/

/-- **The T6 condition holds whenever `L1 = ∅` and `Q_b` is not full** (so T7 is dead). -/
theorem T6_of_not_L1 {S : Finset (W d)} (hne : S.Nonempty) (hL1 : ¬ (L1 S).Nonempty)
    (hc : S.card < 2 ^ (free S).card) :
    ∃ pr ∈ L0 S, ∃ v ∈ S, v pr.1 = pr.2 ∧ flip v pr.1 ∉ S := by
  have hb : (free S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he, Finset.card_empty, pow_zero] at hc
    have := Finset.card_pos.2 hne
    omega
  by_contra hno
  push Not at hno
  have hcl : ∀ i ∈ free S, ∀ v ∈ S, flip v i ∈ S := fun i hi v hv =>
    hno (i, v i) (mem_L0_of_not_L1 hL1 hb hi _) v hv rfl
  have := card_ge_of_closed hne hcl
  omega

/-- **The moves of Tasks T2–T8 when `L1 = ∅`**: T6 if `Q_b` is not full, T8 otherwise; the
T7 branch never applies. -/
theorem coreBig_of_not_L1 {S : Finset (W d)} (hne : S.Nonempty) (hL1 : ¬ (L1 S).Nonempty)
    (p : W d) :
    coreBig S p = if S.card < 2 ^ (free S).card then
        Finset.univ.filter (fun i => ∃ s, (i, s) ∈ L0 S ∧ p i = s ∧ flip p i ∉ S)
      else Finset.univ.filter (fun k => flip p k ∉ S) := by
  unfold coreBig
  simp only [hL1, ↓reduceIte]
  split_ifs with h1 h2
  · rfl
  · exact absurd (T6_of_not_L1 hne hL1 h1) h2
  · rfl

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
