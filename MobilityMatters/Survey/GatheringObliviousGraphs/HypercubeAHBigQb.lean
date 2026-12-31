module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHNoT7

@[expose] public section

/-!
# Algorithm `A_H`: Tasks T2–T7 move inside the bounding sub-cube (13 Nov 2026, session 5)

When `b ≥ 4` and `Q_b` is not full (so Task T8 does not apply), every move of `A_H` flips a free
coordinate (`free_of_mem_coreBig`, `free_of_mem_ahFlips_big`), so the robot stays in `Q_b` and
the bounding sub-cube can only shrink (`free_step_subset_big`): **`b` never increases except by
Task T8**.  (Task T8 itself is reached again during runs: a T2 crossing onto a full `D`-side
empties the `S`-side and leaves a full `Q_{b-1}`; see the report, session 5.)
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

open MobilityMatters.Assemble.ObliviousGraphGathering

variable {d : ℕ}

theorem mem_free_of_flip {T : Finset (W d)} {u : W d} {k : Fin d} (hu : u ∈ T)
    (hv : flip u k ∈ T) : k ∈ free T := by
  simp only [free, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨u, hu, flip u k, hv, by rw [flip_apply_self]; cases u k <;> simp⟩

theorem mem_free_of_inQb {T : Finset (W d)} {q : W d} {k : Fin d} (hq : q ∈ T)
    (h : inQb T (flip q k)) : k ∈ free T := by
  by_contra hk
  have := h k hk q hq
  rw [flip_apply_self] at this
  cases hqk : q k <;> rw [hqk] at this <;> simp at this

theorem L2_sub_pairs {T : Finset (W d)} {pr : Fin d × Bool} (h : pr ∈ L2 T) : pr ∈ pairs T :=
  (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).1).1

theorem L1_sub_pairs {T : Finset (W d)} {pr : Fin d × Bool} (h : pr ∈ L1 T) : pr ∈ pairs T :=
  (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).1

/-- **The moves of T2–T7 flip a free coordinate.** -/
theorem free_of_mem_coreBig {T : Finset (W d)} {q : W d} {k : Fin d} (hq : q ∈ T)
    (hc : T.card < 2 ^ (free T).card) (hk : k ∈ coreBig T q) : k ∈ free T := by
  unfold coreBig at hk
  split_ifs at hk
  all_goals simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  · obtain ⟨s, hs, -⟩ := hk; exact mem_pairs.1 (L2_sub_pairs hs)
  · obtain ⟨s, hs, -⟩ := hk
    exact mem_pairs.1 (L2_sub_pairs (Finset.mem_filter.1 hs).1)
  · obtain ⟨s, hs, -⟩ := hk; exact mem_pairs.1 (L2_sub_pairs hs)
  · obtain ⟨s, ⟨hs, -⟩, -⟩ := hk; exact mem_pairs.1 (L1_sub_pairs hs)
  · obtain ⟨i, s, -, -, hin, -⟩ := hk; exact mem_free_of_inQb hq hin
  · obtain ⟨i, s, -, w, -, rfl, v₂, hv₂, -, -, hfl⟩ := hk
    exact mem_free_of_flip hq (hfl ▸ hv₂)
  · obtain ⟨s, hs, -⟩ := hk; exact mem_pairs.1 (Finset.mem_filter.1 hs).1
  · obtain ⟨i, s, -, -, hin, -⟩ := hk; exact mem_free_of_inQb hq hin

/-- **For `b ≥ 4` and `Q_b` not full, every move of `A_H` flips a free coordinate.** -/
theorem free_of_mem_ahFlips_big {S : Finset (W d)} (h4 : ¬ (free S).card ≤ 3) {p : W d}
    (hp : p ∈ S) (hc : S.card < 2 ^ (free S).card) {j : Fin d} (hj : j ∈ ahFlips S p) :
    j ∈ free S := by
  obtain ⟨g, hg⟩ := (mem_ahFlips_big h4 p j).1 hj
  have hq : act g p ∈ actSet g S := (act_mem_actSet g S p).2 hp
  have hc' : (actSet g S).card < 2 ^ (free (actSet g S)).card := by
    rw [card_actSet, card_free_actSet]; exact hc
  have := free_of_mem_coreBig hq hc' hg
  rw [free_actSet] at this
  obtain ⟨i, hi, e⟩ := Finset.mem_image.1 this
  rwa [← g.perm.injective e]

/-- **The bounding sub-cube can only shrink** under a move that flips a free coordinate. -/
theorem free_step_subset_big {S S' : Finset (W d)} {p : W d} {j : Fin d} (hp : p ∈ S)
    (hj : j ∈ free S) (hS' : S' = insert (flip p j) S ∨ S' = insert (flip p j) (S.erase p)) :
    free S' ⊆ free S := by
  have hagree : ∀ x ∈ S', ∀ i, i ∉ free S → x i = p i := by
    intro x hx i hi
    have hxS : x = flip p j ∨ x ∈ S := by
      rcases hS' with rfl | rfl
      · exact Finset.mem_insert.1 hx
      · rcases Finset.mem_insert.1 hx with e | e
        · exact Or.inl e
        · exact Or.inr (Finset.mem_erase.1 e).2
    rcases hxS with rfl | hxS
    · exact flip_apply_ne _ (fun e => hi (e ▸ hj))
    · by_contra hne
      exact hi (by simp only [free, Finset.mem_filter, Finset.mem_univ, true_and]
                   exact ⟨x, hxS, p, hp, hne⟩)
  intro i hi
  by_contra hiS
  simp only [free, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  obtain ⟨u, hu, v, hv, huv⟩ := hi
  exact huv (by rw [hagree u hu i hiS, hagree v hv i hiS])

/-- **One move with `b ≥ 4` and `Q_b` not full never raises `b`.** -/
theorem card_free_step_big {S S' : Finset (W d)} (h4 : ¬ (free S).card ≤ 3) {p q : W d}
    (hp : p ∈ S) (hc : S.card < 2 ^ (free S).card) (hq : q ∈ ahNext S p)
    (hS' : S' = insert q S ∨ S' = insert q (S.erase p)) : (free S').card ≤ (free S).card := by
  rcases mem_ahNext hq with ⟨-, rfl⟩ | ⟨j, hj, rfl⟩
  · have : S' = S := by
      rcases hS' with rfl | rfl
      · exact Finset.insert_eq_of_mem hp
      · exact Finset.insert_erase hp
    rw [this]
  · exact Finset.card_le_card
      (free_step_subset_big hp (free_of_mem_ahFlips_big h4 hp hc hj) hS')

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
