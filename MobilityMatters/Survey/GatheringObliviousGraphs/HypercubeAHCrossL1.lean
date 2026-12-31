module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHBigQb

@[expose] public section

/-!
# Algorithm `A_H`: a crossed cut of `L1` stays in `L1` (13 Nov 2026, session 6)

Claim (C) of session 5 (tested by `search/hypercube-ah/lemma3.py`, no failure): if a robot on the
`S`-side of a cut `c = (i, s) ∈ L1 S` crosses it (`p ↦ flip p i`) and the bounding sub-cube is
unchanged, then `c ∈ L1 S'` (**`crossed_L1_stays`**).  The `D`-side of `c` gains a node exactly
when the destination is new, no other cut's `D`-side gains more, and the `S`-side of `c` does not
grow.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

open MobilityMatters.Assemble.ObliviousGraphGathering

variable {d : ℕ}

theorem crossed_L1_stays {S S' : Finset (W d)} {i : Fin d} {s : Bool} (hc : (i, s) ∈ L1 S)
    {p : W d} (_hp : p ∈ S) (hps : p i = s)
    (hS' : S' = insert (flip p i) S ∨ S' = insert (flip p i) (S.erase p))
    (hfree : free S' = free S) : (i, s) ∈ L1 S' := by
  set q := flip p i with hqdef
  have hqi : q i ≠ s := by rw [hqdef, flip_apply_self, ← hps]; cases p i <;> simp
  have hpairs : pairs S' = pairs S := by unfold pairs; rw [hfree]
  have hL0 := (Finset.mem_filter.1 hc).1
  have hlt := (Finset.mem_filter.1 hc).2
  have hcp : (i, s) ∈ pairs S := (Finset.mem_filter.1 hL0).1
  have hmx : oD S (i, s) = mx S := (Finset.mem_filter.1 hL0).2
  -- `S'` lies in `insert q S`
  have hsub : S' ⊆ insert q S := by
    rcases hS' with rfl | rfl
    · exact le_rfl
    · exact Finset.insert_subset_insert _ (Finset.erase_subset _ _)
  -- the `D`-side of the cut only gains
  have hDsub : S.filter (fun v => v i ≠ s) ⊆ S'.filter (fun v => v i ≠ s) := by
    intro v hv
    obtain ⟨hvS, hvi⟩ := Finset.mem_filter.1 hv
    have hvp : v ≠ p := fun e => hvi (by rw [e, hps])
    refine Finset.mem_filter.2 ⟨?_, hvi⟩
    rcases hS' with rfl | rfl
    · exact Finset.mem_insert_of_mem hvS
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hvp, hvS⟩)
  have hqD : q ∈ S'.filter (fun v => v i ≠ s) :=
    Finset.mem_filter.2 ⟨by rcases hS' with rfl | rfl <;> simp, hqi⟩
  -- the `S`-side does not grow
  have hSsub : S'.filter (fun v => v i = s) ⊆ S.filter (fun v => v i = s) := by
    intro v hv
    obtain ⟨hvS', hvi⟩ := Finset.mem_filter.1 hv
    rcases Finset.mem_insert.1 (hsub hvS') with e | e
    · exact absurd (e ▸ hvi) hqi
    · exact Finset.mem_filter.2 ⟨e, hvi⟩
  have hoS : oS S' (i, s) ≤ oS S (i, s) := Finset.card_le_card hSsub
  -- every cut's `D`-side gains at most what the cut `c` gains
  have hgain : ∀ pr ∈ pairs S', oD S' pr ≤ oD S' (i, s) := by
    intro pr hpr
    rw [hpairs] at hpr
    have hle := oD_le_mx hpr
    by_cases hqS : q ∈ S
    · have h1 : oD S' pr ≤ oD S pr := by
        apply Finset.card_le_card
        intro v hv
        obtain ⟨hvS', hvi⟩ := Finset.mem_filter.1 hv
        exact Finset.mem_filter.2 ⟨Finset.insert_eq_of_mem hqS ▸ hsub hvS', hvi⟩
      have h2 : oD S (i, s) ≤ oD S' (i, s) := Finset.card_le_card hDsub
      omega
    · have h1 : oD S' pr ≤ oD S pr + 1 := by
        calc oD S' pr ≤ (insert q (S.filter (fun v => v pr.1 ≠ pr.2))).card := by
              apply Finset.card_le_card
              intro v hv
              obtain ⟨hvS', hvi⟩ := Finset.mem_filter.1 hv
              rcases Finset.mem_insert.1 (hsub hvS') with e | e
              · exact Finset.mem_insert.2 (Or.inl e)
              · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨e, hvi⟩)
          _ ≤ oD S pr + 1 := Finset.card_insert_le _ _
      have h2 : oD S (i, s) + 1 ≤ oD S' (i, s) := by
        have hnot : q ∉ S.filter (fun v => v i ≠ s) := fun h => hqS (Finset.mem_filter.1 h).1
        have := Finset.card_le_card (Finset.insert_subset hqD hDsub)
        rw [Finset.card_insert_of_notMem hnot] at this
        exact this
      unfold oD at h2 h1 hle hmx ⊢
      omega
  have hcp' : (i, s) ∈ pairs S' := by rw [hpairs]; exact hcp
  have hmx' : mx S' = oD S' (i, s) :=
    le_antisymm (Finset.sup_le hgain) (Finset.le_sup (f := oD S') hcp')
  have hDle : oD S (i, s) ≤ oD S' (i, s) := Finset.card_le_card hDsub
  refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hcp', hmx'.symm⟩, ?_⟩
  omega

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
