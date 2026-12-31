module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHRun
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHBigEquiv

@[expose] public section

/-!
# Shared helper: a Task T4 move of `A_H` lands on an occupied node

Source: [Cicerone2025Gathering] §5.2 Task T4, Lemma 5, proof of Thm 4 pp.18-19.  One proof
(cleanup task #5094), shared by `HypercubeAHDescentT4.t4_lands` and
`HypercubeAHT4Stretch.st4_lands`, which were identical copies; both names are kept as one-line
applications of this lemma.  No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| (helper) T4 moves land on occupied nodes (`L3 = ∅`) | `Shared.t4_lands` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH.Shared

/-- **A T4 move lands on an occupied node.**  Let `S` be the occupied set with `b = |free S| ≥ 4`
(`h4`), `L1 S` nonempty, `|L2 S| ≥ 2` and `L3 S = ∅`, i.e. Task T4 of [Cicerone2025Gathering] §5.2.
If the robot at `p ∈ S` ends its activation at `q ∈ ahNext S p`, then either it stayed (`q = p`),
or it crossed a cut `(i, s) ∈ L2 S` from its `S`-side (`p i = s`), so `q = flip p i`, and `q` is
already occupied (`q ∈ S`).

Proof: by `h4` and `ahFlips_eq_coreBig` the moves are those of `coreBig`; `hL1`, `hL2`
(nonempty, `≠ 1`) and `hL3` select its T4 branch, which gives the cut `(i, s)`.  If `flip p i ∉ S`,
the cut `(i, s)` would lie in `L3 S`, contradicting `L3 S = ∅`. -/
theorem t4_lands {d : ℕ} {S : Finset (W d)} {p q : W d} (h4 : 4 ≤ (free S).card)
    (hL1 : (L1 S).Nonempty) (hL2 : 2 ≤ (L2 S).card)
    (hL3 : L3 S = ∅) (hp : p ∈ S) (hq : q ∈ ahNext S p) :
    q = p ∨ ∃ i s, (i, s) ∈ L2 S ∧ p i = s ∧ q = flip p i ∧ q ∈ S := by
  rcases mem_ahNext hq with ⟨-, rfl⟩ | ⟨i, hi, rfl⟩
  · exact Or.inl rfl
  · right
    rw [ahFlips_eq_coreBig h4] at hi
    have hL2n : (L2 S).Nonempty := Finset.card_pos.1 (by omega)
    have hL3n : ¬ (L3 S).Nonempty := by rw [hL3]; exact Finset.not_nonempty_empty
    have hne1 : (L2 S).card ≠ 1 := by omega
    simp only [coreBig, hL1, hL2n, hne1, hL3n, ite_true, ite_false, Finset.mem_filter,
      Finset.mem_univ, true_and] at hi
    obtain ⟨s, hs, hps, -⟩ := hi
    refine ⟨i, s, hs, hps, rfl, ?_⟩
    by_contra hn
    have : (i, s) ∈ L3 S := by
      simp only [L3, Finset.mem_filter]
      exact ⟨hs, p, hp, hps, hn⟩
    rw [hL3] at this
    exact Finset.notMem_empty _ this

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH.Shared
