module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHRun
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHDescentT3
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHDescentT4

@[expose] public section

/-!
# Algorithm `A_H`: Tasks T3/T4 (`|L2| ≥ 2`) end within `O(1)` epochs

Source: [Cicerone2025Gathering] §5.2 Tasks T3, T4, Lemmas 4 and 5 (H1: T3 leads to T2–T5, T4 to
T2, T4, T5; H2: finitely many moves) and the proof of Theorem 4 p.18-19 ("each of the tasks T2,
T3, T4, T6, T7, T8 cannot require more than O(1) epochs before either reducing b or entering"
T5). Subtask of #1189 (`HypercubeAHDescent.descent_nonfull`).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 4, 5 and the epoch count of Thm 4 | `descent_T34` | PROVED (`C = C3 + C4`, from `descent_T3` #1319 and `descent_T4` #1320, both proved) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

/-- **T3/T4 end within `C` epochs**: from `b ≥ 4`, `Q_b` not full, `L1 ≠ ∅` and `|L2| ≥ 2`,
within `C k` rounds `b` drops, or `b` is unchanged, `Q_b` not full, `L1 ≠ ∅` and `|L2| ≤ 1`
(Task T2 or T5). -/
theorem descent_T34 : ∃ C : ℕ, ∀ {d k : ℕ} (σ : Equiv.Perm (Fin k)) (hk : 0 < k)
    (pos : ℕ → Fin k → W d), IsRun pos (rrAct σ hk) → ∀ t : ℕ,
    4 ≤ (free (occ (pos t))).card → (occ (pos t)).card < 2 ^ (free (occ (pos t))).card →
    (L1 (occ (pos t))).Nonempty → 2 ≤ (L2 (occ (pos t))).card →
    ∃ s, s ≤ C * k ∧ ((free (occ (pos (t + s)))).card < (free (occ (pos t))).card ∨
      ((free (occ (pos (t + s)))).card = (free (occ (pos t))).card ∧
        (occ (pos (t + s))).card < 2 ^ (free (occ (pos (t + s)))).card ∧
        (L1 (occ (pos (t + s)))).Nonempty ∧ (L2 (occ (pos (t + s)))).card ≤ 1)) := by
  obtain ⟨C3, h3⟩ := descent_T3
  obtain ⟨C4, h4⟩ := descent_T4
  refine ⟨C3 + C4, ?_⟩
  intro d k σ hk pos hrun t hb hc hL1 hL2
  have hle : C4 * k ≤ (C3 + C4) * k := Nat.mul_le_mul_right _ (by omega)
  by_cases hL3 : (L3 (occ (pos t))).Nonempty
  · obtain ⟨s1, hs1, h1⟩ := h3 σ hk pos hrun t hb hc hL1 hL2 hL3
    rcases h1 with hdrop | ⟨hbeq, hc1, hL11, hL21 | ⟨hL21, hL31⟩⟩
    · exact ⟨s1, le_trans hs1 (Nat.mul_le_mul_right _ (by omega)), Or.inl hdrop⟩
    · exact ⟨s1, le_trans hs1 (Nat.mul_le_mul_right _ (by omega)),
        Or.inr ⟨hbeq, hc1, hL11, hL21⟩⟩
    · obtain ⟨s2, hs2, h2⟩ := h4 σ hk pos hrun (t + s1) (by omega) hc1 hL11 hL21 hL31
      refine ⟨s1 + s2, ?_, ?_⟩
      · have : (C3 + C4) * k = C3 * k + C4 * k := Nat.add_mul _ _ _
        omega
      · rw [← Nat.add_assoc]
        rcases h2 with hdrop | ⟨hbeq2, hc2, hL12, hL22⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, hc2, hL12, hL22⟩
  · have hL3' : L3 (occ (pos t)) = ∅ := Finset.not_nonempty_iff_eq_empty.1 hL3
    obtain ⟨s, hs, h⟩ := h4 σ hk pos hrun t hb hc hL1 hL2 hL3'
    exact ⟨s, le_trans hs hle, h⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
