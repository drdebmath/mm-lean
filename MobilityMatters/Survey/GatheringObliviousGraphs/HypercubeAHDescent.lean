module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHRun
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHDescentT6
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHDescentT34
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHDescentT2
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHDescentT5

@[expose] public section

/-!
# Algorithm `A_H`: at a fixed `b ≥ 4` with `Q_b` not full, `b` drops within `O(1)` epochs

Source: [Cicerone2025Gathering] §5.2 pp.9-18 (Tasks T2–T7, Lemmas 3–11, Table 1) and the proof of
Theorem 4 p.18 (a constant number of epochs per dimension of the bounding sub-cube `Q_b`).
Subtask of #1175 (`HypercubeAHPhaseB.phaseB_reaches_T1`), which assembles it with
`full_recovers` (`HypercubeAHFullRecover.lean`) through the potential `2 b + [Q_b full]`.

**`descent_nonfull`**: one constant `C` such that for every round-robin run of the corrected
`A_H` on every `Q_d` and every round `t` at which the bounding sub-cube has dimension
`b = |free S| ≥ 4` and is not full (`|S| < 2 ^ b`), some round `t + s` with `s ≤ C k` has a
smaller `b`.

**Proof (assembly, 25 Nov 2026).**  The phases of Table 1 at a fixed `b`, by the sets `L1`, `L2`:
T6 (`L1 = ∅`; T7 is never taken, `HypercubeAHNoT7`), T3/T4 (`|L2| ≥ 2`), T2 (`|L2| = 1`) and T5
(`L1 ≠ ∅`, `L2 = ∅`).  Each phase lemma (subtasks of #1189, one file each) gives, within a constant
number of epochs, a drop of `b` or the next phase with `b` unchanged and `Q_b` not full:
T6 → (`descent_T6`, one epoch) `L1 ≠ ∅`; T3/T4 → (`descent_T34`) T2 or T5; T2 → (`descent_T2`) T5;
T5 → (`descent_T5`) a drop.  So `C = 1 + C34 + C2 + C5`.  The phase order is the acyclic part of
Table 1; the source's cycles T2 → T5 → T2 are inside `descent_T5` (the cycle argument of Thm 4).

| Source | Lean name | Status |
| --- | --- | --- |
| §5.2 Lemmas 3–11, proof of Theorem 4 | `descent_nonfull` | PROVED (from the four phase lemmas below) |
| Lemma 9 (T6) | `descent_T6` (`HypercubeAHDescentT6.lean`) | PROVED (subtask #1264) |
| Lemmas 4, 5 (T3, T4) | `descent_T34` (`HypercubeAHDescentT34.lean`) | PROVED (subtask #1265) |
| Lemma 3 (T2) | `descent_T2` (`HypercubeAHDescentT2.lean`) | PROVED (subtask #1266) |
| Lemmas 6–8 and the cycle argument (T5) | `descent_T5` (`HypercubeAHDescentT5.lean`) | PROVED (subtask #1267) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

/-- A drop found `s₁` rounds later, with `b` unchanged at `t + s₁`, is a drop from `t`. -/
theorem descent_shift {d k : ℕ} {pos : ℕ → Fin k → W d} {t s₁ n : ℕ}
    (hb : (free (occ (pos (t + s₁)))).card = (free (occ (pos t))).card)
    (h : ∃ s, s ≤ n ∧ (free (occ (pos (t + s₁ + s)))).card < (free (occ (pos (t + s₁)))).card) :
    ∃ s, s ≤ s₁ + n ∧ (free (occ (pos (t + s)))).card < (free (occ (pos t))).card := by
  obtain ⟨s, hs, hlt⟩ := h
  refine ⟨s₁ + s, by omega, ?_⟩
  rw [← add_assoc, ← hb]
  exact hlt

/-- **At `b ≥ 4`, `Q_b` not full, `b` drops within `C` epochs.** -/
theorem descent_nonfull : ∃ C : ℕ, ∀ {d k : ℕ} (σ : Equiv.Perm (Fin k)) (hk : 0 < k)
    (pos : ℕ → Fin k → W d), IsRun pos (rrAct σ hk) → ∀ t : ℕ,
    4 ≤ (free (occ (pos t))).card → (occ (pos t)).card < 2 ^ (free (occ (pos t))).card →
    ∃ s, s ≤ C * k ∧ (free (occ (pos (t + s)))).card < (free (occ (pos t))).card := by
  obtain ⟨C34, h34⟩ := descent_T34
  obtain ⟨C2, h2⟩ := descent_T2
  obtain ⟨C5, h5⟩ := descent_T5
  refine ⟨1 + (C34 + (C2 + C5)), ?_⟩
  intro d k σ hk pos hrun t h4 hc
  -- T5: a drop within `C5` epochs
  have hT5 : ∀ u, 4 ≤ (free (occ (pos u))).card →
      (occ (pos u)).card < 2 ^ (free (occ (pos u))).card →
      (L1 (occ (pos u))).Nonempty → L2 (occ (pos u)) = ∅ →
      ∃ s, s ≤ C5 * k ∧ (free (occ (pos (u + s)))).card < (free (occ (pos u))).card :=
    fun u hu4 huc hL1 hL2 => h5 σ hk pos hrun u hu4 huc hL1 hL2
  -- T2: T5 within `C2` epochs, then a drop
  have hT2 : ∀ u, 4 ≤ (free (occ (pos u))).card →
      (occ (pos u)).card < 2 ^ (free (occ (pos u))).card →
      (L1 (occ (pos u))).Nonempty → (L2 (occ (pos u))).card = 1 →
      ∃ s, s ≤ (C2 + C5) * k ∧ (free (occ (pos (u + s)))).card < (free (occ (pos u))).card := by
    intro u hu4 huc hL1 hL2
    have e : (C2 + C5) * k = C2 * k + C5 * k := add_mul _ _ _
    obtain ⟨s₁, hs₁, h | ⟨hb, hc', hL1', hL2'⟩⟩ := h2 σ hk pos hrun u hu4 huc hL1 hL2
    · exact ⟨s₁, by omega, h⟩
    · obtain ⟨s, hs, hlt⟩ :=
        descent_shift hb (hT5 (u + s₁) (by omega) hc' hL1' hL2')
      exact ⟨s, by omega, hlt⟩
  -- `L1 ≠ ∅` and `|L2| ≤ 1`: T5 or T2
  have hT25 : ∀ u, 4 ≤ (free (occ (pos u))).card →
      (occ (pos u)).card < 2 ^ (free (occ (pos u))).card →
      (L1 (occ (pos u))).Nonempty → (L2 (occ (pos u))).card ≤ 1 →
      ∃ s, s ≤ (C2 + C5) * k ∧ (free (occ (pos (u + s)))).card < (free (occ (pos u))).card := by
    intro u hu4 huc hL1 hL2
    rcases Nat.lt_or_ge (L2 (occ (pos u))).card 1 with h0 | h1
    · have he : L2 (occ (pos u)) = ∅ := Finset.card_eq_zero.1 (by omega)
      obtain ⟨s, hs, hlt⟩ := hT5 u hu4 huc hL1 he
      have e : (C2 + C5) * k = C2 * k + C5 * k := add_mul _ _ _
      exact ⟨s, by omega, hlt⟩
    · exact hT2 u hu4 huc hL1 (by omega)
  -- `L1 ≠ ∅`: T3/T4 first if `|L2| ≥ 2`
  have hL : ∀ u, 4 ≤ (free (occ (pos u))).card →
      (occ (pos u)).card < 2 ^ (free (occ (pos u))).card → (L1 (occ (pos u))).Nonempty →
      ∃ s, s ≤ (C34 + (C2 + C5)) * k ∧
        (free (occ (pos (u + s)))).card < (free (occ (pos u))).card := by
    intro u hu4 huc hL1
    have e : (C34 + (C2 + C5)) * k = C34 * k + (C2 + C5) * k := add_mul _ _ _
    rcases Nat.lt_or_ge (L2 (occ (pos u))).card 2 with h01 | h2'
    · obtain ⟨s, hs, hlt⟩ := hT25 u hu4 huc hL1 (by omega)
      exact ⟨s, by omega, hlt⟩
    · obtain ⟨s₁, hs₁, h | ⟨hb, hc', hL1', hL2'⟩⟩ := h34 σ hk pos hrun u hu4 huc hL1 h2'
      · exact ⟨s₁, by omega, h⟩
      · obtain ⟨s, hs, hlt⟩ :=
          descent_shift hb (hT25 (u + s₁) (by omega) hc' hL1' hL2')
        exact ⟨s, by omega, hlt⟩
  -- T6 first if `L1 = ∅`
  have e : (1 + (C34 + (C2 + C5))) * k = k + (C34 + (C2 + C5)) * k := by
    rw [add_mul, one_mul]
  by_cases hL1 : (L1 (occ (pos t))).Nonempty
  · obtain ⟨s, hs, hlt⟩ := hL t h4 hc hL1
    exact ⟨s, by omega, hlt⟩
  · obtain ⟨s₁, hs₁, h | ⟨hb, hc', hL1'⟩⟩ := descent_T6 σ hk pos hrun t h4 hc hL1
    · exact ⟨s₁, by omega, h⟩
    · obtain ⟨s, hs, hlt⟩ := descent_shift hb (hL (t + s₁) (by omega) hc' hL1')
      exact ⟨s, by omega, hlt⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
