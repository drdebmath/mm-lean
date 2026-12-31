module

public import MobilityMatters.Survey.CentralisedTransformations.Shared.CnTrajBase
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain.Defs

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: draining a skyline (the final line)

Hub task #1764 split. [Michail2019Transformation] Proposition 14 (p. 32) generalised from the
ladder to skylines; the schedule `Sky.traj` is defined in `Drain/Defs.lean`.

| Source | Lean name | Status |
|---|---|---|
| Prop 14 p. 32 (the line is reached in O(n) steps) | `Sky.traj_final` | PROVED (hub task #1784; helpers `Sky.traj_base` (`Shared/CnTrajBase.lean`), `Sky.traj_walker`: a walker of rank `r` is in its target from time `10 n + 10` on, since `x₀ + W - c + (y - b) + 9 r ≤ 10 n`) |
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain

open MobilityMatters.Assemble.Matter.Centralised.Parallel

/-- From time `10 n + 10` on, every walker is in its target. -/
theorem Sky.traj_walker (P : Sky) (hP : P.Good) {p : Cell} (hp : p ∈ P.cells) (hb : P.b < p.2)
    {t : ℕ} (ht : 10 * P.cells.ncard + 10 ≤ t) : P.traj p t = P.tgt p := by
  obtain ⟨h1, h2, h3, h4⟩ := (Sky.mem_cells_iff P).1 hp
  have hn := P.ncard_eq hP
  have hr := P.rank_lt hp hb
  have e1 := P.colsRight_pred h2
  have e2 := P.colsRight_anti (show P.x0 - 1 ≤ p.1 - 1 by omega)
  have e3 := P.nW_eq
  have l := P.lift_nonneg p
  unfold Sky.traj
  rw [ite_eq_right (show ¬ (p.2 = P.b ∨ t ≤ P.dep p) by unfold Sky.dep; omega)]
  rw [ite_eq_left (show P.thr p ≤ P.psi p t by
    unfold Sky.thr Sky.psi Sky.dep
    split_ifs <;> push_cast <;> omega)]

/-- From time `10 n + 10` on, the modules form the base row extended to `n` cells. -/
theorem Sky.traj_final (P : Sky) (hP : P.Good) {t : ℕ} (ht : 10 * P.cells.ncard + 10 ≤ t) :
    (fun p => P.traj p t) '' P.cells =
      {q : Cell | q.2 = P.b ∧ P.x0 ≤ q.1 ∧ q.1 < P.x0 + P.cells.ncard} := by
  have hn := P.ncard_eq hP
  ext q
  rw [Set.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := (Sky.mem_cells_iff P).1 hp
    show P.traj p t ∈ _
    by_cases hb : p.2 = P.b
    · rw [P.traj_base hb]
      exact (⟨hb, h1, by omega⟩ : p.2 = P.b ∧ P.x0 ≤ p.1 ∧ p.1 < P.x0 + P.cells.ncard)
    · have hpb : P.b < p.2 := by omega
      rw [P.traj_walker hP hp hpb ht]
      have := P.rank_lt hp hpb
      exact (⟨rfl, by omega, by omega⟩ : P.b = P.b ∧ P.x0 ≤ P.x0 + P.W + P.rank p ∧
        P.x0 + P.W + P.rank p < P.x0 + P.cells.ncard)
  · rintro ⟨hq2, hq1, hq3⟩
    by_cases hx : q.1 < P.x0 + P.W
    · refine ⟨q, ?_, ?_⟩
      · have hpos := hP.2 q.1 hq1 hx
        exact (⟨hq1, hx, by omega, by omega⟩ : P.x0 ≤ q.1 ∧ q.1 < P.x0 + P.W ∧ P.b ≤ q.2 ∧
          q.2 < P.b + P.h q.1)
      · exact P.traj_base hq2 t
    · obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = q.1 - P.x0 - P.W :=
        ⟨(q.1 - P.x0 - P.W).toNat, Int.toNat_of_nonneg (by omega)⟩
      obtain ⟨p, hp, hpb, hpr⟩ := P.rank_surj (r := r) (by omega)
      refine ⟨p, hp, ?_⟩
      show P.traj p t = q
      rw [P.traj_walker hP hp hpb ht]
      refine Prod.ext ?_ ?_
      · show P.x0 + (P.W : ℤ) + (P.rank p : ℤ) = q.1
        rw [hpr]
        omega
      · exact hq2.symm

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain
