module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain.Defs

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: draining a skyline (distinct cells)

Hub task #1764 split. [Michail2019Transformation] Proposition 14 (p. 32) generalised from the
ladder to skylines; the schedule `Sky.traj` is defined in `Drain/Defs.lean`.

| Source | Lean name | Status |
|---|---|---|
| Prop 14 p. 32 (modules in distinct cells) | `Sky.traj_injective` | PROVED (hub task #1780: a module is in its start cell, its target `(x₀ + W + r, b)` or its corridor (`y ≥ b + 1`, `x ≥ c + 1`, `x - y = psi`); undeparted walkers lie left of every corridor (`Sky.rank_order`), targets are distinct by rank, and two corridor modules differ in `psi` by `Sky.psi_gap`) |
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain

open MobilityMatters.Assemble.Matter.Centralised.Parallel

/-- The corridor cell of index `φ` has `x - y = φ`, lies right of the column and above the base. -/
theorem corridor_spec (b c φ : ℤ) :
    (corridor b c φ).1 - (corridor b c φ).2 = φ ∧ c + 1 ≤ (corridor b c φ).1 ∧
      b + 1 ≤ (corridor b c φ).2 := by
  show c + 1 + max 0 (φ - (c - b)) - (b + 1 + max 0 ((c - b) - φ)) = φ ∧
    c + 1 ≤ c + 1 + max 0 (φ - (c - b)) ∧ b + 1 ≤ b + 1 + max 0 ((c - b) - φ)
  rcases le_total φ (c - b) with h | h
  · rw [max_eq_left (show φ - (c - b) ≤ 0 by omega), max_eq_right (show 0 ≤ (c - b) - φ by omega)]
    omega
  · rw [max_eq_right (show 0 ≤ φ - (c - b) by omega), max_eq_left (show (c - b) - φ ≤ 0 by omega)]
    omega

/-- A module is in its start cell, in its target, or in its corridor. -/
theorem Sky.traj_cases (P : Sky) {p : Cell} (hp : p ∈ P.cells) (t : ℕ) :
    (P.traj p t = p ∧ (p.2 = P.b ∨ t ≤ P.dep p)) ∨
    (P.b < p.2 ∧ P.dep p < t ∧ P.traj p t = P.tgt p) ∨
    (P.b < p.2 ∧ P.dep p < t ∧ P.traj p t = corridor P.b p.1 (P.psi p t)) := by
  obtain ⟨-, -, h3, -⟩ := (Sky.mem_cells_iff P).1 hp
  unfold Sky.traj
  by_cases h1 : p.2 = P.b ∨ t ≤ P.dep p
  · left
    rw [ite_eq_left h1]
    exact ⟨rfl, h1⟩
  · right
    rw [ite_eq_right h1]
    by_cases h2 : P.thr p ≤ P.psi p t
    · left
      rw [ite_eq_left h2]
      exact ⟨by omega, by omega, rfl⟩
    · right
      rw [ite_eq_right h2]
      exact ⟨by omega, by omega, rfl⟩

/-- A module in its start cell is not where an earlier-departed module walks its corridor. -/
theorem Sky.stay_ne_moving (P : Sky) {p q : Cell} {t : ℕ} (hp : p ∈ P.cells) (hq : q ∈ P.cells)
    (hp1 : p.2 = P.b ∨ t ≤ P.dep p) (hqb : P.b < q.2) (hqt : P.dep q < t)
    (h : p = corridor P.b q.1 (P.psi q t)) : False := by
  obtain ⟨-, s2, s3⟩ := corridor_spec P.b q.1 (P.psi q t)
  rw [← h] at s2 s3
  rcases hp1 with hb | hd
  · omega
  · have hlt : P.rank q < P.rank p := by
      unfold Sky.dep at hd hqt
      omega
    have hpb : P.b < p.2 := by omega
    rcases P.rank_order hq hp hqb hpb hlt with h1 | ⟨h1, -⟩ <;> omega

/-- A start cell is not a target. -/
theorem Sky.stay_ne_arrived (P : Sky) {p q : Cell} (hp : p ∈ P.cells) (h : p = P.tgt q) :
    False := by
  obtain ⟨-, h2, -, -⟩ := (Sky.mem_cells_iff P).1 hp
  have h1 : p.1 = P.x0 + P.W + P.rank q := congrArg Prod.fst h
  omega

/-- A target is not a corridor cell. -/
theorem Sky.arrived_ne_moving (P : Sky) {p : Cell} {b c φ : ℤ} (hb : b = P.b)
    (h : P.tgt p = corridor b c φ) : False := by
  obtain ⟨-, -, s3⟩ := corridor_spec b c φ
  rw [← h] at s3
  have : (P.tgt p).2 = P.b := rfl
  omega

/-- At every time the modules of the schedule are in distinct cells. -/
theorem Sky.traj_injective (P : Sky) (hP : P.Good) (t : ℕ) {p q : Cell} (hp : p ∈ P.cells)
    (hq : q ∈ P.cells) (h : P.traj p t = P.traj q t) : p = q := by
  have _hP := hP
  rcases P.traj_cases hp t with ⟨eP, hp1⟩ | ⟨hpb, hpt, eP⟩ | ⟨hpb, hpt, eP⟩ <;>
  rcases P.traj_cases hq t with ⟨eQ, hq1⟩ | ⟨hqb, hqt, eQ⟩ | ⟨hqb, hqt, eQ⟩ <;>
  rw [eP, eQ] at h
  · exact h
  · exact (P.stay_ne_arrived hp h).elim
  · exact (P.stay_ne_moving hp hq hp1 hqb hqt h).elim
  · exact (P.stay_ne_arrived hq h.symm).elim
  · have h1 : P.x0 + P.W + (P.rank p : ℤ) = P.x0 + P.W + P.rank q := congrArg Prod.fst h
    exact P.rank_inj hp hq hpb hqb (by omega)
  · exact (P.arrived_ne_moving rfl h).elim
  · exact (P.stay_ne_moving hq hp hq1 hpb hpt h.symm).elim
  · exact (P.arrived_ne_moving rfl h.symm).elim
  · obtain ⟨a1, -, -⟩ := corridor_spec P.b p.1 (P.psi p t)
    obtain ⟨a2, -, -⟩ := corridor_spec P.b q.1 (P.psi q t)
    rw [h] at a1
    rcases lt_trichotomy (P.rank p) (P.rank q) with hl | he | hg
    · have := P.psi_gap hq hp hqb hpb hl t
      omega
    · exact P.rank_inj hp hq hpb hqb he
    · have := P.psi_gap hp hq hpb hqb hg t
      omega

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain
