module

public import MobilityMatters.Survey.CentralisedTransformations.Shared.CnPsiSucc
public import MobilityMatters.Survey.CentralisedTransformations.Shared.CnTrajBase
public import MobilityMatters.Survey.CentralisedTransformations.Shared.CnTrajDep
public import MobilityMatters.Survey.CentralisedTransformations.Shared.CnTrajGt
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain.Defs

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: draining a skyline (connected static cells)

Hub task #1764 split. [Michail2019Transformation] Proposition 14 (p. 32) generalised from the
ladder to skylines; the schedule `Sky.traj` is defined in `Drain/Defs.lean`.

| Source | Lean name | Status |
|---|---|---|
| §5.1 p. 32 (connectivity kept) | `Sky.stat_connected` | PROVED (hub task #1783: every static cell other than `(x₀, b)` has a static neighbour below or to its left (`Sky.cn_descent`): an undeparted walker has the undeparted walker or base cell below it (`Sky.rank_below`), a base cell the base cell to its left, an arrived target the base cell or the arrived target of the previous rank to its left (`Sky.psi_gap`); induction on `(x - x₀) + (y - b)` gives a path to `(x₀, b)` (`Sky.cn_reach`)) |
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain

open MobilityMatters.Assemble.Matter.Centralised.Parallel

/-- The corridor cell of column `c` at phase `φ` has coordinate difference `x - y = φ` and lies strictly above the base row `b` (`b + 1 ≤ y`). Proved by cases on `φ ≤ c - b`; used in `Sky.cn_stat_cases` to rule out a walker that stays put while still in transit. -/
theorem cn_corridor_phi (b c φ : ℤ) :
    (corridor b c φ).1 - (corridor b c φ).2 = φ ∧ b + 1 ≤ (corridor b c φ).2 := by
  show (c + 1 + max 0 (φ - (c - b))) - (b + 1 + max 0 ((c - b) - φ)) = φ ∧
    b + 1 ≤ b + 1 + max 0 ((c - b) - φ)
  rcases le_total φ (c - b) with h | h
  · rw [max_eq_left (show φ - (c - b) ≤ 0 by omega), max_eq_right (show 0 ≤ (c - b) - φ by omega)]
    exact ⟨by ring, by omega⟩
  · rw [max_eq_right (show 0 ≤ φ - (c - b) by omega), max_eq_left (show (c - b) - φ ≤ 0 by omega)]
    exact ⟨by ring, by omega⟩

/-- The phase `Sky.psi` of a cell advances by exactly one per time step. Used in `Sky.cn_stat_cases` and `Sky.cn_tgt_stat`. -/
theorem Sky.cn_psi_succ (P : Sky) (p : Cell) (t : ℕ) : P.psi p (t + 1) = P.psi p t + 1 :=
  P.psi_succ p t

/-- A cell in the base row (`p.2 = P.b`) never moves: its trajectory `Sky.traj` is constant `p`. A
thin application of `Sky.traj_base` (`Shared/CnTrajBase.lean`). Used in `Sky.cn_base_stat`. -/
theorem Sky.cn_traj_base (P : Sky) {p : Cell} (h : p.2 = P.b) (t : ℕ) : P.traj p t = p :=
  P.traj_base h t

/-- A walker has not left its start before its departure time: for `t ≤ P.dep p` the trajectory `Sky.traj` is still `p`. A thin application of `Sky.traj_dep` (`Shared/CnTrajDep.lean`). Used in `Sky.cn_below_stat`. -/
theorem Sky.cn_traj_dep (P : Sky) {p : Cell} {t : ℕ} (h : t ≤ P.dep p) : P.traj p t = p :=
  P.traj_dep h

/-- Trajectory of a walker above the base row after its departure time (`P.dep p < t`): it is at its target `P.tgt p` once the phase reaches the threshold `P.thr p`, otherwise on the corridor cell of its column at phase `P.psi p t`. Used in `Sky.cn_stat_cases` and `Sky.cn_tgt_stat`. -/
theorem Sky.cn_traj_gt (P : Sky) {p : Cell} {t : ℕ} (hb : P.b < p.2) (hd : P.dep p < t) :
    P.traj p t = if P.thr p ≤ P.psi p t then P.tgt p else corridor P.b p.1 (P.psi p t) :=
  P.traj_gt hb hd

/-- The arrival threshold `Sky.thr` of a cell of rank `r` lies in `{x₀ + W + r - b - 1, x₀ + W + r - b}`. Used in `Sky.cn_left_tgt_stat` to compare thresholds of consecutive ranks. -/
theorem Sky.cn_thr_bounds (P : Sky) (q : Cell) :
    P.x0 + P.W + P.rank q - P.b - 1 ≤ P.thr q ∧ P.thr q ≤ P.x0 + P.W + P.rank q - P.b := by
  unfold Sky.thr
  split_ifs <;> omega

/-- The cells of the static modules: base cells and undeparted walkers in their start, or targets
of arrived walkers. -/
theorem Sky.cn_stat_cases (P : Sky) {s : Cell} {t : ℕ} (hs : s ∈ P.stat t) :
    ∃ q ∈ P.cells, (s = q ∧ (q.2 = P.b ∨ t ≤ P.dep q)) ∨
      (P.b < q.2 ∧ P.dep q < t ∧ P.thr q ≤ P.psi q t ∧ s = P.tgt q) := by
  obtain ⟨q, ⟨hq, hst⟩, rfl⟩ := hs
  have hst' : P.traj q (t + 1) = P.traj q t := hst
  refine ⟨q, hq, ?_⟩
  obtain ⟨-, -, hq3, -⟩ := (Sky.mem_cells_iff P).1 hq
  beta_reduce
  by_cases h1 : q.2 = P.b ∨ t ≤ P.dep q
  · left
    refine ⟨?_, h1⟩
    unfold Sky.traj
    rw [ite_eq_left h1]
  · have hqb : P.b < q.2 := by omega
    have hdq : P.dep q < t := by omega
    rw [P.cn_traj_gt hqb hdq, P.cn_traj_gt hqb (by omega), P.cn_psi_succ] at hst'
    by_cases h2 : P.thr q ≤ P.psi q t
    · right
      have e : P.traj q t = P.tgt q := by rw [P.cn_traj_gt hqb hdq, ite_eq_left h2]
      exact ⟨hqb, hdq, h2, e⟩
    · exfalso
      rw [ite_eq_right h2] at hst'
      by_cases h3 : P.thr q ≤ P.psi q t + 1
      · rw [ite_eq_left h3] at hst'
        have a := (cn_corridor_phi P.b q.1 (P.psi q t)).2
        rw [← hst'] at a
        have : (P.tgt q).2 = P.b := rfl
        omega
      · rw [ite_eq_right h3] at hst'
        have a1 := (cn_corridor_phi P.b q.1 (P.psi q t + 1)).1
        have a2 := (cn_corridor_phi P.b q.1 (P.psi q t)).1
        rw [hst'] at a1
        omega

/-- A base cell is static. -/
theorem Sky.cn_base_stat (P : Sky) (hP : P.Good) {x : ℤ} (t : ℕ) (h0 : P.x0 ≤ x)
    (h1 : x < P.x0 + P.W) : (x, P.b) ∈ P.stat t := by
  have hpos := hP.2 x h0 h1
  have hq : ((x, P.b) : Cell) ∈ P.cells :=
    (⟨h0, h1, le_refl _, by omega⟩ : P.x0 ≤ x ∧ x < P.x0 + P.W ∧ P.b ≤ P.b ∧ P.b < P.b + P.h x)
  exact ⟨(x, P.b), ⟨hq, by rw [P.cn_traj_base rfl, P.cn_traj_base rfl]⟩, P.cn_traj_base rfl t⟩

/-- The target of an arrived walker is static. -/
theorem Sky.cn_tgt_stat (P : Sky) {q : Cell} {t : ℕ} (hq : q ∈ P.cells) (hqb : P.b < q.2)
    (hdq : P.dep q < t) (hthr : P.thr q ≤ P.psi q t) : P.tgt q ∈ P.stat t := by
  have e0 : P.traj q t = P.tgt q := by rw [P.cn_traj_gt hqb hdq, ite_eq_left hthr]
  have e1 : P.traj q (t + 1) = P.tgt q := by
    rw [P.cn_traj_gt hqb (by omega), ite_eq_left (by rw [P.cn_psi_succ]; omega)]
  exact ⟨q, ⟨hq, by rw [e0, e1]⟩, e0⟩

/-- An undeparted walker strictly below an undeparted walker `p` of its column is static. -/
theorem Sky.cn_below_stat (P : Sky) {p : Cell} {t : ℕ} (hp : p ∈ P.cells) (hpb : P.b + 1 < p.2)
    (ht : t ≤ P.dep p) : (p.1, p.2 - 1) ∈ P.stat t := by
  obtain ⟨hq, hr⟩ := P.rank_below hp hpb
  have hd : t + 1 ≤ P.dep (p.1, p.2 - 1) := by
    unfold Sky.dep at ht ⊢
    rw [hr]
    omega
  have e0 : P.traj (p.1, p.2 - 1) t = (p.1, p.2 - 1) := P.cn_traj_dep (by omega)
  have e1 : P.traj (p.1, p.2 - 1) (t + 1) = (p.1, p.2 - 1) := P.cn_traj_dep hd
  exact ⟨(p.1, p.2 - 1), ⟨hq, by rw [e0, e1]⟩, e0⟩

/-- The cell left of the target of an arrived walker is static: a base cell, or the target of the
previous rank, which has arrived too (`Sky.psi_gap`). -/
theorem Sky.cn_left_tgt_stat (P : Sky) (hP : P.Good) {p : Cell} {t : ℕ} (hp : p ∈ P.cells)
    (hpb : P.b < p.2) (hdp : P.dep p < t) (hthr : P.thr p ≤ P.psi p t) :
    (P.x0 + P.W + P.rank p - 1, P.b) ∈ P.stat t := by
  have hW := hP.1
  by_cases hx : P.rank p = 0
  · rw [hx]
    exact P.cn_base_stat hP t (by omega) (by omega)
  · have hr := P.rank_lt hp hpb
    obtain ⟨q, hq, hqb, hqr⟩ := P.rank_surj (r := P.rank p - 1) (by omega)
    have hlt : P.rank q < P.rank p := by omega
    have hg := P.psi_gap hp hq hpb hqb hlt t
    have tq := P.cn_thr_bounds q
    have tp := P.cn_thr_bounds p
    have e : P.tgt q = (P.x0 + P.W + P.rank p - 1, P.b) :=
      Prod.ext (show P.x0 + P.W + (P.rank q : ℤ) = P.x0 + P.W + P.rank p - 1 by omega) rfl
    rw [← e]
    refine P.cn_tgt_stat hq hqb ?_ ?_
    · unfold Sky.dep at hdp ⊢
      omega
    · omega

/-- Static cells lie right of `x₀` and above `b`. -/
theorem Sky.cn_nonneg (P : Sky) {s : Cell} {t : ℕ} (hs : s ∈ P.stat t) :
    P.x0 ≤ s.1 ∧ P.b ≤ s.2 := by
  obtain ⟨q, hq, h | h⟩ := P.cn_stat_cases hs
  · obtain ⟨c1, -, c3, -⟩ := (Sky.mem_cells_iff P).1 hq
    rw [h.1]
    exact ⟨c1, c3⟩
  · rw [h.2.2.2]
    exact ⟨show P.x0 ≤ P.x0 + P.W + P.rank q by omega, le_refl _⟩

/-- Descent: every static cell other than `(x₀, b)` has a static neighbour below or to its left. -/
theorem Sky.cn_descent (P : Sky) (hP : P.Good) {s : Cell} {t : ℕ} (hs : s ∈ P.stat t)
    (hne : s ≠ (P.x0, P.b)) :
    ∃ s' ∈ P.stat t, grid.Adj s' s ∧ (s'.1 - P.x0) + (s'.2 - P.b) < (s.1 - P.x0) + (s.2 - P.b) := by
  have hleft : grid.Adj (s.1 - 1, s.2) s :=
    ⟨(1, 0), by simp [Problems.unit4], Prod.ext (by simp) (by simp)⟩
  have hdown : grid.Adj (s.1, s.2 - 1) s :=
    ⟨(0, 1), by simp [Problems.unit4], Prod.ext (by simp) (by simp)⟩
  obtain ⟨q, hq, h | h⟩ := P.cn_stat_cases hs
  · obtain ⟨c1, c2, c3, -⟩ := (Sky.mem_cells_iff P).1 hq
    obtain ⟨rfl, h⟩ := h
    by_cases hb : s.2 = P.b
    · have hx : P.x0 < s.1 := by
        by_contra hc
        exact hne (Prod.ext (by omega) hb)
      refine ⟨(s.1 - 1, s.2), ?_, hleft, by dsimp only; omega⟩
      rw [hb]
      exact P.cn_base_stat hP t (by omega) (by omega)
    · have ht : t ≤ P.dep s := h.resolve_left hb
      refine ⟨(s.1, s.2 - 1), ?_, hdown, by dsimp only; omega⟩
      by_cases hb1 : s.2 = P.b + 1
      · rw [hb1, show P.b + 1 - 1 = P.b by ring]
        exact P.cn_base_stat hP t c1 c2
      · exact P.cn_below_stat hq (by omega) ht
  · obtain ⟨hqb, hdq, hthr, rfl⟩ := h
    have e : ((P.tgt q).1 - 1, (P.tgt q).2) = (P.x0 + P.W + P.rank q - 1, P.b) := rfl
    refine ⟨((P.tgt q).1 - 1, (P.tgt q).2), ?_, hleft, by dsimp only; omega⟩
    rw [e]
    exact P.cn_left_tgt_stat hP hq hqb hdq hthr

/-- Every static cell is joined to `(x₀, b)` inside the static cells. -/
theorem Sky.cn_reach (P : Sky) (hP : P.Good) (t : ℕ) (hroot : ((P.x0, P.b) : Cell) ∈ P.stat t) :
    ∀ n : ℕ, ∀ s (hs : s ∈ P.stat t), (s.1 - P.x0) + (s.2 - P.b) < n →
      (inducedGrid (P.stat t)).Reachable ⟨s, hs⟩ ⟨(P.x0, P.b), hroot⟩ := by
  intro n
  induction n with
  | zero =>
    intro s hs hn
    have := P.cn_nonneg hs
    omega
  | succ n ih =>
    intro s hs hn
    by_cases he : s = (P.x0, P.b)
    · subst he
      exact SimpleGraph.Reachable.refl _
    · obtain ⟨s', hs', hadj, hlt⟩ := P.cn_descent hP hs he
      have h1 := ih s' hs' (by omega)
      have h2 : (inducedGrid (P.stat t)).Adj ⟨s', hs'⟩ ⟨s, hs⟩ := hadj
      exact h2.symm.reachable.trans h1

/-- The static cells are connected at every time. -/
theorem Sky.stat_connected (P : Sky) (hP : P.Good) (t : ℕ) : ConnectedShape (P.stat t) := by
  have hroot : ((P.x0, P.b) : Cell) ∈ P.stat t :=
    P.cn_base_stat hP t (le_refl _) (by have := hP.1; omega)
  show (inducedGrid (P.stat t)).Connected
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u v => ?_, ⟨⟨_, hroot⟩⟩⟩
  have hu := P.cn_reach hP t hroot (((u.1.1 - P.x0) + (u.1.2 - P.b)).toNat + 1) u.1 u.2 (by omega)
  have hv := P.cn_reach hP t hroot (((v.1.1 - P.x0) + (v.1.2 - P.b)).toNat + 1) v.1 v.2 (by omega)
  exact hu.trans hv.symm

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain
