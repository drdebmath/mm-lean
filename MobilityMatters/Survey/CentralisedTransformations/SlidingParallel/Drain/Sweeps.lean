module

public import MobilityMatters.Survey.CentralisedTransformations.Shared.CnPsiSucc
public import MobilityMatters.Survey.CentralisedTransformations.Shared.CnTrajBase
public import MobilityMatters.Survey.CentralisedTransformations.Shared.CnTrajDep
public import MobilityMatters.Survey.CentralisedTransformations.Shared.CnTrajGt
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain.Defs

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: draining a skyline (disjoint swept areas)

Hub task #1764 split. [Michail2019Transformation] Proposition 14 (p. 32) generalised from the
ladder to skylines; the schedule `Sky.traj` is defined in `Drain/Defs.lean`.

| Source | Lean name | Status |
|---|---|---|
| §2 fn. 1 p. 6 and Prop 14 p. 32 (valid parallel movements: disjoint swept areas) | `Sky.traj_sweep_disjoint` | PROVED (hub task #1782: a moving module sits at `x - y ∈ [psi - 1, psi]` and moves to `x - y ∈ [psi - 2, psi + 2]` (`Sky.sw_mover`), so its swept area lies in `x - y ∈ [psi - 2, psi + 2]` (`sw_sweep_phi`); two movers of different ranks differ in `psi` by at least `6` (`Sky.psi_gap`)) |
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain

open MobilityMatters.Assemble.Matter.Centralised.Parallel

/-- Adjacent cells differ by at most one in `x - y`. -/
theorem sw_adj_phi {x z : Cell} (h : grid.Adj x z) :
    x.1 - x.2 - 1 ≤ z.1 - z.2 ∧ z.1 - z.2 ≤ x.1 - x.2 + 1 := by
  obtain ⟨u, hu, rfl⟩ := h
  simp only [Problems.unit4, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl | rfl <;> simp <;> omega

/-- The swept area of a movement lies in the band of `x - y` spanned by its cells and the
neighbours of its start. -/
theorem sw_sweep_phi {S : Set Cell} {x x' z : Cell} {lo hi : ℤ} (hx1 : lo + 1 ≤ x.1 - x.2)
    (hx2 : x.1 - x.2 + 1 ≤ hi) (hx'1 : lo ≤ x'.1 - x'.2) (hx'2 : x'.1 - x'.2 ≤ hi)
    (hz : z ∈ sweep S x x') : lo ≤ z.1 - z.2 ∧ z.1 - z.2 ≤ hi := by
  simp only [sweep, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq] at hz
  rcases hz with (rfl | rfl) | ⟨-, hadj, -⟩
  · omega
  · omega
  · have := sw_adj_phi hadj
    omega

/-- The corridor cell of index `φ` has `x - y = φ`. -/
theorem sw_corridor_phi (b c φ : ℤ) : (corridor b c φ).1 - (corridor b c φ).2 = φ := by
  show c + 1 + max 0 (φ - (c - b)) - (b + 1 + max 0 ((c - b) - φ)) = φ
  rcases le_total φ (c - b) with h | h
  · rw [max_eq_left (show φ - (c - b) ≤ 0 by omega), max_eq_right (show 0 ≤ (c - b) - φ by omega)]
    omega
  · rw [max_eq_right (show 0 ≤ φ - (c - b) by omega), max_eq_left (show (c - b) - φ ≤ 0 by omega)]
    omega

/-- The target cell of `p` has `x - y = x0 + W + rank p - b`; holds by `rfl` from the definition of `Sky.tgt`. -/
theorem Sky.sw_tgt_phi (P : Sky) (p : Cell) :
    (P.tgt p).1 - (P.tgt p).2 = P.x0 + P.W + P.rank p - P.b := rfl

/-- The threshold `thr p` lies in `[x0 + W + rank p - b - 1, x0 + W + rank p - b]`, i.e. within one of the target value of `x - y`. -/
theorem Sky.sw_thr_bounds (P : Sky) (p : Cell) :
    P.x0 + P.W + P.rank p - P.b - 1 ≤ P.thr p ∧ P.thr p ≤ P.x0 + P.W + P.rank p - P.b := by
  unfold Sky.thr
  split_ifs <;> omega

/-- The index `psi p` increases by exactly one per time step: `psi p (t + 1) = psi p t + 1`. -/
theorem Sky.sw_psi_succ (P : Sky) (p : Cell) (t : ℕ) : P.psi p (t + 1) = P.psi p t + 1 :=
  P.psi_succ p t

/-- A module on the base row (`p.2 = P.b`) never moves: `traj p t = p` for every `t`. A thin
application of `Sky.traj_base` (`Shared/CnTrajBase.lean`). -/
theorem Sky.sw_traj_base (P : Sky) {p : Cell} (h : p.2 = P.b) (t : ℕ) : P.traj p t = p :=
  P.traj_base h t

/-- A module has not yet moved up to its departure time: if `t ≤ dep p` then `traj p t = p`. A thin application of `Sky.traj_dep` (`Shared/CnTrajDep.lean`). -/
theorem Sky.sw_traj_dep (P : Sky) {p : Cell} {t : ℕ} (h : t ≤ P.dep p) : P.traj p t = p :=
  P.traj_dep h

/-- For a module above the base row (`b < p.2`) and after its departure (`dep p < t`), the position is the target `tgt p` once `thr p ≤ psi p t`, and otherwise the corridor cell of index `psi p t`. -/
theorem Sky.sw_traj_gt (P : Sky) {p : Cell} {t : ℕ} (hb : P.b < p.2) (hd : P.dep p < t) :
    P.traj p t = if P.thr p ≤ P.psi p t then P.tgt p else corridor P.b p.1 (P.psi p t) :=
  P.traj_gt hb hd

/-- A module that moves from `t` to `t + 1` is a walker, sits at `x - y ∈ [psi - 1, psi]` and
moves to `x - y ∈ [psi - 2, psi + 2]`. -/
theorem Sky.sw_mover (P : Sky) {p : Cell} (hp : p ∈ P.cells) {t : ℕ}
    (hm : P.traj p (t + 1) ≠ P.traj p t) :
    P.b < p.2 ∧ P.psi p t - 1 ≤ (P.traj p t).1 - (P.traj p t).2 ∧
      (P.traj p t).1 - (P.traj p t).2 ≤ P.psi p t ∧
      P.psi p t - 2 ≤ (P.traj p (t + 1)).1 - (P.traj p (t + 1)).2 ∧
      (P.traj p (t + 1)).1 - (P.traj p (t + 1)).2 ≤ P.psi p t + 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := (Sky.mem_cells_iff P).1 hp
  have hb : P.b < p.2 := by
    by_contra h
    exact hm (by rw [P.sw_traj_base (show p.2 = P.b by omega),
      P.sw_traj_base (show p.2 = P.b by omega)])
  have hd : P.dep p ≤ t := by
    by_contra h
    exact hm (by rw [P.sw_traj_dep (show t + 1 ≤ P.dep p by omega),
      P.sw_traj_dep (show t ≤ P.dep p by omega)])
  have hs := P.sw_psi_succ p t
  have hthr := P.sw_thr_bounds p
  have htg := P.sw_tgt_phi p
  have hl0 := P.lift_nonneg p
  have hl1 := P.lift_le_one p
  have e2 := P.sw_traj_gt hb (show P.dep p < t + 1 by omega)
  rcases Nat.lt_or_ge (P.dep p) t with hlt | hge
  · have e1 := P.sw_traj_gt hb hlt
    by_cases ha : P.thr p ≤ P.psi p t
    · exfalso
      apply hm
      rw [e1, e2, ite_eq_left ha, ite_eq_left (by omega)]
    · rw [e1, ite_eq_right ha, e2, sw_corridor_phi]
      split_ifs with ha'
      · refine ⟨hb, by omega, le_refl _, by omega, by omega⟩
      · rw [sw_corridor_phi]
        refine ⟨hb, by omega, le_refl _, by omega, by omega⟩
  · have htd : ((t : ℕ) : ℤ) = ((P.dep p : ℕ) : ℤ) := by
      rw [show t = P.dep p by omega]
    have hpsi : P.psi p t = p.1 - p.2 + P.lift p := by
      unfold Sky.psi
      omega
    rw [P.sw_traj_dep (show t ≤ P.dep p by omega), e2]
    split_ifs with ha'
    · refine ⟨hb, by omega, by omega, by omega, by omega⟩
    · rw [sw_corridor_phi]
      refine ⟨hb, by omega, by omega, by omega, by omega⟩

/-- Two distinct modules that move from `t` to `t + 1` sweep disjoint areas (against the static
cells; the third condition of `GoodStep`, Schedule.lean). -/
theorem Sky.traj_sweep_disjoint (P : Sky) (hP : P.Good) (t : ℕ) {p q : Cell} (hp : p ∈ P.cells)
    (hq : q ∈ P.cells) (hpq : p ≠ q) (hmp : P.traj p (t + 1) ≠ P.traj p t)
    (hmq : P.traj q (t + 1) ≠ P.traj q t) :
    Disjoint (sweep (P.stat t) (P.traj p t) (P.traj p (t + 1)))
      (sweep (P.stat t) (P.traj q t) (P.traj q (t + 1))) := by
  clear hP
  obtain ⟨hpb, a1, a2, a3, a4⟩ := P.sw_mover hp hmp
  obtain ⟨hqb, b1, b2, b3, b4⟩ := P.sw_mover hq hmq
  have hr : P.rank p ≠ P.rank q := fun h => hpq (P.rank_inj hp hq hpb hqb h)
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have e1 := sw_sweep_phi (lo := P.psi p t - 2) (hi := P.psi p t + 2) (by omega) (by omega)
    a3 a4 hz1
  have e2 := sw_sweep_phi (lo := P.psi q t - 2) (hi := P.psi q t + 2) (by omega) (by omega)
    b3 b4 hz2
  rcases Nat.lt_or_gt_of_ne hr with h | h
  · have g := P.psi_gap hq hp hqb hpb h t
    omega
  · have g := P.psi_gap hp hq hpb hqb h t
    omega

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain
