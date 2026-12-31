module

public import MobilityMatters.Survey.CentralisedTransformations.Shared.CnPsiSucc
public import MobilityMatters.Survey.CentralisedTransformations.Shared.CnTrajBase
public import MobilityMatters.Survey.CentralisedTransformations.Shared.CnTrajDep
public import MobilityMatters.Survey.CentralisedTransformations.Shared.CnTrajGt
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain.Defs

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: draining a skyline (every move is a rotation or a sliding)

Hub task #1764 split. [Michail2019Transformation] Proposition 14 (p. 32) generalised from the
ladder to skylines; the schedule `Sky.traj` is defined in `Drain/Defs.lean`.

| Source | Lean name | Status |
|---|---|---|
| Prop 14 p. 32 (each movement a rotation or sliding against the static cells) | `Sky.traj_move` | PROVED (hub task #1781: case analysis on the step, first step (rotation about the walker below, or sliding/rotation along the base row), descent along the column, the row `b + 1`, entry into the target; supports are base cells, undeparted walkers of the column (`Sky.mv_col_stat`) or targets of earlier ranks, arrived by `Sky.psi_gap` (`Sky.mv_row_stat`); corners and destinations avoid the static cells (`Sky.mv_avoid_up`, `Sky.mv_avoid_tgt`)) |
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain

open MobilityMatters.Assemble.Matter.Centralised.Parallel

/-- A rotation down-right about the cell below. -/
theorem mv_rot {S : Set Cell} {x y x' y' : ℤ} (px py cx cy : ℤ) (hs : (x, y) ∈ S)
    (hpx : px = x) (hpy : py = y - 1) (hpiv : (px, py) ∈ S)
    (hcx : cx = x + 1) (hcy : cy = y) (hcor : (cx, cy) ∉ S)
    (hx : x' = x + 1) (hy : y' = y - 1) (ht : (x', y') ∉ S) :
    Problems.RotationOrSlidingMove S (x, y) (x', y') := by
  subst px py cx cy x' y'
  refine Or.inl ⟨hs, (0, -1), by simp [Problems.unit4], (1, 0), by simp [Problems.rot90], ?_, ?_,
    ?_, ht⟩
  · have e : ((x, y) : Cell) + (0, -1) = (x, y - 1) :=
      Prod.ext (show x + 0 = x by ring) (show y + -1 = y - 1 by ring)
    rw [e]; exact hpiv
  · have e : ((x, y) : Cell) + (1, 0) = (x + 1, y) :=
      Prod.ext (show x + 1 = x + 1 by ring) (show y + 0 = y by ring)
    rw [e]; exact hcor
  · exact Prod.ext (show x + 1 = x + 0 + 1 by ring) (show y - 1 = y + -1 + 0 by ring)

/-- A sliding to the right along the row below. -/
theorem mv_slideR {S : Set Cell} {x y x' y' : ℤ} (ax ay bx by' : ℤ) (hs : (x, y) ∈ S)
    (hax : ax = x) (hay : ay = y - 1) (ha : (ax, ay) ∈ S)
    (hbx : bx = x + 1) (hby : by' = y - 1) (hb : (bx, by') ∈ S)
    (hx : x' = x + 1) (hy : y' = y) (ht : (x', y') ∉ S) :
    Problems.RotationOrSlidingMove S (x, y) (x', y') := by
  subst ax ay bx by' x' y'
  refine Or.inr ⟨hs, (1, 0), by simp [Problems.unit4], (0, -1), by simp [Problems.rot90], ?_, ?_,
    ?_, ht⟩
  · have e : ((x, y) : Cell) + (0, -1) = (x, y - 1) :=
      Prod.ext (show x + 0 = x by ring) (show y + -1 = y - 1 by ring)
    rw [e]; exact ha
  · have e : ((x, y) : Cell) + (1, 0) + (0, -1) = (x + 1, y - 1) :=
      Prod.ext (show x + 1 + 0 = x + 1 by ring) (show y + 0 + -1 = y - 1 by ring)
    rw [e]; exact hb
  · exact Prod.ext (show x + 1 = x + 1 by ring) (show y = y + 0 by ring)

/-- A sliding down along the column on the left. -/
theorem mv_slideD {S : Set Cell} {x y x' y' : ℤ} (ax ay bx by' : ℤ) (hs : (x, y) ∈ S)
    (hax : ax = x - 1) (hay : ay = y) (ha : (ax, ay) ∈ S)
    (hbx : bx = x - 1) (hby : by' = y - 1) (hb : (bx, by') ∈ S)
    (hx : x' = x) (hy : y' = y - 1) (ht : (x', y') ∉ S) :
    Problems.RotationOrSlidingMove S (x, y) (x', y') := by
  subst ax ay bx by' x' y'
  refine Or.inr ⟨hs, (0, -1), by simp [Problems.unit4], (-1, 0), by simp [Problems.rot90], ?_, ?_,
    ?_, ht⟩
  · have e : ((x, y) : Cell) + (-1, 0) = (x - 1, y) :=
      Prod.ext (show x + -1 = x - 1 by ring) (show y + 0 = y by ring)
    rw [e]; exact ha
  · have e : ((x, y) : Cell) + (0, -1) + (-1, 0) = (x - 1, y - 1) :=
      Prod.ext (show x + 0 + -1 = x - 1 by ring) (show y + -1 + 0 = y - 1 by ring)
    rw [e]; exact hb
  · exact Prod.ext (show x = x + 0 by ring) (show y - 1 = y + -1 by ring)

/-- A cell `z` that differs from `z0` and is not in `S` is not in `insert z0 S`. Used to show a corner or destination avoids the module's own cell and the static cells. -/
theorem mv_notin {S : Set Cell} {z z0 : Cell} (hne : z ≠ z0) (hs : z ∉ S) : z ∉ insert z0 S := by
  rintro (h | h)
  · exact hne h
  · exact hs h

/-- Two cells `(x, y)` and `(x', y')` whose first coordinates differ (`x ≠ x'`) are distinct. -/
theorem mv_ne_fst {x y x' y' : ℤ} (h : x ≠ x') : ((x, y) : Cell) ≠ (x', y') :=
  fun e => h (congrArg Prod.fst e)

/-- Two cells `(x, y)` and `(x', y')` whose second coordinates differ (`y ≠ y'`) are distinct. -/
theorem mv_ne_snd {x y x' y' : ℤ} (h : y ≠ y') : ((x, y) : Cell) ≠ (x', y') :=
  fun e => h (congrArg Prod.snd e)

/-- On the first leg of the corridor, when `φ ≤ c - b`, the cell `corridor b c φ` is `(c + 1, c + 1 - φ)`: the walker is in the column `c + 1`, descending. -/
theorem mv_corridor_lo {b c φ : ℤ} (h : φ ≤ c - b) : corridor b c φ = (c + 1, c + 1 - φ) := by
  show (c + 1 + max 0 (φ - (c - b)), b + 1 + max 0 ((c - b) - φ)) = _
  rw [max_eq_left (show φ - (c - b) ≤ 0 by omega), max_eq_right (show 0 ≤ (c - b) - φ by omega)]
  exact Prod.ext (by ring) (by ring)

/-- On the second leg of the corridor, when `c - b ≤ φ`, the cell `corridor b c φ` is `(φ + b + 1, b + 1)`: the walker is in the row `b + 1`, moving right. -/
theorem mv_corridor_hi {b c φ : ℤ} (h : c - b ≤ φ) : corridor b c φ = (φ + b + 1, b + 1) := by
  show (c + 1 + max 0 (φ - (c - b)), b + 1 + max 0 ((c - b) - φ)) = _
  rw [max_eq_right (show 0 ≤ φ - (c - b) by omega), max_eq_left (show (c - b) - φ ≤ 0 by omega)]
  exact Prod.ext (by ring) (by ring)

theorem mv_corridor_phi (b c φ : ℤ) :
    (corridor b c φ).1 - (corridor b c φ).2 = φ ∧ b + 1 ≤ (corridor b c φ).2 := by
  rcases le_total φ (c - b) with h | h
  · rw [mv_corridor_lo h]
    exact ⟨by ring, by omega⟩
  · rw [mv_corridor_hi h]
    exact ⟨by ring, le_refl _⟩

theorem Sky.mv_psi_succ (P : Sky) (p : Cell) (t : ℕ) : P.psi p (t + 1) = P.psi p t + 1 :=
  P.psi_succ p t

/-- A module on the base row never moves: a thin application of `Sky.traj_base`
(`Shared/CnTrajBase.lean`). -/
theorem Sky.mv_traj_base (P : Sky) {p : Cell} (h : p.2 = P.b) (t : ℕ) : P.traj p t = p :=
  P.traj_base h t

/-- A walker has not left before its departure: a thin application of `Sky.traj_dep` (`Shared/CnTrajDep.lean`). -/
theorem Sky.mv_traj_dep (P : Sky) {p : Cell} {t : ℕ} (h : t ≤ P.dep p) : P.traj p t = p :=
  P.traj_dep h

/-- Trajectory of a departed walker above the base row: a thin application of `Sky.traj_gt` (`Shared/CnTrajGt.lean`). -/
theorem Sky.mv_traj_gt (P : Sky) {p : Cell} {t : ℕ} (hb : P.b < p.2) (hd : P.dep p < t) :
    P.traj p t = if P.thr p ≤ P.psi p t then P.tgt p else corridor P.b p.1 (P.psi p t) :=
  P.traj_gt hb hd

theorem Sky.mv_thr_le (P : Sky) (q : Cell) : P.thr q ≤ P.x0 + P.W + P.rank q - P.b := by
  unfold Sky.thr
  split_ifs <;> omega

/-- The cells of the static modules: base cells and undeparted walkers in their start, or targets
of arrived walkers. -/
theorem Sky.mv_stat_cases (P : Sky) {s : Cell} {t : ℕ} (hs : s ∈ P.stat t) :
    ∃ q ∈ P.cells, (s = q ∧ (q.2 = P.b ∨ t ≤ P.dep q)) ∨
      (P.b < q.2 ∧ P.dep q < t ∧ P.traj q t = P.tgt q ∧ s = P.tgt q) := by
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
    rw [P.mv_traj_gt hqb hdq, P.mv_traj_gt hqb (by omega), P.mv_psi_succ] at hst'
    by_cases h2 : P.thr q ≤ P.psi q t
    · right
      have e : P.traj q t = P.tgt q := by rw [P.mv_traj_gt hqb hdq, ite_eq_left h2]
      exact ⟨hqb, hdq, e, e⟩
    · exfalso
      rw [ite_eq_right h2] at hst'
      by_cases h3 : P.thr q ≤ P.psi q t + 1
      · rw [ite_eq_left h3] at hst'
        have a := (mv_corridor_phi P.b q.1 (P.psi q t)).2
        rw [← hst'] at a
        have : (P.tgt q).2 = P.b := rfl
        omega
      · rw [ite_eq_right h3] at hst'
        have a1 := (mv_corridor_phi P.b q.1 (P.psi q t + 1)).1
        have a2 := (mv_corridor_phi P.b q.1 (P.psi q t)).1
        rw [hst'] at a1
        omega

/-- A base cell is static. -/
theorem Sky.mv_base_stat (P : Sky) (hP : P.Good) {x : ℤ} (t : ℕ) (h0 : P.x0 ≤ x)
    (h1 : x < P.x0 + P.W) : (x, P.b) ∈ P.stat t := by
  have hpos := hP.2 x h0 h1
  have hq : ((x, P.b) : Cell) ∈ P.cells :=
    (⟨h0, h1, le_refl _, by omega⟩ : P.x0 ≤ x ∧ x < P.x0 + P.W ∧ P.b ≤ P.b ∧ P.b < P.b + P.h x)
  exact ⟨(x, P.b), ⟨hq, by rw [P.mv_traj_base rfl, P.mv_traj_base rfl]⟩, P.mv_traj_base rfl t⟩

/-- The target of an arrived walker is static. -/
theorem Sky.mv_tgt_stat (P : Sky) {q : Cell} {t : ℕ} (hq : q ∈ P.cells) (hqb : P.b < q.2)
    (hdq : P.dep q < t) (hthr : P.thr q ≤ P.psi q t) : P.tgt q ∈ P.stat t := by
  have e0 : P.traj q t = P.tgt q := by rw [P.mv_traj_gt hqb hdq, ite_eq_left hthr]
  have e1 : P.traj q (t + 1) = P.tgt q := by
    rw [P.mv_traj_gt hqb (by omega), ite_eq_left (by rw [P.mv_psi_succ]; omega)]
  exact ⟨q, ⟨hq, by rw [e0, e1]⟩, e0⟩

/-- An undeparted walker of the column of `p`, below `p`, is static. -/
theorem Sky.mv_col_stat (P : Sky) {p : Cell} {t : ℕ} (hp : p ∈ P.cells) (hpb : P.b < p.2)
    {y : ℤ} (h1 : P.b + 1 ≤ y) (h2 : y ≤ p.2)
    (hle : (t : ℤ) + 1 ≤ 8 * ((P.rank p : ℤ) + (p.2 - y))) : (p.1, y) ∈ P.stat t := by
  obtain ⟨c1, c2, c3, c4⟩ := (Sky.mem_cells_iff P).1 hp
  have hq : ((p.1, y) : Cell) ∈ P.cells :=
    (⟨c1, c2, by omega, by omega⟩ : P.x0 ≤ p.1 ∧ p.1 < P.x0 + P.W ∧ P.b ≤ y ∧ y < P.b + P.h p.1)
  obtain ⟨k, hk1, hk2, -⟩ := P.rank_split hp hpb
  obtain ⟨k', hk1', hk2', -⟩ := P.rank_split hq (show P.b < y by omega)
  dsimp only at hk1' hk2'
  have hd : t + 1 ≤ P.dep (p.1, y) := by
    unfold Sky.dep
    rw [hk1']
    rw [hk1] at hle
    push_cast at hle
    omega
  have e0 : P.traj (p.1, y) t = (p.1, y) := P.mv_traj_dep (by omega)
  have e1 : P.traj (p.1, y) (t + 1) = (p.1, y) := P.mv_traj_dep hd
  exact ⟨(p.1, y), ⟨hq, by rw [e0, e1]⟩, e0⟩

/-- The row `b` from the column `x₀` to the target of a moving walker `p`, up to two cells past its
position, is static: base cells or targets of earlier ranks, which have arrived (`Sky.psi_gap`). -/
theorem Sky.mv_row_stat (P : Sky) (hP : P.Good) {p : Cell} {t : ℕ} (hp : p ∈ P.cells)
    (hpb : P.b < p.2) (htd : P.dep p ≤ t) {x : ℤ} (h0 : P.x0 ≤ x)
    (h1 : x < P.x0 + P.W + P.rank p) (h2 : x - P.b ≤ P.psi p t + 2) : (x, P.b) ∈ P.stat t := by
  by_cases hx : x < P.x0 + P.W
  · exact P.mv_base_stat hP t h0 hx
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = x - P.x0 - P.W :=
      ⟨(x - P.x0 - P.W).toNat, Int.toNat_of_nonneg (by omega)⟩
    have hr := P.rank_lt hp hpb
    obtain ⟨q, hq, hqb, hqr⟩ := P.rank_surj (r := k) (by omega)
    have hlt : P.rank q < P.rank p := by omega
    have hg := P.psi_gap hp hq hpb hqb hlt t
    have ht := P.mv_thr_le q
    have e : P.tgt q = (x, P.b) := Prod.ext (show P.x0 + P.W + (P.rank q : ℤ) = x by omega) rfl
    rw [← e]
    refine P.mv_tgt_stat hq hqb ?_ ?_
    · unfold Sky.dep at htd ⊢
      omega
    · omega

/-- A static cell above the base row is not right of the column of a departed walker. -/
theorem Sky.mv_avoid_up (P : Sky) {p : Cell} {t : ℕ} {x y : ℤ} (hp : p ∈ P.cells)
    (hpb : P.b < p.2) (htd : P.dep p ≤ t) (hs : (x, y) ∈ P.stat t) (h1 : p.1 < x)
    (h2 : P.b < y) : False := by
  obtain ⟨q, hq, ⟨e, hq1⟩ | ⟨-, -, -, e⟩⟩ := P.mv_stat_cases hs
  · have ex : x = q.1 := congrArg Prod.fst e
    have ey : y = q.2 := congrArg Prod.snd e
    rcases hq1 with hq1 | hq1
    · omega
    · have hqb : P.b < q.2 := by omega
      have hle : P.rank p ≤ P.rank q := by
        unfold Sky.dep at htd hq1
        omega
      rcases eq_or_lt_of_le hle with he | hlt
      · have := P.rank_inj hp hq hpb hqb he
        rw [← this] at ex
        omega
      · rcases P.rank_order hp hq hpb hqb hlt with h3 | ⟨h3, -⟩ <;> omega
  · have ey : y = P.b := congrArg Prod.snd e
    omega

/-- The target of a walker that is not there is not static. -/
theorem Sky.mv_avoid_tgt (P : Sky) {p : Cell} {t : ℕ} {x : ℤ} (hp : p ∈ P.cells)
    (hpb : P.b < p.2) (hne : P.traj p t ≠ P.tgt p) (hs : (x, P.b) ∈ P.stat t)
    (hx : x = P.x0 + P.W + P.rank p) : False := by
  obtain ⟨q, hq, ⟨e, -⟩ | ⟨hqb, -, hqt, e⟩⟩ := P.mv_stat_cases hs
  · have ex : x = q.1 := congrArg Prod.fst e
    obtain ⟨-, c2, -, -⟩ := (Sky.mem_cells_iff P).1 hq
    omega
  · have ex : x = P.x0 + P.W + P.rank q := congrArg Prod.fst e
    have := P.rank_inj hp hq hpb hqb (by omega)
    subst this
    exact hne hqt

/-- Every module that moves from `t` to `t + 1` rotates or slides, read in its own cell and the
static cells (the second condition of `GoodStep`, Schedule.lean). -/
theorem Sky.traj_move (P : Sky) (hP : P.Good) (t : ℕ) {p : Cell} (hp : p ∈ P.cells)
    (hm : P.traj p (t + 1) ≠ P.traj p t) :
    Problems.RotationOrSlidingMove (insert (P.traj p t) (P.stat t)) (P.traj p t)
      (P.traj p (t + 1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := (Sky.mem_cells_iff P).1 hp
  have hpb : P.b < p.2 := by
    by_contra hc
    exact hm (by rw [P.mv_traj_base (show p.2 = P.b by omega),
      P.mv_traj_base (show p.2 = P.b by omega)])
  have htd : P.dep p ≤ t := by
    by_contra hc
    exact hm (by rw [P.mv_traj_dep (show t + 1 ≤ P.dep p by omega),
      P.mv_traj_dep (show t ≤ P.dep p by omega)])
  have hdep : P.dep p = 8 * P.rank p := rfl
  have hψ1 := P.mv_psi_succ p t
  have hψ : P.psi p t = p.1 - p.2 + ((t : ℤ) - (P.dep p : ℤ)) + P.lift p := rfl
  have hK : (P.x0 + P.W + P.rank p = p.1 + 1 ∧ P.lift p = 1 ∧ P.thr p = p.1 + 1 - P.b) ∨
      (P.x0 + P.W + P.rank p ≠ p.1 + 1 ∧ P.thr p = P.x0 + P.W + P.rank p - P.b - 1 ∧
        ((P.b + 2 ≤ p.2 ∧ P.lift p = 1) ∨ (p.2 < P.b + 2 ∧ P.lift p = 0))) := by
    unfold Sky.lift Sky.thr
    split_ifs <;> omega
  have hup : ∀ {x y : ℤ}, p.1 < x → P.b < y → ((x, y) : Cell) ∉ P.stat t := fun a b h =>
    P.mv_avoid_up hp hpb htd h a b
  rcases eq_or_lt_of_le htd with hte | hdt
  · -- the first step, from the start cell
    have e0 : P.traj p t = (p.1, p.2) := P.mv_traj_dep (le_of_eq hte.symm)
    have hdt1 : P.dep p < t + 1 := by omega
    rw [e0, P.mv_traj_gt hpb hdt1]
    by_cases hy : P.b + 2 ≤ p.2
    · -- (M1) rotation about the walker below
      rw [ite_eq_right (by omega), mv_corridor_lo (by omega)]
      obtain ⟨hbm, hbr⟩ := P.rank_below hp (by omega)
      refine mv_rot p.1 (p.2 - 1) (p.1 + 1) p.2 (Set.mem_insert _ _) rfl rfl
        (Set.mem_insert_of_mem _ (P.mv_col_stat hp hpb (by omega) (by omega) (by omega)))
        rfl rfl (mv_notin (mv_ne_fst (by omega)) (hup (by omega) (by omega)))
        rfl (by omega) (mv_notin (mv_ne_fst (by omega)) (hup (by omega) (by omega)))
    · by_cases hA : P.x0 + P.W + P.rank p = p.1 + 1
      · -- (M8) rotation into the target about the base cell
        rw [ite_eq_left (by omega)]
        show Problems.RotationOrSlidingMove _ _ (P.x0 + P.W + P.rank p, P.b)
        refine mv_rot p.1 P.b (p.1 + 1) p.2 (Set.mem_insert _ _) rfl (by omega)
          (Set.mem_insert_of_mem _ (P.mv_base_stat hP t h1 h2))
          rfl rfl (mv_notin (mv_ne_fst (by omega)) (hup (by omega) (by omega)))
          (by omega) (by omega) (mv_notin (mv_ne_fst (by omega)) fun h => P.mv_avoid_tgt hp hpb
            (by rw [e0]; exact mv_ne_fst (by omega)) h rfl)
      · -- (M2) sliding right along the base row
        rw [ite_eq_right (by omega), mv_corridor_lo (by omega)]
        refine mv_slideR p.1 P.b (p.1 + 1) P.b (Set.mem_insert _ _) rfl (by omega)
          (Set.mem_insert_of_mem _ (P.mv_base_stat hP t h1 h2)) rfl (by omega)
          (Set.mem_insert_of_mem _ (P.mv_row_stat hP hp hpb htd (by omega) (by omega)
            (by omega)))
          rfl (by omega) (mv_notin (mv_ne_fst (by omega)) (hup (by omega) (by omega)))
  · -- later steps, along the corridor
    by_cases hArr : P.thr p ≤ P.psi p t
    · exfalso
      apply hm
      rw [P.mv_traj_gt hpb hdt, ite_eq_left hArr, P.mv_traj_gt hpb (by omega), ite_eq_left (by omega)]
    have e0 : P.traj p t = corridor P.b p.1 (P.psi p t) := by
      rw [P.mv_traj_gt hpb hdt, ite_eq_right hArr]
    have hne0 : P.traj p t ≠ P.tgt p := by
      rw [e0]
      intro h
      have a := (mv_corridor_phi P.b p.1 (P.psi p t)).2
      rw [h] at a
      have : (P.tgt p).2 = P.b := rfl
      omega
    rw [P.mv_traj_gt (t := t + 1) hpb (by omega), hψ1]
    by_cases hN : P.thr p ≤ P.psi p t + 1
    · rw [ite_eq_left hN]
      show Problems.RotationOrSlidingMove (insert (P.traj p t) (P.stat t)) (P.traj p t)
        (P.x0 + P.W + P.rank p, P.b)
      by_cases hA : P.x0 + P.W + P.rank p = p.1 + 1
      · -- (M7) last step down, sliding along the column
        rw [e0, mv_corridor_lo (by omega)]
        refine mv_slideD p.1 (P.b + 1) p.1 P.b (Set.mem_insert _ _) (by omega) (by omega)
          (Set.mem_insert_of_mem _ (P.mv_col_stat hp hpb (by omega) (by omega) (by omega)))
          (by omega) (by omega) (Set.mem_insert_of_mem _ (P.mv_base_stat hP t h1 h2))
          (by omega) (by omega) (mv_notin (mv_ne_snd (by omega)) fun h => P.mv_avoid_tgt hp hpb
            hne0 h rfl)
      · -- (M6) rotation into the target about the previous target
        rw [e0, mv_corridor_hi (by omega)]
        refine mv_rot (P.psi p t + P.b + 1) P.b (P.psi p t + P.b + 2) (P.b + 1)
          (Set.mem_insert _ _) rfl (by omega)
          (Set.mem_insert_of_mem _ (P.mv_row_stat hP hp hpb htd (by omega) (by omega)
            (by omega)))
          (by omega) rfl (mv_notin (mv_ne_fst (by omega)) (hup (by omega) (by omega)))
          (by omega) (by omega) (mv_notin (mv_ne_snd (by omega)) fun h => P.mv_avoid_tgt hp hpb
            hne0 h rfl)
    · rw [ite_eq_right hN, e0]
      by_cases hlo : P.psi p t + 1 ≤ p.1 - P.b
      · -- (M3) descent along the column
        rw [mv_corridor_lo (by omega), mv_corridor_lo hlo]
        refine mv_slideD p.1 (p.1 + 1 - P.psi p t) p.1 (p.1 + 1 - P.psi p t - 1)
          (Set.mem_insert _ _) (by omega) rfl
          (Set.mem_insert_of_mem _ (P.mv_col_stat hp hpb (by omega) (by omega) (by omega)))
          (by omega) rfl
          (Set.mem_insert_of_mem _ (P.mv_col_stat hp hpb (by omega) (by omega) (by omega)))
          rfl (by omega) (mv_notin (mv_ne_snd (by omega)) (hup (by omega) (by omega)))
      · -- (M5) along the row `b + 1`
        rw [mv_corridor_hi (by omega), mv_corridor_hi (by omega)]
        refine mv_slideR (P.psi p t + P.b + 1) P.b (P.psi p t + P.b + 2) P.b
          (Set.mem_insert _ _) rfl (by omega)
          (Set.mem_insert_of_mem _ (P.mv_row_stat hP hp hpb htd (by omega) (by omega)
            (by omega)))
          (by omega) (by omega)
          (Set.mem_insert_of_mem _ (P.mv_row_stat hP hp hpb htd (by omega) (by omega)
            (by omega)))
          (by omega) rfl (mv_notin (mv_ne_fst (by omega)) (hup (by omega) (by omega)))

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain
