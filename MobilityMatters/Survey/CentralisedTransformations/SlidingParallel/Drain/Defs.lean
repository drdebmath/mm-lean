module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Schedule

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: the draining schedule

Hub task #1764 split (definitions and rank arithmetic). [Michail2019Transformation] Proposition 14
(p. 32) generalised from the ladder to skylines. A skyline (`Sky.cells`) has `W` consecutive
columns `x₀ ≤ c < x₀ + W`, column `c` the cells `b ≤ y < b + h c`. The base row `y = b` stays.
Every other cell (a **walker**) gets a **rank** (`Sky.rank`): columns right to left, each column
top-down; the walker of rank `r` departs at time `8 r` (`Sky.dep`) and ends in the cell
`(x₀ + W + r, b)` (`Sky.tgt`), extending the base row to the right. In between it follows the
corridor of its column `c` (`corridor`): down the right side of the column (`x = c + 1`) to the row
`b + 1`, then right along the row `b + 1`; its position is indexed by `x - y` (`Sky.psi`), which
grows by one at each step after the first (the first step is a rotation, `+2`, when `Sky.lift` is
`1`), and it rotates (or, for the rank-0 walker of the rightmost column, slides) into its target
once `Sky.psi` reaches the threshold `Sky.thr`. `Sky.traj p t` is the cell at time `t` of the
module that starts in `p`; `Sky.stat t` the cells of the modules that do not move from `t` to
`t + 1`. The schedule was checked numerically (3000 random skylines, all GoodStep conditions).

| Source | Lean name | Status |
|---|---|---|
| definitions of the schedule | `Sky`, `Sky.rank`, `Sky.traj`, `Sky.stat` | DEFINITION |
| rank arithmetic | `Sky.finite`, `Sky.ncard_eq`, `Sky.rank_lt`, `Sky.rank_inj`, `Sky.rank_surj`, `Sky.rank_below`, `Sky.rank_order`, `Sky.phi_le`, `Sky.psi_gap` | PROVED (hub task #1779; helpers `Sky.cellFinset`, `Sky.colsRight_pred`, `Sky.rank_split`, `Sky.rank_lt_of_col`) |
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain

/-- The parameters of a skyline: base row `b`, first column `x0`, `W` columns, heights `h`. -/
structure Sky where
  b : ℤ
  x0 : ℤ
  W : ℕ
  h : ℤ → ℕ

/-- A well-formed skyline: at least one column, every column at least one cell high. -/
def Sky.Good (P : Sky) : Prop := 0 < P.W ∧ ∀ c : ℤ, P.x0 ≤ c → c < P.x0 + P.W → 0 < P.h c

/-- The cells of the skyline (the set of `Skyline`, Runs.lean). -/
def Sky.cells (P : Sky) : Set Cell :=
  {p : Cell | P.x0 ≤ p.1 ∧ p.1 < P.x0 + P.W ∧ P.b ≤ p.2 ∧ p.2 < P.b + P.h p.1}

/-- The number of walkers in the columns strictly right of `c`. -/
def Sky.colsRight (P : Sky) (c : ℤ) : ℕ := ∑ c' ∈ Finset.Ioo c (P.x0 + P.W), (P.h c' - 1)

/-- The number of walkers (the cells above the base row). -/
def Sky.nW (P : Sky) : ℕ := ∑ c ∈ Finset.Ico P.x0 (P.x0 + P.W), (P.h c - 1)

/-- The rank of a walker: columns right to left, each column top-down. -/
def Sky.rank (P : Sky) (p : Cell) : ℕ :=
  P.colsRight p.1 + (P.b + (P.h p.1 : ℤ) - 1 - p.2).toNat

/-- The departure time of a walker. -/
def Sky.dep (P : Sky) (p : Cell) : ℕ := 8 * P.rank p

/-- The target cell of a walker: the base row extended to the right. -/
def Sky.tgt (P : Sky) (p : Cell) : Cell := (P.x0 + P.W + P.rank p, P.b)

/-- `1` when the first step of the walker is a rotation (it gains `2` in `x - y`), else `0`. -/
def Sky.lift (P : Sky) (p : Cell) : ℤ :=
  if P.b + 2 ≤ p.2 ∨ P.x0 + P.W + P.rank p = p.1 + 1 then 1 else 0

/-- The value of `Sky.psi` from which the walker is in its target. -/
def Sky.thr (P : Sky) (p : Cell) : ℤ :=
  P.x0 + P.W + P.rank p - P.b - 1 + (if P.x0 + P.W + P.rank p = p.1 + 1 then 1 else 0)

/-- The corridor of the column `c` above the base row `b`, indexed by `x - y = φ`: the cells
`(c + 1, c + 1 - φ)` for `φ ≤ c - b`, then `(φ + b + 1, b + 1)`. -/
def corridor (b c φ : ℤ) : Cell :=
  (c + 1 + max 0 (φ - (c - b)), b + 1 + max 0 ((c - b) - φ))

/-- The corridor index (`x - y`) of the walker starting in `p` at time `t > dep p`. -/
def Sky.psi (P : Sky) (p : Cell) (t : ℕ) : ℤ :=
  p.1 - p.2 + ((t : ℤ) - (P.dep p : ℤ)) + P.lift p

/-- The cell at time `t` of the module that starts in `p`. -/
def Sky.traj (P : Sky) (p : Cell) (t : ℕ) : Cell :=
  if p.2 = P.b ∨ t ≤ P.dep p then p
  else if P.thr p ≤ P.psi p t then P.tgt p else corridor P.b p.1 (P.psi p t)

/-- The static cells at time `t`: the cells of the modules that do not move from `t` to `t + 1`. -/
def Sky.stat (P : Sky) (t : ℕ) : Set Cell :=
  (fun p => P.traj p t) '' {p | p ∈ P.cells ∧ P.traj p (t + 1) = P.traj p t}

/-- Membership in the skyline, unfolded. -/
theorem Sky.mem_cells_iff (P : Sky) {p : Cell} :
    p ∈ P.cells ↔ P.x0 ≤ p.1 ∧ p.1 < P.x0 + P.W ∧ P.b ≤ p.2 ∧ p.2 < P.b + P.h p.1 :=
  Iff.rfl

/-- The columns of the skyline are disjoint. -/
theorem Sky.cols_disjoint (P : Sky) :
    ((Finset.Ico P.x0 (P.x0 + P.W) : Finset ℤ) : Set ℤ).PairwiseDisjoint
      (fun c => (Finset.Ico P.b (P.b + P.h c)).image (fun y => ((c, y) : Cell))) := by
  intro c1 _ c2 _ hne
  show Disjoint _ _
  rw [Finset.disjoint_left]
  intro p h1 h2
  rw [Finset.mem_image] at h1 h2
  obtain ⟨y1, -, rfl⟩ := h1
  obtain ⟨y2, -, e⟩ := h2
  exact hne (congrArg Prod.fst e).symm

/-- The skyline as a finset: the disjoint union of its columns. -/
def Sky.cellFinset (P : Sky) : Finset Cell :=
  (Finset.Ico P.x0 (P.x0 + P.W)).disjiUnion
    (fun c => (Finset.Ico P.b (P.b + P.h c)).image (fun y => ((c, y) : Cell))) P.cols_disjoint

/-- The set of cells of a skyline equals the coercion of its `Sky.cellFinset`; proved by unfolding the disjoint union over columns and the membership characterisation `Sky.mem_cells_iff`. -/
theorem Sky.cells_eq (P : Sky) : P.cells = ↑P.cellFinset := by
  ext p
  rw [Finset.mem_coe, Sky.cellFinset, Finset.mem_disjiUnion, Sky.mem_cells_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨p.1, Finset.mem_Ico.2 ⟨h1, h2⟩, Finset.mem_image.2 ⟨p.2, Finset.mem_Ico.2 ⟨h3, h4⟩, rfl⟩⟩
  · rintro ⟨c, hc, hp⟩
    rw [Finset.mem_image] at hp
    obtain ⟨y, hy, rfl⟩ := hp
    rw [Finset.mem_Ico] at hc hy
    exact ⟨hc.1, hc.2, hy.1, hy.2⟩

/-- Removing the column `c` from the right part. -/
theorem Sky.colsRight_pred (P : Sky) {c : ℤ} (hc : c < P.x0 + P.W) :
    P.colsRight (c - 1) = (P.h c - 1) + P.colsRight c := by
  unfold Sky.colsRight
  have e : Finset.Ioo (c - 1) (P.x0 + (P.W : ℤ)) = insert c (Finset.Ioo c (P.x0 + (P.W : ℤ))) := by
    ext x
    simp only [Finset.mem_Ioo, Finset.mem_insert]
    omega
  rw [e, Finset.sum_insert]
  simp

/-- `Sky.colsRight` is antitone in the column: if `c ≤ c'` then the walkers strictly right of `c'` are at most those strictly right of `c`, because `Finset.Ioo c' _ ⊆ Finset.Ioo c _`. -/
theorem Sky.colsRight_anti (P : Sky) {c c' : ℤ} (h : c ≤ c') : P.colsRight c' ≤ P.colsRight c := by
  unfold Sky.colsRight
  exact Finset.sum_le_sum_of_subset (Finset.Ioo_subset_Ioo_left h)

/-- The number of walkers `Sky.nW` is the number of walkers strictly right of the column `x0 - 1`, i.e. in all columns of the skyline (`Ico x0 (x0 + W) = Ioo (x0 - 1) (x0 + W)`). -/
theorem Sky.nW_eq (P : Sky) : P.nW = P.colsRight (P.x0 - 1) := by
  unfold Sky.nW Sky.colsRight
  have e : Finset.Ico P.x0 (P.x0 + (P.W : ℤ)) = Finset.Ioo (P.x0 - 1) (P.x0 + (P.W : ℤ)) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_Ioo]
    omega
  rw [e]

/-- The rank of a walker: the walkers right of its column plus its depth from the top. -/
theorem Sky.rank_split (P : Sky) {p : Cell} (hp : p ∈ P.cells) (hb : P.b < p.2) :
    ∃ k : ℕ, P.rank p = P.colsRight p.1 + k ∧ (k : ℤ) = P.b + P.h p.1 - 1 - p.2 ∧
      k + 2 ≤ P.h p.1 := by
  have h' := (Sky.mem_cells_iff P).1 hp
  have e := Int.toNat_of_nonneg (show (0 : ℤ) ≤ P.b + (P.h p.1 : ℤ) - 1 - p.2 by omega)
  refine ⟨(P.b + (P.h p.1 : ℤ) - 1 - p.2).toNat, rfl, e, ?_⟩
  omega

/-- For a walker `p` of the skyline (in the skyline, above the base row `b`), its rank plus one is at most `Sky.colsRight (p.1 - 1)`, the walkers right of the column before its own. -/
theorem Sky.rank_lt_pred (P : Sky) {p : Cell} (hp : p ∈ P.cells) (hb : P.b < p.2) :
    P.rank p + 1 ≤ P.colsRight (p.1 - 1) := by
  obtain ⟨k, hk, hk1, hk2⟩ := P.rank_split hp hb
  have h' := (Sky.mem_cells_iff P).1 hp
  rw [P.colsRight_pred h'.2.1, hk]
  omega

/-- A walker in a column right of `p.1` has a smaller rank. -/
theorem Sky.rank_lt_of_col (P : Sky) {p q : Cell} (hq : q ∈ P.cells) (hqb : P.b < q.2)
    (h : p.1 < q.1) : P.rank q < P.rank p := by
  have h1 := P.rank_lt_pred hq hqb
  have h2 := P.colsRight_anti (show p.1 ≤ q.1 - 1 by omega)
  have h3 : P.colsRight p.1 ≤ P.rank p :=
    show P.colsRight p.1 ≤ P.colsRight p.1 + _ from Nat.le_add_right _ _
  omega

/-- `Sky.lift` is at most `1` for every cell: it is defined as an `if` returning `1` or `0`. -/
theorem Sky.lift_le_one (P : Sky) (p : Cell) : P.lift p ≤ 1 := by
  unfold Sky.lift
  split_ifs <;> omega

/-- `Sky.lift` is nonnegative for every cell: it is defined as an `if` returning `1` or `0`. -/
theorem Sky.lift_nonneg (P : Sky) (p : Cell) : 0 ≤ P.lift p := by
  unfold Sky.lift
  split_ifs <;> omega

/-- No walkers lie strictly right of the last column `x0 + W - 1`: the range `Ioo (x0 + W - 1) (x0 + W)` is empty, so `Sky.colsRight` is `0` there. -/
theorem Sky.colsRight_last (P : Sky) : P.colsRight (P.x0 + P.W - 1) = 0 := by
  unfold Sky.colsRight
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.mem_Ioo] at hx
  omega

/-- The column of a rank: counting `j` columns from the right. -/
theorem Sky.exists_col (P : Sky) {r : ℕ} : ∀ j : ℕ, r < P.colsRight (P.x0 + P.W - 1 - j) →
    ∃ c : ℤ, P.x0 + P.W - j ≤ c ∧ c < P.x0 + P.W ∧ P.colsRight c ≤ r ∧
      r < P.colsRight (c - 1) := by
  intro j
  induction j with
  | zero =>
    intro h
    rw [Nat.cast_zero, sub_zero, P.colsRight_last] at h
    exact absurd h (Nat.not_lt_zero _)
  | succ j ih =>
    intro h
    by_cases hj : r < P.colsRight (P.x0 + P.W - 1 - j)
    · obtain ⟨c, h1, h2, h3, h4⟩ := ih hj
      exact ⟨c, by omega, h2, h3, h4⟩
    · refine ⟨P.x0 + P.W - 1 - j, by omega, by omega, by omega, ?_⟩
      rw [show P.x0 + (P.W : ℤ) - 1 - j - 1 = P.x0 + P.W - 1 - ((j + 1 : ℕ) : ℤ) by omega]
      exact h

/-- A skyline is finite. -/
theorem Sky.finite (P : Sky) : P.cells.Finite := by
  rw [P.cells_eq]
  exact P.cellFinset.finite_toSet

/-- A well-formed skyline has `W` base cells and `nW` walkers. -/
theorem Sky.ncard_eq (P : Sky) (hP : P.Good) : P.cells.ncard = P.W + P.nW := by
  rw [P.cells_eq, Set.ncard_coe_finset, Sky.cellFinset, Finset.card_disjiUnion]
  have hc : ∀ c ∈ Finset.Ico P.x0 (P.x0 + P.W),
      ((Finset.Ico P.b (P.b + P.h c)).image (fun y => (c, y))).card = 1 + (P.h c - 1) := by
    intro c hc
    rw [Finset.mem_Ico] at hc
    have hpos := hP.2 c hc.1 hc.2
    rw [Finset.card_image_of_injective, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]
    · omega
    · intro y1 y2 hy
      simpa using hy
  rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, Finset.sum_const, Int.card_Ico,
    add_sub_cancel_left, Int.toNat_natCast, smul_eq_mul, mul_one]
  rfl

/-- Ranks of walkers are below `nW`. -/
theorem Sky.rank_lt (P : Sky) {p : Cell} (hp : p ∈ P.cells) (hb : P.b < p.2) :
    P.rank p < P.nW := by
  have h' := (Sky.mem_cells_iff P).1 hp
  have h1 := P.rank_lt_pred hp hb
  have h2 := P.colsRight_anti (show P.x0 - 1 ≤ p.1 - 1 by omega)
  rw [P.nW_eq]
  omega

/-- Distinct walkers have distinct ranks. -/
theorem Sky.rank_inj (P : Sky) {p q : Cell} (hp : p ∈ P.cells) (hq : q ∈ P.cells)
    (hpb : P.b < p.2) (hqb : P.b < q.2) (h : P.rank p = P.rank q) : p = q := by
  rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
  · have := P.rank_lt_of_col hq hqb hlt
    omega
  · obtain ⟨kp, hp1, hp2, -⟩ := P.rank_split hp hpb
    obtain ⟨kq, hq1, hq2, -⟩ := P.rank_split hq hqb
    rw [hp1, hq1, heq] at h
    rw [heq] at hp2
    have h2 : p.2 = q.2 := by omega
    exact Prod.ext heq h2
  · have := P.rank_lt_of_col hp hpb hgt
    omega

/-- Every rank below `nW` is taken by a walker. -/
theorem Sky.rank_surj (P : Sky) {r : ℕ} (hr : r < P.nW) :
    ∃ p ∈ P.cells, P.b < p.2 ∧ P.rank p = r := by
  rw [P.nW_eq] at hr
  obtain ⟨c, h1, h2, h3, h4⟩ := P.exists_col (r := r) P.W
    (by rw [show P.x0 + (P.W : ℤ) - 1 - (P.W : ℤ) = P.x0 - 1 by ring]; exact hr)
  have hpred := P.colsRight_pred h2
  refine ⟨(c, P.b + P.h c - 1 - ((r - P.colsRight c : ℕ) : ℤ)), ?_, ?_, ?_⟩
  · exact (⟨by omega, h2, by omega, by omega⟩ : P.x0 ≤ c ∧ c < P.x0 + P.W ∧
      P.b ≤ P.b + P.h c - 1 - ((r - P.colsRight c : ℕ) : ℤ) ∧
      P.b + P.h c - 1 - ((r - P.colsRight c : ℕ) : ℤ) < P.b + P.h c)
  · show P.b < P.b + P.h c - 1 - ((r - P.colsRight c : ℕ) : ℤ)
    omega
  · show P.colsRight c +
      (P.b + (P.h c : ℤ) - 1 - (P.b + P.h c - 1 - ((r - P.colsRight c : ℕ) : ℤ))).toNat = r
    rw [show P.b + (P.h c : ℤ) - 1 - (P.b + P.h c - 1 - ((r - P.colsRight c : ℕ) : ℤ))
      = ((r - P.colsRight c : ℕ) : ℤ) by ring, Int.toNat_natCast]
    omega

/-- The walker below a walker (not on the base row) has the next rank. -/
theorem Sky.rank_below (P : Sky) {p : Cell} (hp : p ∈ P.cells) (hb : P.b + 1 < p.2) :
    (p.1, p.2 - 1) ∈ P.cells ∧ P.rank (p.1, p.2 - 1) = P.rank p + 1 := by
  have h' := (Sky.mem_cells_iff P).1 hp
  have hmem : (p.1, p.2 - 1) ∈ P.cells :=
    (⟨h'.1, h'.2.1, by omega, by omega⟩ : P.x0 ≤ p.1 ∧ p.1 < P.x0 + P.W ∧ P.b ≤ p.2 - 1 ∧
      p.2 - 1 < P.b + P.h p.1)
  refine ⟨hmem, ?_⟩
  obtain ⟨k, hk1, hk2, -⟩ := P.rank_split hp (by omega)
  obtain ⟨k', hk1', hk2', -⟩ := P.rank_split hmem (show P.b < p.2 - 1 by omega)
  dsimp only at hk1' hk2'
  rw [hk1', hk1]
  omega

/-- A walker of larger rank is in a column further left, or lower in the same column. -/
theorem Sky.rank_order (P : Sky) {p q : Cell} (hp : p ∈ P.cells) (hq : q ∈ P.cells)
    (hpb : P.b < p.2) (hqb : P.b < q.2) (h : P.rank p < P.rank q) :
    q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2) := by
  rcases lt_trichotomy q.1 p.1 with hlt | heq | hgt
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    obtain ⟨kp, hp1, hp2, -⟩ := P.rank_split hp hpb
    obtain ⟨kq, hq1, hq2, -⟩ := P.rank_split hq hqb
    rw [hp1, hq1, heq] at h
    rw [heq] at hq2
    omega
  · have := P.rank_lt_of_col hq hqb hgt
    omega

/-- `x - y` grows by at most one per rank: for walkers `q` before `p`,
`(p.1 - p.2) - (q.1 - q.2) ≤ rank p - rank q`. -/
theorem Sky.phi_le (P : Sky) {p q : Cell} (hp : p ∈ P.cells) (hq : q ∈ P.cells)
    (hpb : P.b < p.2) (hqb : P.b < q.2) (h : P.rank q ≤ P.rank p) :
    (p.1 - p.2) - (q.1 - q.2) ≤ (P.rank p : ℤ) - P.rank q := by
  obtain ⟨kp, hp1, hp2, -⟩ := P.rank_split hp hpb
  obtain ⟨kq, hq1, hq2, -⟩ := P.rank_split hq hqb
  have h'q := (Sky.mem_cells_iff P).1 hq
  rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
  · have a1 := P.colsRight_anti (show p.1 ≤ q.1 - 1 by omega)
    have a2 := P.colsRight_pred h'q.2.1
    rw [hp1, hq1]
    push_cast
    omega
  · rw [hp1, hq1]
    rw [heq] at hp2 ⊢
    push_cast
    omega
  · have := P.rank_lt_of_col hp hpb hgt
    omega

/-- Walkers keep their distance in `x - y`: a walker `q` of smaller rank than `p` is ahead of `p`
by at least `7 (rank p - rank q) - 1` at every time (`Sky.psi`, as integers). -/
theorem Sky.psi_gap (P : Sky) {p q : Cell} (hp : p ∈ P.cells) (hq : q ∈ P.cells)
    (hpb : P.b < p.2) (hqb : P.b < q.2) (h : P.rank q < P.rank p) (t : ℕ) :
    P.psi p t + 7 * ((P.rank p : ℤ) - P.rank q) - 1 ≤ P.psi q t := by
  have hphi := P.phi_le hp hq hpb hqb h.le
  have l1 := P.lift_le_one p
  have l2 := P.lift_nonneg q
  unfold Sky.psi Sky.dep
  push_cast
  omega

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain
