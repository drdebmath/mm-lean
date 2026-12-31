module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.Certificate

@[expose] public section

/-! Bramas2026AsyncGrid, §4.2; supplementary thin-grid cases (GR4). -/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

/-!
## Status

Three robots with two colours and the designated lights `A, A, B` (`a2Lights`) explore every
grid with a side at most two, under every fair round (SSYNC) schedule and every choice of
oriented frames (`Explores`). Bramas2026AsyncGrid §2 p.3 quantifies over grids with at least as
many lines and columns as robots, so these grids are outside the paper (engine finding GR4); the
protocols below are supplementary constructions, not the paper's algorithm.

| case | Lean name | status |
|---|---|---|
| `a * b ≤ 3`: stationary cover | `a2Cover` | PROVED |
| one row, `m + 4` columns: the `A, A, B` train | `lineExplores` | PROVED |
| two rows, `m + 2` columns: the boundary cycle | `w2Explores` | PROVED |
| one column / two columns: a quarter turn of the grid | `explores_qTurn` | PROVED |
| all grids with a side at most two | `a2Thin` | PROVED |

*The line.* The robots form a train on consecutive nodes. In each configuration of the cycle
`LSt` exactly one robot is enabled (`LSt.en`); the head `B` steps away from the two `A`s, then
the middle `A`, then the rear `A`; at the wall the head turns `A`, and the `A` at the other end
with a free outward node turns `B` (`LSt.nxt`). The rule reads only colours and the visible
nodes at distance one and two, so it does not use chirality.

*Two rows.* Every node lies on the boundary cycle; a robot steps in the unique direction `d`
with `d` visible and its right-hand neighbour `qRotInv d` invisible (needs chirality); lights
and the other robots are ignored, and robot `0` alone visits every node infinitely often.

Fairness gives progress through `iterate_reach`: a sequence that moves by `f` whenever its
enabled robot is activated reaches every iterate of `f`.
-/

/-- The four unit vectors, in local names. -/
def uDirs : List (ℤ × ℤ) := [(1, 0), (0, 1), (-1, 0), (0, -1)]

open MobilityMatters.Assemble.GridEgo in
theorem mem_uDirs {v : ℤ × ℤ} (h : mNorm v = 1) : v ∈ uDirs := by
  obtain ⟨x, y⟩ := v
  simp only [mNorm] at h
  simp only [uDirs, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false]
  omega

open MobilityMatters.Assemble.GridEgo in
theorem mNorm_of_mem_uDirs {v : ℤ × ℤ} (h : v ∈ uDirs) : mNorm v = 1 := by
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with h | h | h | h <;> subst h <;> rfl

theorem findSome_unique {α β : Type*} [DecidableEq α] (l : List α) (g : α → Option β)
    (d0 : α) (o : β) (hd : d0 ∈ l) (hg : ∀ d ∈ l, g d = if d = d0 then some o else none) :
    l.findSome? g = some o := by
  induction l with
  | nil => simp at hd
  | cons x l ih =>
    rw [List.findSome?_cons]
    by_cases hx : x = d0
    · rw [hg x (by simp), ite_eq_left hx]
    · rw [hg x (by simp), ite_eq_right hx]
      exact ih (by simpa [Ne.symm hx] using hd) (fun d h => hg d (by simp [h]))

open MobilityMatters.Assemble.GridEgo in
/-- A choice among the local unit directions that holds for exactly one global direction. -/
theorem select_eq {β : Type*} (f : GFrame) (g : ℤ × ℤ → Option β) (u0 : ℤ × ℤ)
    (hu0 : mNorm u0 = 1) (o : β)
    (hg : ∀ u, mNorm u = 1 → g (f.fwd u) = if u = u0 then some o else none) :
    uDirs.findSome? g = some o := by
  refine findSome_unique _ _ (f.fwd u0) o (mem_uDirs (by rw [GFrame.mNorm_fwd, hu0])) ?_
  intro d hd
  have hb : mNorm (f.bwd d) = 1 := by
    rw [← GFrame.mNorm_fwd f, GFrame.fwd_bwd]; exact mNorm_of_mem_uDirs hd
  have := hg _ hb
  rw [GFrame.fwd_bwd] at this
  rw [this]
  by_cases h : f.bwd d = u0
  · rw [ite_eq_left h, ite_eq_left (by rw [← h, GFrame.fwd_bwd])]
  · rw [ite_eq_right h, ite_eq_right]
    intro h'; apply h; rw [h', GFrame.bwd_fwd]

open MobilityMatters.Assemble.GridEgo in
theorem select_none {β : Type*} (f : GFrame) (g : ℤ × ℤ → Option β)
    (hg : ∀ u, mNorm u = 1 → g (f.fwd u) = none) : uDirs.findSome? g = none := by
  rw [List.findSome?_eq_none_iff]
  intro d hd
  have hb : mNorm (f.bwd d) = 1 := by
    rw [← GFrame.mNorm_fwd f, GFrame.fwd_bwd]; exact mNorm_of_mem_uDirs hd
  have := hg _ hb
  rwa [GFrame.fwd_bwd] at this

theorem filter_map_fin3 {β : Type*} (P : Fin 3 → Prop) {inst : DecidablePred P} (g : Fin 3 → β) :
    ((Finset.univ.filter P).val).map g =
      (@ite _ (P 0) (Classical.propDecidable _) {g 0} 0) +
      (@ite _ (P 1) (Classical.propDecidable _) {g 1} 0) +
      (@ite _ (P 2) (Classical.propDecidable _) {g 2} 0) := by
  by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> by_cases h2 : P 2 <;>
    simp [Finset.filter, Fin.univ_succ, h0, h1, h2, Multiset.filter_singleton]

open MobilityMatters.Assemble.GridEgo in
theorem view_colours {a b k : ℕ} {C : Type*} (adv : Fin k → GFrame)
    (c : Fin k → (Fin a × Fin b) × C) (i : Fin k) (u : ℤ × ℤ) :
    (egoView a b 2 adv c i).colours ((adv i).fwd u) =
      ((Finset.univ.filter fun j => mNorm (gAx (c j).1 - gAx (c i).1) ≤ 2 ∧
        gAx (c j).1 - gAx (c i).1 = u).val).map (fun j => (c j).2) := by
  simp only [egoView, (adv i).fwd_injective.eq_iff]

open MobilityMatters.Assemble.GridEgo in
theorem view_visible {a b k : ℕ} {C : Type*} (adv : Fin k → GFrame)
    (c : Fin k → (Fin a × Fin b) × C) (i : Fin k) (u : ℤ × ℤ) :
    (adv i).fwd u ∈ (egoView a b 2 adv c i).visible ↔
      ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (c i).1) ≤ 2 ∧ gAx w - gAx (c i).1 = u := by
  simp only [egoView, Set.mem_ofPred_eq, (adv i).fwd_injective.eq_iff]

open MobilityMatters.Assemble.GridEgo in
theorem ego_move_step {a b φ k : ℕ} {C : Type*} (adv : Fin k → GFrame)
    (c : Fin k → (Fin a × Fin b) × C) (i : Fin k) (u : ℤ × ℤ) (w : Fin a × Fin b)
    (hw : gAx w - gAx (c i).1 = u) (hu : mNorm u = 1) :
    (egoSystem a b φ C k).move adv c i (.step ((adv i).fwd u)) = w := by
  show (if h : _ then _ else _) = w
  have hex : ∃ w' : Fin a × Fin b, mNorm (gAx w' - gAx (c i).1) = 1 ∧
      (adv i).fwd (gAx w' - gAx (c i).1) = (adv i).fwd u := ⟨w, by rw [hw, hu], by rw [hw]⟩
  rw [dite_eq_left hex]
  have hs := Classical.choose_spec hex
  apply gAx_injective
  have := (adv i).fwd_injective hs.2
  have h2 := this.trans hw.symm
  simpa using h2

open Classical in
/-- A sequence that moves by `f` exactly when its enabled robot is activated: under a fair
schedule it reaches every iterate of `f`. -/
theorem iterate_reach {α ι : Type*} (X : ℕ → α) (σ : ℕ → Set ι)
    (hσ : ∀ r t, ∃ t' ≥ t, r ∈ σ t') (en : α → ι) (f : α → α)
    (hX : ∀ t, X (t + 1) = if en (X t) ∈ σ t then f (X t) else X t) :
    ∀ k T, ∃ t ≥ T, X t = f^[k] (X T) := by
  have one : ∀ t, ∃ t' ≥ t, X t' = f (X t) := by
    intro t
    obtain ⟨t1, ht1, hr⟩ := hσ (en (X t)) t
    have key : ∀ m s, s + m = t1 → t ≤ s → X s = X t → ∃ t' ≥ t, X t' = f (X t) := by
      intro m
      induction m with
      | zero =>
        intro s hs hts hX'
        refine ⟨s + 1, by omega, ?_⟩
        rw [hX s, hX', ite_eq_left (by rw [show s = t1 by omega]; exact hr)]
      | succ m ih =>
        intro s hs hts hX'
        by_cases ha : en (X s) ∈ σ s
        · exact ⟨s + 1, by omega, by rw [hX s, ite_eq_left ha, hX']⟩
        · exact ih (s + 1) (by omega) (by omega) (by rw [hX s, ite_eq_right ha, hX'])
    exact key (t1 - t) t (by omega) le_rfl rfl
  intro k
  induction k with
  | zero => intro T; exact ⟨T, le_rfl, rfl⟩
  | succ k ih =>
    intro T
    obtain ⟨t, ht, hXt⟩ := ih T
    obtain ⟨t', ht', hXt'⟩ := one t
    exact ⟨t', by omega, by rw [hXt', hXt, Function.iterate_succ_apply']⟩

open MobilityMatters.Assemble.GridEgo in
theorem view_colours_zero {a b k : ℕ} {C : Type*} (adv : Fin k → GFrame)
    (c : Fin k → (Fin a × Fin b) × C) (i : Fin k) :
    (egoView a b 2 adv c i).colours 0 =
      ((Finset.univ.filter fun j => mNorm (gAx (c j).1 - gAx (c i).1) ≤ 2 ∧
        gAx (c j).1 - gAx (c i).1 = 0).val).map (fun j => (c j).2) := by
  have h := view_colours adv c i 0
  rwa [GFrame.fwd_zero] at h

/-! ## The line -/

/-- Node `y` of the line with one row and `m + 4` columns. -/
def lnode (m y : ℕ) : Fin 1 × Fin (m + 4) := (0, ⟨min y (m + 3), by omega⟩)

open MobilityMatters.Assemble.GridEgo in
theorem gAx_lnode {m y : ℕ} (h : y ≤ m + 3) : gAx (lnode m y) = (0, (y : ℤ)) := by
  simp [gAx, lnode, min_eq_left h]

open MobilityMatters.Assemble.GridEgo in
theorem line_visible {m y : ℕ} (_hy : y ≤ m + 3) (x d : ℤ) :
    (∃ w : Fin 1 × Fin (m + 4), mNorm (gAx w - (0, (y : ℤ))) ≤ 2 ∧ gAx w - (0, (y : ℤ)) = (x, d))
      ↔ x = 0 ∧ 0 ≤ (y : ℤ) + d ∧ (y : ℤ) + d ≤ m + 3 ∧ d.natAbs ≤ 2 := by
  constructor
  · rintro ⟨⟨w1, w2⟩, h1, h2⟩
    have hw1 : w1.val = 0 := by omega
    simp only [gAx, hw1, Prod.mk_sub_mk, Prod.mk.injEq, mNorm] at h1 h2
    obtain ⟨h2a, h2b⟩ := h2
    have := w2.isLt
    refine ⟨by simpa using h2a.symm, by omega, by omega, ?_⟩
    rw [← h2b]; simp at h1; omega
  · rintro ⟨hx, h0, h1, h2⟩
    refine ⟨(0, ⟨((y : ℤ) + d).toNat, by omega⟩), ?_, ?_⟩
    · simp only [gAx, Prod.mk_sub_mk, mNorm]; simp; omega
    · simp only [gAx, Prod.mk_sub_mk, Prod.mk.injEq]; subst hx; constructor <;> simp
      all_goals omega

open MobilityMatters.Assemble.GridEgo in
theorem line_visible' {m y : ℕ} (hy : y ≤ m + 3) (u : ℤ × ℤ) :
    (∃ w : Fin 1 × Fin (m + 4), mNorm (gAx w - (0, (y : ℤ))) ≤ 2 ∧ gAx w - (0, (y : ℤ)) = u)
      ↔ u.1 = 0 ∧ 0 ≤ (y : ℤ) + u.2 ∧ (y : ℤ) + u.2 ≤ m + 3 ∧ u.2.natAbs ≤ 2 :=
  line_visible hy u.1 u.2

/-- The line program: the leader/follower train. -/
noncomputable def lineAct (v : MobilityMatters.Graphs.HopView (ℤ × ℤ) (Fin 2)) (d : ℤ × ℤ) :
    Option (Fin 2 × MobilityMatters.Graphs.RobotAct (ℤ × ℤ)) :=
  open Classical in
  if v.colours 0 = {1} ∧ v.colours (-d) = {0} ∧ v.colours (-d + -d) = {0} then
    (if d ∈ v.visible then some (1, .step d) else some (0, .stay))
  else if v.colours 0 = {0} ∧ v.colours (-d) = {0} ∧ v.colours d = 0 ∧
      v.colours (d + d) = {1} then some (0, .step d)
  else if v.colours 0 = {0} ∧ v.colours d = 0 ∧ v.colours (d + d) = {0} ∧
      v.colours (-d) = 0 then some (0, .step d)
  else if v.colours 0 = {0} ∧ v.colours d = {0} ∧ v.colours (d + d) = {0} ∧
      v.colours (-d) = 0 ∧ -d ∈ v.visible then some (1, .stay)
  else none

open Classical in
/-- The rule of the line. -/
noncomputable def lineRule : Rule 2 := fun v =>
  (uDirs.findSome? (lineAct v)).getD ((if v.colours 0 = {1} then 1 else 0), .stay)

inductive LSt
  | r0 (p : ℕ) | r1 (p : ℕ) | r2 (p : ℕ) | wr | l0 (q : ℕ) | l1 (h : ℕ) | l2 (h : ℕ) | wl

def LSt.ok (m : ℕ) : LSt → Prop
  | r0 p => p ≤ m + 1 | r1 p => p ≤ m | r2 p => p ≤ m | wr => True
  | l0 q => q ≤ m + 1 | l1 h => h ≤ m | l2 h => h ≤ m | wl => True

def LSt.ys (m : ℕ) : LSt → Fin 3 → ℕ
  | r0 p => ![p, p + 1, p + 2] | r1 p => ![p, p + 1, p + 3] | r2 p => ![p, p + 2, p + 3]
  | wr => ![m + 1, m + 2, m + 3]
  | l0 q => ![q, q + 1, q + 2] | l1 h => ![h, h + 2, h + 3] | l2 h => ![h, h + 1, h + 3]
  | wl => ![0, 1, 2]

def LSt.lt : LSt → Fin 3 → Fin 2
  | r0 _ | r1 _ | r2 _ => ![0, 0, 1]
  | wr | wl => ![0, 0, 0]
  | l0 _ | l1 _ | l2 _ => ![1, 0, 0]

def LSt.nxt (m : ℕ) : LSt → LSt
  | r0 p => if p ≤ m then r1 p else wr
  | r1 p => r2 p
  | r2 p => r0 (p + 1)
  | wr => l0 (m + 1)
  | l0 0 => wl
  | l0 (q + 1) => l1 q
  | l1 h => l2 h
  | l2 h => l0 h
  | wl => r0 0

def LSt.en : LSt → Fin 3
  | r0 _ => 2 | r1 _ => 1 | r2 _ => 0 | wr => 0 | l0 _ => 0 | l1 _ => 1 | l2 _ => 2 | wl => 2

def LSt.pos (m : ℕ) (s : LSt) : Fin 3 → (Fin 1 × Fin (m + 4)) × Fin 2 :=
  fun i => (lnode m (s.ys m i), s.lt i)

theorem LSt.ys_le {m : ℕ} {s : LSt} (hs : s.ok m) (j : Fin 3) : s.ys m j ≤ m + 3 := by
  cases s <;> simp only [LSt.ok] at hs <;> fin_cases j <;> simp [LSt.ys] <;> omega

open MobilityMatters.Assemble.GridEgo in
theorem LSt.gAx_pos {m : ℕ} {s : LSt} (hs : s.ok m) (j : Fin 3) :
    gAx (s.pos m j).1 = (0, ((s.ys m j : ℕ) : ℤ)) := gAx_lnode (LSt.ys_le hs j)

open MobilityMatters.Assemble.GridEgo in
theorem LSt.visible_pos {m : ℕ} {s : LSt} (hs : s.ok m) (i : Fin 3) (u : ℤ × ℤ) :
    (∃ w : Fin 1 × Fin (m + 4), mNorm (gAx w - gAx (s.pos m i).1) ≤ 2 ∧
      gAx w - gAx (s.pos m i).1 = u) ↔
      u.1 = 0 ∧ 0 ≤ ((s.ys m i : ℕ) : ℤ) + u.2 ∧ ((s.ys m i : ℕ) : ℤ) + u.2 ≤ m + 3 ∧
        u.2.natAbs ≤ 2 := by
  rw [LSt.gAx_pos hs]; exact line_visible' (LSt.ys_le hs i) u

/-- The direction of travel of the train. -/
def LSt.dir : LSt → ℤ
  | r0 _ | r1 _ | r2 _ | wr => 1
  | l0 _ | l1 _ | l2 _ | wl => -1

open MobilityMatters.Assemble.GridEgo in
theorem LSt.lineAct_r0 {m : ℕ} {p : ℕ} (hp : p ≤ m) (adv : Fin 3 → GFrame) (i : Fin 3)
    (u : ℤ × ℤ) (hu : mNorm u = 1) :
    lineAct (egoView 1 (m + 4) 2 adv ((LSt.r0 p).pos m) i) ((adv i).fwd u) =
      if i = (LSt.r0 p).en ∧ u = (0, (LSt.r0 p).dir) then
        some (((LSt.r0 p).nxt m).lt i,
          if ((LSt.r0 p).nxt m).ys m i = (LSt.r0 p).ys m i then .stay else .step ((adv i).fwd u))
      else none := by
  have hs : (LSt.r0 p).ok m := by simp only [LSt.ok]; omega
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [lineAct, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible]
  simp only [LSt.visible_pos hs]
  simp only [LSt.gAx_pos hs]
  simp only [filter_map_fin3]
  fin_cases i <;> rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [LSt.pos, LSt.ys, LSt.lt, LSt.en, LSt.dir, LSt.nxt, hp, Prod.ext_iff, mNorm]
  all_goals omega

open MobilityMatters.Assemble.GridEgo in
theorem LSt.lineAct_r0w {m : ℕ}  (adv : Fin 3 → GFrame) (i : Fin 3)
    (u : ℤ × ℤ) (hu : mNorm u = 1) :
    lineAct (egoView 1 (m + 4) 2 adv ((LSt.r0 (m + 1)).pos m) i) ((adv i).fwd u) =
      if i = (LSt.r0 (m + 1)).en ∧ u = (0, (LSt.r0 (m + 1)).dir) then
        some (((LSt.r0 (m + 1)).nxt m).lt i,
          if ((LSt.r0 (m + 1)).nxt m).ys m i = (LSt.r0 (m + 1)).ys m i then .stay else .step ((adv i).fwd u))
      else none := by
  have hs : (LSt.r0 (m + 1)).ok m := by simp only [LSt.ok]; omega
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [lineAct, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible]
  simp only [LSt.visible_pos hs]
  simp only [LSt.gAx_pos hs]
  simp only [filter_map_fin3]
  fin_cases i <;> rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [LSt.pos, LSt.ys, LSt.lt, LSt.en, LSt.dir, LSt.nxt, Prod.ext_iff, mNorm]
  all_goals omega

open MobilityMatters.Assemble.GridEgo in
theorem LSt.lineAct_r1 {m : ℕ} {p : ℕ} (hp : p ≤ m) (adv : Fin 3 → GFrame) (i : Fin 3)
    (u : ℤ × ℤ) (hu : mNorm u = 1) :
    lineAct (egoView 1 (m + 4) 2 adv ((LSt.r1 p).pos m) i) ((adv i).fwd u) =
      if i = (LSt.r1 p).en ∧ u = (0, (LSt.r1 p).dir) then
        some (((LSt.r1 p).nxt m).lt i,
          if ((LSt.r1 p).nxt m).ys m i = (LSt.r1 p).ys m i then .stay else .step ((adv i).fwd u))
      else none := by
  have hs : (LSt.r1 p).ok m := by simp only [LSt.ok]; omega
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [lineAct, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible]
  simp only [LSt.visible_pos hs]
  simp only [LSt.gAx_pos hs]
  simp only [filter_map_fin3]
  fin_cases i <;> rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [LSt.pos, LSt.ys, LSt.lt, LSt.en, LSt.dir, LSt.nxt, Prod.ext_iff, mNorm]

open MobilityMatters.Assemble.GridEgo in
theorem LSt.lineAct_r2 {m : ℕ} {p : ℕ} (hp : p ≤ m) (adv : Fin 3 → GFrame) (i : Fin 3)
    (u : ℤ × ℤ) (hu : mNorm u = 1) :
    lineAct (egoView 1 (m + 4) 2 adv ((LSt.r2 p).pos m) i) ((adv i).fwd u) =
      if i = (LSt.r2 p).en ∧ u = (0, (LSt.r2 p).dir) then
        some (((LSt.r2 p).nxt m).lt i,
          if ((LSt.r2 p).nxt m).ys m i = (LSt.r2 p).ys m i then .stay else .step ((adv i).fwd u))
      else none := by
  have hs : (LSt.r2 p).ok m := by simp only [LSt.ok]; omega
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [lineAct, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible]
  simp only [LSt.visible_pos hs]
  simp only [LSt.gAx_pos hs]
  simp only [filter_map_fin3]
  fin_cases i <;> rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [LSt.pos, LSt.ys, LSt.lt, LSt.en, LSt.dir, LSt.nxt, Prod.ext_iff, mNorm]

open MobilityMatters.Assemble.GridEgo in
theorem LSt.lineAct_wr {m : ℕ}  (adv : Fin 3 → GFrame) (i : Fin 3)
    (u : ℤ × ℤ) (hu : mNorm u = 1) :
    lineAct (egoView 1 (m + 4) 2 adv ((LSt.wr).pos m) i) ((adv i).fwd u) =
      if i = (LSt.wr).en ∧ u = (0, (LSt.wr).dir) then
        some (((LSt.wr).nxt m).lt i,
          if ((LSt.wr).nxt m).ys m i = (LSt.wr).ys m i then .stay else .step ((adv i).fwd u))
      else none := by
  have hs : (LSt.wr).ok m := by simp only [LSt.ok]
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [lineAct, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible]
  simp only [LSt.visible_pos hs]
  simp only [LSt.gAx_pos hs]
  simp only [filter_map_fin3]
  fin_cases i <;> rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [LSt.pos, LSt.ys, LSt.lt, LSt.en, LSt.dir, LSt.nxt, Prod.ext_iff, mNorm]

open MobilityMatters.Assemble.GridEgo in
theorem LSt.lineAct_l0 {m : ℕ} {q : ℕ} (hq : q ≤ m) (adv : Fin 3 → GFrame) (i : Fin 3)
    (u : ℤ × ℤ) (hu : mNorm u = 1) :
    lineAct (egoView 1 (m + 4) 2 adv ((LSt.l0 (q + 1)).pos m) i) ((adv i).fwd u) =
      if i = (LSt.l0 (q + 1)).en ∧ u = (0, (LSt.l0 (q + 1)).dir) then
        some (((LSt.l0 (q + 1)).nxt m).lt i,
          if ((LSt.l0 (q + 1)).nxt m).ys m i = (LSt.l0 (q + 1)).ys m i then .stay else .step ((adv i).fwd u))
      else none := by
  have hs : (LSt.l0 (q + 1)).ok m := by simp only [LSt.ok]; omega
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [lineAct, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible]
  simp only [LSt.visible_pos hs]
  simp only [LSt.gAx_pos hs]
  simp only [filter_map_fin3]
  fin_cases i <;> rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [LSt.pos, LSt.ys, LSt.lt, LSt.en, LSt.dir, LSt.nxt, Prod.ext_iff, mNorm]
  all_goals omega

open MobilityMatters.Assemble.GridEgo in
theorem LSt.lineAct_l0w {m : ℕ}  (adv : Fin 3 → GFrame) (i : Fin 3)
    (u : ℤ × ℤ) (hu : mNorm u = 1) :
    lineAct (egoView 1 (m + 4) 2 adv ((LSt.l0 0).pos m) i) ((adv i).fwd u) =
      if i = (LSt.l0 0).en ∧ u = (0, (LSt.l0 0).dir) then
        some (((LSt.l0 0).nxt m).lt i,
          if ((LSt.l0 0).nxt m).ys m i = (LSt.l0 0).ys m i then .stay else .step ((adv i).fwd u))
      else none := by
  have hs : (LSt.l0 0).ok m := by simp only [LSt.ok]; omega
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [lineAct, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible]
  simp only [LSt.visible_pos hs]
  simp only [LSt.gAx_pos hs]
  simp only [filter_map_fin3]
  fin_cases i <;> rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [LSt.pos, LSt.ys, LSt.lt, LSt.en, LSt.dir, LSt.nxt, Prod.ext_iff, mNorm]

open MobilityMatters.Assemble.GridEgo in
theorem LSt.lineAct_l1 {m : ℕ} {h : ℕ} (hh : h ≤ m) (adv : Fin 3 → GFrame) (i : Fin 3)
    (u : ℤ × ℤ) (hu : mNorm u = 1) :
    lineAct (egoView 1 (m + 4) 2 adv ((LSt.l1 h).pos m) i) ((adv i).fwd u) =
      if i = (LSt.l1 h).en ∧ u = (0, (LSt.l1 h).dir) then
        some (((LSt.l1 h).nxt m).lt i,
          if ((LSt.l1 h).nxt m).ys m i = (LSt.l1 h).ys m i then .stay else .step ((adv i).fwd u))
      else none := by
  have hs : (LSt.l1 h).ok m := by simp only [LSt.ok]; omega
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [lineAct, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible]
  simp only [LSt.visible_pos hs]
  simp only [LSt.gAx_pos hs]
  simp only [filter_map_fin3]
  fin_cases i <;> rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [LSt.pos, LSt.ys, LSt.lt, LSt.en, LSt.dir, LSt.nxt, Prod.ext_iff, mNorm]

open MobilityMatters.Assemble.GridEgo in
theorem LSt.lineAct_l2 {m : ℕ} {h : ℕ} (hh : h ≤ m) (adv : Fin 3 → GFrame) (i : Fin 3)
    (u : ℤ × ℤ) (hu : mNorm u = 1) :
    lineAct (egoView 1 (m + 4) 2 adv ((LSt.l2 h).pos m) i) ((adv i).fwd u) =
      if i = (LSt.l2 h).en ∧ u = (0, (LSt.l2 h).dir) then
        some (((LSt.l2 h).nxt m).lt i,
          if ((LSt.l2 h).nxt m).ys m i = (LSt.l2 h).ys m i then .stay else .step ((adv i).fwd u))
      else none := by
  have hs : (LSt.l2 h).ok m := by simp only [LSt.ok]; omega
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [lineAct, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible]
  simp only [LSt.visible_pos hs]
  simp only [LSt.gAx_pos hs]
  simp only [filter_map_fin3]
  fin_cases i <;> rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [LSt.pos, LSt.ys, LSt.lt, LSt.en, LSt.dir, LSt.nxt, Prod.ext_iff, mNorm]

open MobilityMatters.Assemble.GridEgo in
theorem LSt.lineAct_wl {m : ℕ}  (adv : Fin 3 → GFrame) (i : Fin 3)
    (u : ℤ × ℤ) (hu : mNorm u = 1) :
    lineAct (egoView 1 (m + 4) 2 adv ((LSt.wl).pos m) i) ((adv i).fwd u) =
      if i = (LSt.wl).en ∧ u = (0, (LSt.wl).dir) then
        some (((LSt.wl).nxt m).lt i,
          if ((LSt.wl).nxt m).ys m i = (LSt.wl).ys m i then .stay else .step ((adv i).fwd u))
      else none := by
  have hs : (LSt.wl).ok m := by simp only [LSt.ok]
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [lineAct, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible]
  simp only [LSt.visible_pos hs]
  simp only [LSt.gAx_pos hs]
  simp only [filter_map_fin3]
  fin_cases i <;> rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [LSt.pos, LSt.ys, LSt.lt, LSt.en, LSt.dir, LSt.nxt, Prod.ext_iff, mNorm]

open MobilityMatters.Assemble.GridEgo in
theorem LSt.lineAct_eq {m : ℕ} {s : LSt} (hs : s.ok m) (adv : Fin 3 → GFrame) (i : Fin 3)
    (u : ℤ × ℤ) (hu : mNorm u = 1) :
    lineAct (egoView 1 (m + 4) 2 adv (s.pos m) i) ((adv i).fwd u) =
      if i = s.en ∧ u = (0, s.dir) then
        some ((s.nxt m).lt i, if (s.nxt m).ys m i = s.ys m i then .stay else .step ((adv i).fwd u))
      else none := by
  cases s with
  | r0 p =>
    simp only [LSt.ok] at hs
    rcases (show p ≤ m ∨ p = m + 1 by omega) with hp | rfl
    · exact LSt.lineAct_r0 hp adv i u hu
    · exact LSt.lineAct_r0w adv i u hu
  | r1 p => exact LSt.lineAct_r1 hs adv i u hu
  | r2 p => exact LSt.lineAct_r2 hs adv i u hu
  | wr => exact LSt.lineAct_wr adv i u hu
  | l0 q =>
    cases q with
    | zero => exact LSt.lineAct_l0w adv i u hu
    | succ q => exact LSt.lineAct_l0 (by simp only [LSt.ok] at hs; omega) adv i u hu
  | l1 h => exact LSt.lineAct_l1 hs adv i u hu
  | l2 h => exact LSt.lineAct_l2 hs adv i u hu
  | wl => exact LSt.lineAct_wl adv i u hu

open MobilityMatters.Assemble.GridEgo in
/-- No two robots of the train share a node: a robot reads its own light. -/
theorem LSt.colours_zero {m : ℕ} {s : LSt} (hs : s.ok m) (adv : Fin 3 → GFrame) (i : Fin 3) :
    (egoView 1 (m + 4) 2 adv (s.pos m) i).colours 0 = {s.lt i} := by
  simp only [view_colours_zero]
  simp only [LSt.gAx_pos hs]
  simp only [filter_map_fin3]
  cases s <;> fin_cases i <;> simp [LSt.pos, LSt.ys, LSt.lt, Prod.ext_iff, mNorm]

open MobilityMatters.Assemble.GridEgo in
theorem LSt.mNorm_dir (s : LSt) : mNorm (0, s.dir) = 1 := by cases s <;> rfl

open MobilityMatters.Assemble.GridEgo in
/-- The value of the line rule in every configuration of the cycle. -/
theorem LSt.lineRule_eq {m : ℕ} {s : LSt} (hs : s.ok m) (adv : Fin 3 → GFrame) (i : Fin 3) :
    lineRule (egoView 1 (m + 4) 2 adv (s.pos m) i) =
      if i = s.en then
        ((s.nxt m).lt i,
          if (s.nxt m).ys m i = s.ys m i then .stay else .step ((adv i).fwd (0, s.dir)))
      else (s.lt i, .stay) := by
  by_cases hi : i = s.en
  · rw [ite_eq_left hi]
    have hsel := select_eq (adv i) (lineAct (egoView 1 (m + 4) 2 adv (s.pos m) i)) (0, s.dir)
      (LSt.mNorm_dir s) ((s.nxt m).lt i,
          if (s.nxt m).ys m i = s.ys m i then .stay else .step ((adv i).fwd (0, s.dir)))
      (fun u hu => by
        rw [LSt.lineAct_eq hs adv i u hu]
        by_cases hu0 : u = (0, s.dir)
        · subst hu0; simp [hi]
        · simp [hu0])
    simp only [lineRule, hsel, Option.getD_some]
  · rw [ite_eq_right hi]
    have hsel := select_none (adv i) (lineAct (egoView 1 (m + 4) 2 adv (s.pos m) i))
      (fun u hu => by rw [LSt.lineAct_eq hs adv i u hu]; simp [hi])
    simp only [lineRule, hsel, Option.getD_none, LSt.colours_zero hs]
    have h2 : ∀ x : Fin 2, (if ({x} : Multiset (Fin 2)) = {1} then (1 : Fin 2) else 0) = x := by
      intro x; fin_cases x <;> simp
    rw [h2]

theorem LSt.nxt_ok {m : ℕ} {s : LSt} (hs : s.ok m) : (s.nxt m).ok m := by
  cases s with
  | r0 p => simp only [LSt.nxt]; split_ifs <;> simp_all [LSt.ok]
  | l0 q => cases q <;> simp_all [LSt.nxt, LSt.ok]
  | _ => simp_all [LSt.nxt, LSt.ok] <;> omega

theorem LSt.nxt_other {m : ℕ} {s : LSt} (hs : s.ok m) (i : Fin 3) (hi : i ≠ s.en) :
    (s.nxt m).ys m i = s.ys m i ∧ (s.nxt m).lt i = s.lt i := by
  cases s with
  | r0 p =>
    simp only [LSt.nxt]; split_ifs <;> simp only [LSt.ok] at hs <;>
      fin_cases i <;> simp_all [LSt.ys, LSt.lt, LSt.en] <;> omega
  | l0 q => cases q <;> fin_cases i <;> simp_all [LSt.nxt, LSt.ys, LSt.lt, LSt.en]
  | _ => fin_cases i <;> simp_all [LSt.nxt, LSt.ys, LSt.lt, LSt.en]

theorem LSt.nxt_en {m : ℕ} {s : LSt} (hs : s.ok m) (h : (s.nxt m).ys m s.en ≠ s.ys m s.en) :
    (((s.nxt m).ys m s.en : ℕ) : ℤ) = ((s.ys m s.en : ℕ) : ℤ) + s.dir := by
  cases s with
  | r0 p =>
    simp only [LSt.ok] at hs
    simp only [LSt.nxt] at h ⊢; split_ifs at h ⊢ <;> simp_all [LSt.ys, LSt.en, LSt.dir] <;> omega
  | l0 q => cases q <;> simp_all [LSt.nxt, LSt.ys, LSt.en, LSt.dir]
  | _ => simp_all [LSt.nxt, LSt.ys, LSt.en, LSt.dir] <;> omega

/-- The line algorithm with the light `d` before the first round. -/
noncomputable abbrev lineAlg (m : ℕ) (d : Fin 2) :
    MobilityMatters.Common.Algorithm
      (MobilityMatters.Assemble.GridEgo.egoSystem 1 (m + 4) 2 (Fin 2) 3) (Fin 1) :=
  { init := (0 : Fin 1), initLight := d, compute := fun _ v => (0, lineRule v) }

open MobilityMatters.Assemble.GridEgo in
/-- What the line rule makes a robot of the cycle do: its new node and light. -/
theorem LSt.act_eq {m : ℕ} {s : LSt} (hs : s.ok m) (adv : Fin 3 → GFrame) (i : Fin 3)
    (hi : i = s.en) :
    ((egoSystem 1 (m + 4) 2 (Fin 2) 3).move adv (s.pos m) i
        (lineRule (egoView 1 (m + 4) 2 adv (s.pos m) i)).2,
      (lineRule (egoView 1 (m + 4) 2 adv (s.pos m) i)).1) = (s.nxt m).pos m i := by
  rw [LSt.lineRule_eq hs adv i, ite_eq_left hi]
  subst hi
  by_cases hy : (s.nxt m).ys m s.en = s.ys m s.en
  · rw [ite_eq_left hy]
    show ((s.pos m s.en).1, _) = _
    simp [LSt.pos, hy]
  · rw [ite_eq_right hy]
    simp only [LSt.pos]
    congr 1
    apply ego_move_step
    · rw [LSt.gAx_pos hs, gAx_lnode (LSt.ys_le (LSt.nxt_ok hs) _), LSt.nxt_en hs hy]
      simp
    · exact LSt.mNorm_dir s

open MobilityMatters.Assemble.GridEgo in
theorem LSt.act_other {m : ℕ} {s : LSt} (hs : s.ok m) (adv : Fin 3 → GFrame) (i : Fin 3)
    (hi : i ≠ s.en) :
    ((egoSystem 1 (m + 4) 2 (Fin 2) 3).move adv (s.pos m) i
        (lineRule (egoView 1 (m + 4) 2 adv (s.pos m) i)).2,
      (lineRule (egoView 1 (m + 4) 2 adv (s.pos m) i)).1) = s.pos m i := by
  rw [LSt.lineRule_eq hs adv i, ite_eq_right hi]
  rfl

open Classical MobilityMatters.Common MobilityMatters.Assemble.GridEgo in
/-- One round from a configuration of the cycle: only the enabled robot acts. -/
theorem LSt.round {m : ℕ} {s : LSt} (hs : s.ok m) (S : Set (Fin 3)) (adv : Fin 3 → GFrame)
    (d : Fin 2) :
    step (egoSystem 1 (m + 4) 2 (Fin 2) 3) (lineAlg m d) S adv (fun i => (s.pos m i, 0)) =
      if s.en ∈ S then (fun i => ((s.nxt m).pos m i, 0)) else (fun i => (s.pos m i, 0)) := by
  funext i
  by_cases hi : i ∈ S
  · have h := (show step (egoSystem 1 (m + 4) 2 (Fin 2) 3) (lineAlg m d) S adv
        (fun i => (s.pos m i, 0)) i =
        (((egoSystem 1 (m + 4) 2 (Fin 2) 3).move adv (s.pos m) i
          (lineRule (egoView 1 (m + 4) 2 adv (s.pos m) i)).2,
        (lineRule (egoView 1 (m + 4) 2 adv (s.pos m) i)).1), (0 : Fin 1)) by
      simp only [step, ite_eq_left hi]; rfl)
    rw [h]
    by_cases he : i = s.en
    · rw [ite_eq_left (he ▸ hi), LSt.act_eq hs adv i he]
      rfl
    · rw [LSt.act_other hs adv i he]
      split_ifs
      · obtain ⟨h1, h2⟩ := LSt.nxt_other hs i he
        simp only [LSt.pos, h1, h2]
        rfl
      · rfl
  · rw [step_inactive (egoSystem 1 (m + 4) 2 (Fin 2) 3) (lineAlg m d) S
      (show (egoSystem 1 (m + 4) 2 (Fin 2) 3).Adv from adv) (fun i => (s.pos m i, 0)) hi]
    split_ifs with he
    · have hne : i ≠ s.en := fun h => hi (h ▸ he)
      obtain ⟨h1, h2⟩ := LSt.nxt_other hs i hne
      simp only [LSt.pos, h1, h2]
      rfl
    · rfl

theorem reach_trans {α : Type*} {f : α → α} {a b c : α} (h1 : ∃ k, f^[k] a = b)
    (h2 : ∃ k, f^[k] b = c) : ∃ k, f^[k] a = c := by
  obtain ⟨k1, rfl⟩ := h1
  obtain ⟨k2, rfl⟩ := h2
  exact ⟨k2 + k1, Function.iterate_add_apply f k2 k1 a⟩

theorem LSt.from_r0 (m p : ℕ) :
    ∀ j, p + j ≤ m + 1 → ∃ k, (LSt.nxt m)^[k] (LSt.r0 p) = LSt.r0 (p + j) := by
  intro j
  induction j with
  | zero => intro _; exact ⟨0, rfl⟩
  | succ j ih =>
    intro hj
    refine reach_trans (ih (by omega)) ⟨3, ?_⟩
    have hp : p + j ≤ m := by omega
    simp [Function.iterate_succ, LSt.nxt, hp]
    rfl

theorem LSt.from_l0 (m : ℕ) : ∀ q, ∃ k, (LSt.nxt m)^[k] (LSt.l0 q) = LSt.l0 0 := by
  intro q
  induction q with
  | zero => exact ⟨0, rfl⟩
  | succ q ih => exact reach_trans ⟨3, rfl⟩ ih

theorem LSt.to_start {m : ℕ} {s : LSt} (hs : s.ok m) :
    ∃ k, (LSt.nxt m)^[k] s = LSt.r0 0 := by
  have hl : ∀ q, ∃ k, (LSt.nxt m)^[k] (LSt.l0 q) = LSt.r0 0 :=
    fun q => reach_trans (LSt.from_l0 m q) ⟨2, rfl⟩
  have hr : ∀ p, p ≤ m + 1 → ∃ k, (LSt.nxt m)^[k] (LSt.r0 p) = LSt.r0 0 := by
    intro p hp
    refine reach_trans (LSt.from_r0 m p (m + 1 - p) (by omega)) ?_
    rw [show p + (m + 1 - p) = m + 1 by omega]
    refine reach_trans ⟨2, ?_⟩ (hl (m + 1))
    simp [LSt.nxt]
  cases s with
  | r0 p => exact hr p hs
  | r1 p => exact reach_trans ⟨2, rfl⟩ (hr (p + 1) (by simp only [LSt.ok] at hs; omega))
  | r2 p => exact reach_trans ⟨1, rfl⟩ (hr (p + 1) (by simp only [LSt.ok] at hs; omega))
  | wr => exact reach_trans ⟨1, rfl⟩ (hl (m + 1))
  | l0 q => exact hl q
  | l1 h => exact reach_trans ⟨2, rfl⟩ (hl h)
  | l2 h => exact reach_trans ⟨1, rfl⟩ (hl h)
  | wl => exact ⟨1, rfl⟩

/-- From every configuration of the cycle the train later covers every node. -/
theorem LSt.cover {m : ℕ} {s : LSt} (hs : s.ok m) (y : ℕ) (hy : y ≤ m + 3) :
    ∃ k i, ((LSt.nxt m)^[k] s).ys m i = y := by
  obtain ⟨k1, hk1⟩ := LSt.to_start hs
  obtain ⟨k2, hk2⟩ := LSt.from_r0 m 0 (min y (m + 1)) (by omega)
  refine ⟨k2 + k1, ?_⟩
  rw [Function.iterate_add_apply, hk1, hk2]
  rcases (show y ≤ m + 1 ∨ y = m + 2 ∨ y = m + 3 by omega) with h | rfl | rfl
  · exact ⟨0, by simp [LSt.ys, min_eq_left h]⟩
  · exact ⟨1, by simp [LSt.ys]⟩
  · exact ⟨2, by simp [LSt.ys]⟩

/-- The start of the line: the train `A, A, B` on the first three nodes. -/
def lineStart (m : ℕ) (i : Fin 3) : Fin 1 × Fin (m + 4) := lnode m ((LSt.r0 0).ys m i)

open Classical MobilityMatters.Common MobilityMatters.Assemble.GridEgo in
/-- **The line.** Three robots with lights `A, A, B` explore the line of `m + 4` nodes. -/
theorem lineExplores (m : ℕ) : Explores a2Lights 0 (lineStart m) lineRule := by
  intro e h0 hfair _ v T
  let X : ℕ → LSt := fun t => Nat.rec (LSt.r0 0)
    (fun t x => if x.en ∈ e.sched t then x.nxt m else x) t
  have hX : ∀ t, X (t + 1) = if (X t).en ∈ e.sched t then (X t).nxt m else X t := fun _ => rfl
  have hok : ∀ t, (X t).ok m := by
    intro t
    induction t with
    | zero => show (LSt.r0 0).ok m; simp [LSt.ok]
    | succ t ih => rw [hX]; split_ifs; exacts [LSt.nxt_ok ih, ih]
  have hconf : ∀ t, e.conf t = fun i => ((X t).pos m i, 0) := by
    intro t
    induction t with
    | zero =>
      rw [h0]; funext i
      fin_cases i <;> rfl
    | succ t ih =>
      rw [e.step_eq t, ih, hX]
      exact (LSt.round (hok t) (e.sched t) (e.adv t) 0).trans (by split_ifs <;> rfl)
  obtain ⟨k, i, hk⟩ := LSt.cover (hok T) v.2.val (by have := v.2.isLt; omega)
  obtain ⟨t, ht, hXt⟩ := iterate_reach X e.sched hfair LSt.en (LSt.nxt m) hX k T
  refine ⟨t, ht, i, ?_⟩
  rw [hconf t]
  show lnode m ((X t).ys m i) = v
  rw [hXt, hk]
  obtain ⟨v1, v2⟩ := v
  have hv2 := v2.isLt
  simp only [lnode, Prod.mk.injEq]
  exact ⟨Subsingleton.elim _ _, Fin.ext (by simp; omega)⟩

/-! ## Grids with two rows -/

open MobilityMatters.Assemble.GridEgo in
theorem grid_visible {a b : ℕ} (x y : ℤ) (u : ℤ × ℤ) :
    (∃ w : Fin a × Fin b, mNorm (gAx w - (x, y)) ≤ 2 ∧ gAx w - (x, y) = u) ↔
      mNorm u ≤ 2 ∧ 0 ≤ x + u.1 ∧ x + u.1 < a ∧ 0 ≤ y + u.2 ∧ y + u.2 < b := by
  constructor
  · rintro ⟨⟨w1, w2⟩, h1, rfl⟩
    have := w1.isLt; have := w2.isLt
    simp only [gAx, Prod.mk_sub_mk] at h1 ⊢
    refine ⟨h1, ?_, ?_, ?_, ?_⟩ <;> omega
  · obtain ⟨u1, u2⟩ := u
    rintro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨(⟨(x + u1).toNat, by omega⟩, ⟨(y + u2).toNat, by omega⟩), ?_, ?_⟩
    · have : gAx ((⟨(x + u1).toNat, by omega⟩, ⟨(y + u2).toNat, by omega⟩) : Fin a × Fin b) -
          (x, y) = (u1, u2) := by
        simp only [gAx, Prod.mk_sub_mk, Prod.mk.injEq]; constructor <;> omega
      rw [this]; exact h0
    · simp only [gAx, Prod.mk_sub_mk, Prod.mk.injEq]; constructor <;> omega

open MobilityMatters.Assemble.GridEgo in
theorem qRotInv_fwd {f : GFrame} (hf : f.Oriented) (u : ℤ × ℤ) :
    qRotInv (f.fwd u) = f.fwd (qRotInv u) := by
  have key : ∀ n : ℕ, ∀ v, qRotInv (qRot^[n] v) = qRot^[n] (qRotInv v) := by
    intro n
    induction n with
    | zero => intro v; rfl
    | succ n ih =>
      intro v
      rw [Function.iterate_succ_apply', GFrame.qRotInv_qRot, Function.iterate_succ_apply,
        GFrame.qRot_qRotInv]
  have hm : f.mirror = false := hf
  simp only [GFrame.fwd, hm]
  exact key _ _

open Classical MobilityMatters.Assemble.GridEgo in
/-- Width two: step along the boundary cycle, keeping the outside on the right. -/
noncomputable def w2Act (v : MobilityMatters.Graphs.HopView (ℤ × ℤ) (Fin 2)) (d : ℤ × ℤ) :
    Option (Fin 2 × MobilityMatters.Graphs.RobotAct (ℤ × ℤ)) :=
  if d ∈ v.visible ∧ qRotInv d ∉ v.visible then some (0, .step d) else none

/-- The rule of the grids with two rows (the lights are not used). -/
noncomputable def w2Rule : Rule 2 := fun v => (uDirs.findSome? (w2Act v)).getD (0, .stay)

/-- The successor direction on the boundary cycle of the grid `2 × (m + 2)`. -/
def w2dir (m : ℕ) (x y : ℕ) : ℤ × ℤ :=
  if x = 0 then (if y = 0 then (1, 0) else (0, -1)) else (if y = m + 1 then (-1, 0) else (0, 1))

open MobilityMatters.Assemble.GridEgo in
theorem w2dir_mNorm (m x y : ℕ) : mNorm (w2dir m x y) = 1 := by
  unfold w2dir; split_ifs <;> rfl

open MobilityMatters.Assemble.GridEgo in
theorem w2Act_eq {m : ℕ} {k : ℕ} (adv : Fin k → GFrame)
    (c : Fin k → (Fin 2 × Fin (m + 2)) × Fin 2) (i : Fin k) (hor : (adv i).Oriented) (u : ℤ × ℤ) (hu : mNorm u = 1) :
    w2Act (egoView 2 (m + 2) 2 adv c i) ((adv i).fwd u) =
      if u = w2dir m (c i).1.1.val (c i).1.2.val then some (0, .step ((adv i).fwd u))
      else none := by
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  have hx := (c i).1.1.isLt
  have hy := (c i).1.2.isLt
  simp only [w2Act, qRotInv_fwd hor, view_visible]
  simp only [show gAx (c i).1 = (((c i).1.1.val : ℤ), ((c i).1.2.val : ℤ)) from rfl,
    grid_visible]
  generalize (c i).1.1.val = X at hx ⊢
  generalize (c i).1.2.val = Y at hy ⊢
  rcases hu' with rfl | rfl | rfl | rfl <;>
  · simp only [w2dir, qRotInv, mNorm]
    refine if_congr ?_ rfl rfl
    split_ifs <;> simp <;> omega

open MobilityMatters.Assemble.GridEgo in
theorem w2Rule_eq {m k : ℕ} (adv : Fin k → GFrame) (c : Fin k → (Fin 2 × Fin (m + 2)) × Fin 2)
    (i : Fin k) (hor : (adv i).Oriented) :
    w2Rule (egoView 2 (m + 2) 2 adv c i) =
      (0, .step ((adv i).fwd (w2dir m (c i).1.1.val (c i).1.2.val))) := by
  have hsel := select_eq (adv i) (w2Act (egoView 2 (m + 2) 2 adv c i))
    (w2dir m (c i).1.1.val (c i).1.2.val) (w2dir_mNorm _ _ _)
    (0, .step ((adv i).fwd (w2dir m (c i).1.1.val (c i).1.2.val))) (fun u hu => by
      rw [w2Act_eq adv c i hor u hu]
      by_cases h : u = w2dir m (c i).1.1.val (c i).1.2.val
      · subst h; simp
      · simp [h])
  simp only [w2Rule, hsel, Option.getD_some]

/-- A node of the grid `2 × (m + 2)`. -/
def node2 (m x y : ℕ) : Fin 2 × Fin (m + 2) := (⟨min x 1, by omega⟩, ⟨min y (m + 1), by omega⟩)

/-- The successor on the boundary cycle of the grid `2 × (m + 2)`. -/
def w2succ (m : ℕ) (p : Fin 2 × Fin (m + 2)) : Fin 2 × Fin (m + 2) :=
  if p.1.val = 0 then (if p.2.val = 0 then node2 m 1 0 else node2 m 0 (p.2.val - 1))
  else (if p.2.val = m + 1 then node2 m 0 (m + 1) else node2 m 1 (p.2.val + 1))

open MobilityMatters.Assemble.GridEgo in
theorem w2succ_sub (m : ℕ) (p : Fin 2 × Fin (m + 2)) :
    gAx (w2succ m p) - gAx p = w2dir m p.1.val p.2.val := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := p
  simp only [w2succ, w2dir, node2, gAx]
  split_ifs <;> simp only [Prod.mk_sub_mk, Prod.mk.injEq] <;> constructor <;> push_cast <;> omega

theorem node2_eq (m : ℕ) (p : Fin 2 × Fin (m + 2)) : node2 m p.1.val p.2.val = p := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := p
  simp only [node2, Prod.mk.injEq, Fin.mk.injEq]
  constructor <;> omega

theorem w2_dstep (m y : ℕ) (hy : y ≤ m) : w2succ m (node2 m 0 (y + 1)) = node2 m 0 y := by
  simp only [w2succ, node2]
  simp only [Nat.min_def]
  split_ifs <;> simp_all <;> omega

theorem w2_ustep (m y : ℕ) (hy : y ≤ m) : w2succ m (node2 m 1 y) = node2 m 1 (y + 1) := by
  simp only [w2succ, node2]
  simp only [Nat.min_def]
  split_ifs <;> simp_all <;> omega

theorem w2_down (m : ℕ) : ∀ y, y ≤ m + 1 → ∃ k, (w2succ m)^[k] (node2 m 0 y) = node2 m 0 0 := by
  intro y
  induction y with
  | zero => intro _; exact ⟨0, rfl⟩
  | succ y ih =>
    intro hy
    refine reach_trans ⟨1, ?_⟩ (ih (by omega))
    simp only [Function.iterate_one, w2succ, node2]
    simp only [Nat.min_def]
    split_ifs <;> simp_all <;> omega

theorem w2_up (m : ℕ) : ∀ j y, y + j = m + 1 →
    ∃ k, (w2succ m)^[k] (node2 m 1 y) = node2 m 1 (m + 1) := by
  intro j
  induction j with
  | zero => intro y hy; exact ⟨0, by rw [show y = m + 1 by omega]; rfl⟩
  | succ j ih =>
    intro y hy
    refine reach_trans ⟨1, ?_⟩ (ih (y + 1) (by omega))
    simp only [Function.iterate_one, w2succ, node2]
    simp only [Nat.min_def]
    split_ifs <;> simp_all <;> omega

theorem w2_turn (m : ℕ) : w2succ m (node2 m 1 (m + 1)) = node2 m 0 (m + 1) := by
  simp [w2succ, node2]

theorem w2_start (m : ℕ) : w2succ m (node2 m 0 0) = node2 m 1 0 := by
  simp [w2succ, node2]

/-- Every node lies on the boundary cycle: the successor reaches every node from every node. -/
theorem w2_cycle (m : ℕ) (p q : Fin 2 × Fin (m + 2)) : ∃ k, (w2succ m)^[k] p = q := by
  have to0 : ∀ p : Fin 2 × Fin (m + 2), ∃ k, (w2succ m)^[k] p = node2 m 0 0 := by
    intro p
    rw [← node2_eq m p]
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := p
    rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
    · exact w2_down m y (by omega)
    · refine reach_trans (w2_up m (m + 1 - y) y (by omega)) (reach_trans ⟨1, ?_⟩
        (w2_down m (m + 1) le_rfl))
      exact w2_turn m
  have up_from : ∀ y, y ≤ m + 1 → ∃ k, (w2succ m)^[k] (node2 m 0 0) = node2 m 1 y := by
    intro y
    induction y with
    | zero => intro _; exact ⟨1, w2_start m⟩
    | succ y ih =>
      intro hy
      refine reach_trans (ih (by omega)) ⟨1, ?_⟩
      simp only [Function.iterate_one, w2succ, node2]
      simp only [Nat.min_def]
      split_ifs <;> simp_all <;> omega
  have down_from : ∀ j, j ≤ m + 1 →
      ∃ k, (w2succ m)^[k] (node2 m 0 0) = node2 m 0 (m + 1 - j) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact reach_trans (up_from (m + 1) le_rfl) ⟨1, w2_turn m⟩
    | succ j ih =>
      intro hj
      refine reach_trans (ih (by omega)) ⟨1, ?_⟩
      rw [Function.iterate_one, show m + 1 - j = (m - j) + 1 by omega, w2_dstep m _ (by omega)]
      congr 1; omega
  refine reach_trans (to0 p) ?_
  rw [← node2_eq m q]
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := q
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
  · have := down_from (m + 1 - y) (by omega)
    rwa [show m + 1 - (m + 1 - y) = y by omega] at this
  · exact up_from y (by omega)

open Classical MobilityMatters.Common MobilityMatters.Assemble.GridEgo in
/-- **Width two.** Three robots on the first node explore the grid `2 × (m + 2)`. -/
theorem w2Explores (m : ℕ) : Explores a2Lights 0 (fun _ => node2 m 0 0) w2Rule := by
  intro e h0 hfair hor v T
  have hX : ∀ t, (e.conf (t + 1) 0).1.1 =
      if (0 : Fin 3) ∈ e.sched t then w2succ m (e.conf t 0).1.1 else (e.conf t 0).1.1 := by
    intro t
    rw [e.step_eq t]
    split_ifs with hi
    · rw [step_active_position _ _ _ _ _ hi]
      change (egoSystem 2 (m + 2) 2 (Fin 2) 3).move (e.adv t) (fun j => (e.conf t j).1) 0
        (w2Rule (egoView 2 (m + 2) 2 (e.adv t) (fun j => (e.conf t j).1) 0)).2 = _
      rw [w2Rule_eq (e.adv t) (fun j => (e.conf t j).1) 0 (hor t 0)]
      exact (ego_move_step _ _ _ _ _ (w2succ_sub m _) (w2dir_mNorm _ _ _)).trans (ite_eq_left hi).symm
    · rw [step_inactive _ _ _ _ _ hi]
      exact (ite_eq_right hi).symm
  obtain ⟨k, hk⟩ := w2_cycle m (e.conf T 0).1.1 v
  obtain ⟨t, ht, hXt⟩ := iterate_reach (fun t => (e.conf t 0).1.1) e.sched hfair
    (fun _ => (0 : Fin 3)) (w2succ m) hX k T
  exact ⟨t, ht, 0, hXt.trans hk⟩


/-- Quarter turn of nodes: `(x, y) ↦ (a - 1 - y, x)`, from `b × a` to `a × b`. -/
def qTurnNode {a b : ℕ} (w : Fin b × Fin a) : Fin a × Fin b :=
  (⟨a - 1 - w.2.val, by have := w.2.isLt; omega⟩, ⟨w.1.val, w.1.isLt⟩)

/-- Its inverse. -/
def qTurnInv {a b : ℕ} (p : Fin a × Fin b) : Fin b × Fin a :=
  (⟨p.2.val, p.2.isLt⟩, ⟨a - 1 - p.1.val, by have := p.1.isLt; omega⟩)

theorem qTurnNode_inv {a b : ℕ} (p : Fin a × Fin b) : qTurnNode (qTurnInv p) = p := by
  have := p.1.isLt
  refine Prod.ext (Fin.ext ?_) (Fin.ext rfl)
  simp only [qTurnNode, qTurnInv]; omega

theorem qTurnInv_node {a b : ℕ} (w : Fin b × Fin a) : qTurnInv (qTurnNode w) = w := by
  have := w.2.isLt
  refine Prod.ext (Fin.ext rfl) (Fin.ext ?_)
  simp only [qTurnNode, qTurnInv]; omega

open MobilityMatters.Assemble.GridEgo in
theorem gAx_qTurn_sub {a b : ℕ} (w p : Fin b × Fin a) :
    gAx (qTurnNode w) - gAx (qTurnNode p) = qRot (gAx w - gAx p) := by
  have h1 := w.2.isLt; have h2 := p.2.isLt
  simp only [gAx, qTurnNode, qRot, Prod.mk_sub_mk, Prod.mk.injEq]
  constructor
  · push_cast [Nat.sub_sub, show 1 + (w.2 : ℕ) ≤ a by omega, show 1 + (p.2 : ℕ) ≤ a by omega]
    ring
  · trivial

open MobilityMatters.Assemble.GridEgo in
theorem mNorm_qRot (v : ℤ × ℤ) : mNorm (qRot v) = mNorm v := by
  obtain ⟨x, y⟩ := v; simp only [mNorm, qRot, Int.natAbs_neg]; omega

open MobilityMatters.Assemble.GridEgo in
/-- The frame turned once more. -/
def rotF (f : GFrame) : GFrame := ⟨f.turns + 1, f.mirror⟩

open MobilityMatters.Assemble.GridEgo in
theorem rotF_fwd (f : GFrame) (hf : f.Oriented) (v : ℤ × ℤ) :
    (rotF f).fwd v = f.fwd (qRot v) := by
  obtain ⟨t, m⟩ := f
  simp only [GFrame.Oriented] at hf
  subst hf
  simp only [GFrame.fwd, rotF, Bool.false_eq_true, ite_false]
  obtain ⟨x, y⟩ := v
  fin_cases t <;> simp [qRot]

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo in
theorem view_qTurn {a b k : ℕ} {C : Type*} (adv : Fin k → GFrame)
    (hadv : ∀ i, (adv i).Oriented) (c : Fin k → (Fin b × Fin a) × C) (i : Fin k) :
    egoView b a 2 (fun j => rotF (adv j)) c i =
      egoView a b 2 adv (fun j => (qTurnNode (c j).1, (c j).2)) i := by
  simp only [egoView, rotF_fwd _ (hadv i), gAx_qTurn_sub, mNorm_qRot, HopView.mk.injEq,
    and_true]
  ext δ
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw⟩; exact ⟨qTurnNode w, by rwa [gAx_qTurn_sub, mNorm_qRot]⟩
  · rintro ⟨w, hw⟩
    refine ⟨qTurnInv w, ?_⟩
    rw [← qTurnNode_inv w, gAx_qTurn_sub, mNorm_qRot] at hw; exact hw

open MobilityMatters.Common MobilityMatters.Assemble.GridEgo in
theorem move_qTurn {a b k : ℕ} {C : Type*} (adv : Fin k → GFrame)
    (hadv : ∀ i, (adv i).Oriented) (c : Fin k → (Fin b × Fin a) × C) (i : Fin k) (act) :
    qTurnNode ((egoSystem b a 2 C k).move (fun j => rotF (adv j)) c i act) =
      (egoSystem a b 2 C k).move adv (fun j => (qTurnNode (c j).1, (c j).2)) i act := by
  cases act with
  | stay => rfl
  | step δ =>
    show qTurnNode (if h : _ then _ else _) = (if h : _ then _ else _)
    simp only [rotF_fwd _ (hadv i)]
    by_cases h' : ∃ w : Fin b × Fin a, mNorm (gAx w - gAx (c i).1) = 1 ∧
        (adv i).fwd (qRot (gAx w - gAx (c i).1)) = δ
    · have hs := Classical.choose_spec h'
      have h : ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (qTurnNode (c i).1)) = 1 ∧
          (adv i).fwd (gAx w - gAx (qTurnNode (c i).1)) = δ :=
        ⟨qTurnNode (Classical.choose h'), by rwa [gAx_qTurn_sub, mNorm_qRot]⟩
      rw [dite_eq_left h', dite_eq_left h]
      have ht := Classical.choose_spec h
      apply gAx_injective
      have e2 : (adv i).fwd (gAx (qTurnNode (Classical.choose h')) - gAx (qTurnNode (c i).1)) = δ := by
        rw [gAx_qTurn_sub]; exact hs.2
      have := (adv i).fwd_injective (ht.2.trans e2.symm)
      simpa using this.symm
    · have h : ¬ ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (qTurnNode (c i).1)) = 1 ∧
          (adv i).fwd (gAx w - gAx (qTurnNode (c i).1)) = δ := by
        rintro ⟨w, hw⟩
        refine h' ⟨qTurnInv w, ?_⟩
        rw [← qTurnNode_inv w, gAx_qTurn_sub, mNorm_qRot] at hw; exact hw
      rw [dite_eq_right h', dite_eq_right h]

open MobilityMatters.Common MobilityMatters.Assemble.GridEgo in
theorem move_qTurn' {a b k : ℕ} {C : Type*} (adv : Fin k → GFrame)
    (hadv : ∀ i, (adv i).Oriented) (c : Fin k → (Fin a × Fin b) × C) (i : Fin k) (act) :
    (egoSystem b a 2 C k).move (fun j => rotF (adv j)) (fun j => (qTurnInv (c j).1, (c j).2))
      i act = qTurnInv ((egoSystem a b 2 C k).move adv c i act) := by
  have := congrArg qTurnInv (move_qTurn adv hadv (fun j => (qTurnInv (c j).1, (c j).2)) i act)
  simp only [qTurnNode_inv] at this
  exact (qTurnInv_node _).symm.trans this

open MobilityMatters.Common MobilityMatters.Assemble.GridEgo in
theorem view_qTurn' {a b k : ℕ} {C : Type*} (adv : Fin k → GFrame)
    (hadv : ∀ i, (adv i).Oriented) (c : Fin k → (Fin a × Fin b) × C) (i : Fin k) :
    egoView b a 2 (fun j => rotF (adv j)) (fun j => (qTurnInv (c j).1, (c j).2)) i =
      egoView a b 2 adv c i := by
  simpa only [qTurnNode_inv] using view_qTurn adv hadv (fun j => (qTurnInv (c j).1, (c j).2)) i

open MobilityMatters.Common MobilityMatters.Assemble.GridEgo in
theorem explores_qTurn {a b k c : ℕ} (lights : Fin k → Fin c) (d : Fin c)
    (start : Fin k → Fin b × Fin a) (rule : Rule c)
    (h : Explores lights d start rule) :
    Explores lights d (fun i => qTurnNode (start i)) rule := by
  intro e h0 hfair hor v T
  let conf' : ℕ → Configuration (egoSystem b a 2 (Fin c) k) (Fin 1) := fun t i =>
    ((qTurnInv (e.conf t i).1.1, (e.conf t i).1.2), (e.conf t i).2)
  let e' : Execution (egoSystem b a 2 (Fin c) k)
      { init := (0 : Fin 1), initLight := d, compute := fun _ v => (0, rule v) } :=
    { conf := conf'
      sched := e.sched
      adv := fun t j => rotF (e.adv t j)
      step_eq := by
        intro t; funext i
        have hv' : (egoSystem b a 2 (Fin c) k).look (fun j => rotF (e.adv t j))
            (fun j => (conf' t j).1) i =
            (egoSystem a b 2 (Fin c) k).look (e.adv t) (fun j => (e.conf t j).1) i := by
          exact view_qTurn' (e.adv t) (hor t) (fun j => (e.conf t j).1) i
        have hm : ∀ act, (egoSystem b a 2 (Fin c) k).move (fun j => rotF (e.adv t j))
            (fun j => (conf' t j).1) i act = qTurnInv ((egoSystem a b 2 (Fin c) k).move
              (e.adv t) (fun j => (e.conf t j).1) i act) := fun act => by
          exact move_qTurn' (C := Fin c) (e.adv t) (hor t) (fun j => (e.conf t j).1) i act
        show ((qTurnInv (e.conf (t+1) i).1.1, (e.conf (t+1) i).1.2), (e.conf (t+1) i).2) = _
        rw [e.step_eq t]
        unfold step
        by_cases hi : i ∈ e.sched t
        · simp only [ite_eq_left hi]
          rw [hv', hm]; rfl
        · simp only [ite_eq_right hi]; rfl }
  have h0' : e'.conf 0 = fun i => ((start i, lights i), 0) := by
    funext i; simp only [e', conf', h0, qTurnInv_node]; rfl
  obtain ⟨t, ht, i, hti⟩ := h e' h0' hfair (fun t i => hor t i) (qTurnInv v) T
  refine ⟨t, ht, i, ?_⟩
  have := congrArg qTurnNode hti
  exact (qTurnNode_inv _).symm.trans (this.trans (qTurnNode_inv v))


/-- The stationary rule. -/
def a2StayRule : Rule 2 := fun _ => (0, .stay)

/-- Robot `i` stands on node `(i mod a, (i div a) mod b)`. -/
def a2CoverStart (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (i : Fin 3) : Fin a × Fin b :=
  (⟨i.val % a, Nat.mod_lt _ ha⟩, ⟨(i.val / a) % b, Nat.mod_lt _ hb⟩)

theorem a2CoverStart_surjective (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a * b ≤ 3) :
    Function.Surjective (a2CoverStart a b ha hb) := by
  rintro ⟨x, y⟩
  have hx := x.isLt
  have hy := y.isLt
  have hlt : x.val + a * y.val < 3 := by
    have : x.val + a * y.val < a * b := by
      calc x.val + a * y.val < a + a * y.val := by omega
        _ = a * (y.val + 1) := by ring
        _ ≤ a * b := Nat.mul_le_mul_left _ hy
    omega
  refine ⟨⟨x.val + a * y.val, hlt⟩, ?_⟩
  have h1 : (x.val + a * y.val) % a = x.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have h2 : (x.val + a * y.val) / a = y.val := by
    rw [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hx, zero_add]
  simp only [a2CoverStart]
  ext
  · simp [h1]
  · simp [h2, Nat.mod_eq_of_lt hy]

open MobilityMatters.Common in
/-- On a grid with at most three nodes, three robots that never move cover every node. -/
theorem a2Cover (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a * b ≤ 3) :
    ∃ (start : Fin 3 → Fin a × Fin b) (rule : Rule 2),
      Explores a2Lights 0 start rule := by
  refine ⟨a2CoverStart a b ha hb, a2StayRule, ?_⟩
  intro e h0 _ _ v T
  have hconst : ∀ t i, (e.conf t i).1.1 = (e.conf 0 i).1.1 := by
    intro t
    induction t with
    | zero => intro i; rfl
    | succ t ih =>
      intro i
      by_cases hi : i ∈ e.sched t
      · rw [e.step_eq t, step_active_position _ _ _ _ _ hi]
        exact ih i
      · rw [e.inactive_unchanged hi]; exact ih i
  obtain ⟨i, hi⟩ := a2CoverStart_surjective a b ha hb hab v
  refine ⟨T, le_rfl, i, ?_⟩
  rw [hconst T, h0]
  exact hi

/-- A per-grid certificate for A2 on the other admitted grids. -/
theorem a2Thin (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hsize : a ≤ 2 ∨ b ≤ 2) :
    ∃ (start : Fin 3 → Fin a × Fin b) (rule : Rule 2),
      Explores a2Lights 0 start rule := by
  by_cases hab : a * b ≤ 3
  · exact a2Cover a b ha hb hab
  rw [not_le] at hab
  rcases hsize with h | h
  · interval_cases a
    · obtain ⟨m, rfl⟩ : ∃ m, b = m + 4 := ⟨b - 4, by omega⟩
      exact ⟨lineStart m, lineRule, lineExplores m⟩
    · obtain ⟨m, rfl⟩ : ∃ m, b = m + 2 := ⟨b - 2, by omega⟩
      exact ⟨fun _ => node2 m 0 0, w2Rule, w2Explores m⟩
  · interval_cases b
    · obtain ⟨m, rfl⟩ : ∃ m, a = m + 4 := ⟨a - 4, by omega⟩
      exact ⟨_, lineRule, explores_qTurn a2Lights 0 (lineStart m) lineRule (lineExplores m)⟩
    · obtain ⟨m, rfl⟩ : ∃ m, a = m + 2 := ⟨a - 2, by omega⟩
      exact ⟨_, w2Rule, explores_qTurn a2Lights 0 (fun _ => node2 m 0 0) w2Rule (w2Explores m)⟩

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
