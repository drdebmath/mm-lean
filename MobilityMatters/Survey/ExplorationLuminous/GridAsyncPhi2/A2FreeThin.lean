module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.Certificate
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A2Thin

@[expose] public section

/-!
# Three two-colour robots without chirality on grids with a side at most two (GR4)

Subtask of hub task 765 (exploration-luminous / grid_async_perpetual_phi2). The statement is
`Explores` of `Certificate.lean` WITHOUT the hypothesis that the frames are oriented: the rule
must work under every one of the eight frames of the square, chosen per robot and per round
(chirality none, self-inconsistent; audit #241).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

open MobilityMatters.Common MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo

/-!
## Status

Source: Bramas2026AsyncGrid §4.2 (Figs. 11-19, Thm 5, pp. 12-13; A2 makes no chirality
assumption, p. 15). The paper quantifies over grids with at least three lines and columns, so
every grid here is outside it (engine finding GR4, task 375): the rules below are supplementary
constructions, not the paper's algorithm. Declared readings: **GR-async** (the engine's fair
round schedules, any non-empty subset of robots per round, stand for ASYNC) and **GR3** (the
placement and the rule are chosen per grid, as the generated model permits). Three robots, two
colours, designated lights `A, A, B` (`a2Lights`), visibility 2, every frame of the square per
robot and per round (`ExploresFree`).

| case | Lean name | status |
|---|---|---|
| `a * b ≤ 3`: stationary cover | `freeCover` | PROVED |
| one row, `m + 4` columns: the `A, A, B` train of `A2Thin` | `freeLine` | PROVED |
| two rows, two columns: `B` shuttles between the two free corners | `free22` | PROVED |
| two rows, three columns: the robots hop to the other row in turn | `free23` | PROVED |
| two rows, `m + 4` columns: the train runs along a row, switches rows at each wall | `free2` | PROVED |
| one or two columns: a quarter turn, for frames of both orientations | `fexplores_qTurn` | PROVED |
| every grid with a side at most two | `a2FreeThin` | PROVED |

*Method.* Each rule is a test on local directions (`mkRule`) that never names a hand: tests
across the train use `Perp`, which every frame preserves (`perp_fwd`). In every configuration
of each cycle exactly one robot is enabled, for every frame (`mach_act`, from per-state tables
`TSt.tab_*`, `CSt.tab_*`, `DSt.tab_*`), so fairness gives progress (`mach_explores`, through
`iterate_reach`). The rules were simulated first on `2 × n`, `n ≤ 15`, under all eight frames.
-/

/-- `Explores` of `Certificate.lean` without the hypothesis that the frames are oriented. -/
def ExploresFree {a b k c : ℕ} (lights : Fin k → Fin c) (defaultLight : Fin c)
    (start : Fin k → Fin a × Fin b) (rule : Rule c) : Prop :=
  ∀ e : Execution (egoSystem a b 2 (Fin c) k)
      { init := (0 : Fin 1), initLight := defaultLight, compute := fun _ v => (0, rule v) },
    e.conf 0 = (fun i => ((start i, lights i), 0)) →
    e.sched.Fair → ∀ v T, ∃ t ≥ T, ∃ i, (e.conf t i).1.1 = v

/-- `g` holds at one of the two quarter turns of `d`: a test that every frame preserves. -/
def Perp (g : ℤ × ℤ → Prop) (d : ℤ × ℤ) : Prop := g (qRot d) ∨ g (qRotInv d)

theorem fwd_qRot_cases (f : GFrame) (u : ℤ × ℤ) :
    (qRot (f.fwd u) = f.fwd (qRot u) ∧ qRotInv (f.fwd u) = f.fwd (qRotInv u)) ∨
    (qRot (f.fwd u) = f.fwd (qRotInv u) ∧ qRotInv (f.fwd u) = f.fwd (qRot u)) := by
  obtain ⟨t, m⟩ := f
  obtain ⟨x, y⟩ := u
  cases m
  · left; fin_cases t <;> simp [GFrame.fwd, qRot, qRotInv]
  · right; fin_cases t <;> simp [GFrame.fwd, qRot, qRotInv, qMirror]

theorem perp_fwd (f : GFrame) (g : ℤ × ℤ → Prop) (u : ℤ × ℤ) :
    Perp g (f.fwd u) ↔ Perp (fun e => g (f.fwd e)) u := by
  unfold Perp
  rcases fwd_qRot_cases f u with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]; exact Or.comm

def rotM (f : GFrame) : GFrame := ⟨if f.mirror then f.turns + 3 else f.turns + 1, f.mirror⟩

theorem rotM_fwd (f : GFrame) (v : ℤ × ℤ) : (rotM f).fwd v = f.fwd (qRot v) := by
  obtain ⟨t, m⟩ := f
  obtain ⟨x, y⟩ := v
  cases m <;> fin_cases t <;> simp [rotM, GFrame.fwd, qRot, qMirror]


open Classical in
noncomputable def mkRule
    (act : HopView (ℤ × ℤ) (Fin 2) → ℤ × ℤ → Option (Fin 2 × RobotAct (ℤ × ℤ))) : Rule 2 :=
  fun v => (uDirs.findSome? (act v)).getD ((if v.colours 0 = {1} then 1 else 0), .stay)

theorem mach_act {a b : ℕ} {S : Type*}
    (act : HopView (ℤ × ℤ) (Fin 2) → ℤ × ℤ → Option (Fin 2 × RobotAct (ℤ × ℤ)))
    (pos : S → Fin 3 → (Fin a × Fin b) × Fin 2) (en : S → Fin 3) (nxt : S → S)
    (dir : S → ℤ × ℤ) (mv : S → Bool) (s : S)
    (hdir : mNorm (dir s) = 1)
    (hmv : if mv s then gAx (pos (nxt s) (en s)).1 - gAx (pos s (en s)).1 = dir s
      else (pos (nxt s) (en s)).1 = (pos s (en s)).1)
    (hown : ∀ i, ((Finset.univ.filter fun j => mNorm (gAx (pos s j).1 - gAx (pos s i).1) ≤ 2 ∧
        gAx (pos s j).1 - gAx (pos s i).1 = 0).val).map (fun j => (pos s j).2) = {(pos s i).2})
    (htab : ∀ (adv : Fin 3 → GFrame) i u, mNorm u = 1 →
      act (egoView a b 2 adv (pos s) i) ((adv i).fwd u) =
        if i = en s ∧ u = dir s then
          some ((pos (nxt s) i).2, if mv s then .step ((adv i).fwd u) else .stay)
        else none)
    (adv : Fin 3 → GFrame) (i : Fin 3) :
    ((egoSystem a b 2 (Fin 2) 3).move adv (pos s) i
        (mkRule act (egoView a b 2 adv (pos s) i)).2,
      (mkRule act (egoView a b 2 adv (pos s) i)).1) =
      if i = en s then pos (nxt s) i else pos s i := by
  by_cases hi : i = en s
  · rw [if_pos hi]
    have hsel := select_eq (adv i) (act (egoView a b 2 adv (pos s) i)) (dir s) hdir
      ((pos (nxt s) i).2, if mv s then .step ((adv i).fwd (dir s)) else .stay)
      (fun u hu => by
        rw [htab adv i u hu]
        by_cases hu0 : u = dir s
        · subst hu0; simp [hi]
        · simp [hu0])
    simp only [mkRule, hsel, Option.getD_some]
    subst hi
    cases hm : mv s with
    | false =>
      simp only [hm, Bool.false_eq_true, if_false] at hmv ⊢
      show ((pos s (en s)).1, (pos (nxt s) (en s)).2) = _
      exact Prod.ext hmv.symm rfl
    | true =>
      simp only [hm, if_true] at hmv ⊢
      exact Prod.ext (ego_move_step adv (pos s) (en s) (dir s) _ hmv hdir) rfl
  · rw [if_neg hi]
    have hsel := select_none (adv i) (act (egoView a b 2 adv (pos s) i))
      (fun u hu => by rw [htab adv i u hu]; simp [hi])
    have hc : (egoView a b 2 adv (pos s) i).colours 0 = {(pos s i).2} := by
      rw [view_colours_zero]; exact hown i
    simp only [mkRule, hsel, Option.getD_none, hc]
    have h2 : ∀ x : Fin 2, (if ({x} : Multiset (Fin 2)) = {1} then (1 : Fin 2) else 0) = x := by
      intro x; fin_cases x <;> simp
    rw [h2]
    rfl

open Classical in
theorem mach_explores {a b : ℕ} {S : Type*}
    (act : HopView (ℤ × ℤ) (Fin 2) → ℤ × ℤ → Option (Fin 2 × RobotAct (ℤ × ℤ)))
    (ok : S → Prop) (pos : S → Fin 3 → (Fin a × Fin b) × Fin 2) (en : S → Fin 3)
    (nxt : S → S) (dir : S → ℤ × ℤ) (mv : S → Bool)
    (hdir : ∀ s, ok s → mNorm (dir s) = 1)
    (hmv : ∀ s, ok s → if mv s then gAx (pos (nxt s) (en s)).1 - gAx (pos s (en s)).1 = dir s
      else (pos (nxt s) (en s)).1 = (pos s (en s)).1)
    (hown : ∀ s, ok s → ∀ i, ((Finset.univ.filter fun j =>
        mNorm (gAx (pos s j).1 - gAx (pos s i).1) ≤ 2 ∧
        gAx (pos s j).1 - gAx (pos s i).1 = 0).val).map (fun j => (pos s j).2) = {(pos s i).2})
    (htab : ∀ s, ok s → ∀ (adv : Fin 3 → GFrame) i u, mNorm u = 1 →
      act (egoView a b 2 adv (pos s) i) ((adv i).fwd u) =
        if i = en s ∧ u = dir s then
          some ((pos (nxt s) i).2, if mv s then .step ((adv i).fwd u) else .stay)
        else none)
    (hnxt : ∀ s, ok s → ok (nxt s))
    (hother : ∀ s, ok s → ∀ i, i ≠ en s → pos (nxt s) i = pos s i)
    (hcover : ∀ s, ok s → ∀ v, ∃ k i, (pos (nxt^[k] s) i).1 = v)
    (s0 : S) (hs0 : ok s0) (hl : ∀ i, (pos s0 i).2 = a2Lights i) :
    ExploresFree a2Lights 0 (fun i => (pos s0 i).1) (mkRule act) := by
  intro e h0 hfair v T
  let X : ℕ → S := fun t => Nat.rec s0 (fun t x => if en x ∈ e.sched t then nxt x else x) t
  have hX : ∀ t, X (t + 1) = if en (X t) ∈ e.sched t then nxt (X t) else X t := fun _ => rfl
  have hok : ∀ t, ok (X t) := by
    intro t
    induction t with
    | zero => exact hs0
    | succ t ih => rw [hX]; split_ifs; exacts [hnxt _ ih, ih]
  have hconf : ∀ t, e.conf t = fun i => (pos (X t) i, 0) := by
    intro t
    induction t with
    | zero =>
      rw [h0]; funext i
      rw [← hl i]
      rfl
    | succ t ih =>
      rw [e.step_eq t, ih]; funext i
      by_cases hi : i ∈ e.sched t
      · have h : step (egoSystem a b 2 (Fin 2) 3)
            { init := (0 : Fin 1), initLight := (0 : Fin 2),
              compute := fun _ v => (0, mkRule act v) }
            (e.sched t) (e.adv t) (fun i => (pos (X t) i, 0)) i =
            (((egoSystem a b 2 (Fin 2) 3).move (e.adv t) (pos (X t)) i
              (mkRule act (egoView a b 2 (e.adv t) (pos (X t)) i)).2,
            (mkRule act (egoView a b 2 (e.adv t) (pos (X t)) i)).1), (0 : Fin 1)) := by
          simp only [step, ite_eq_left hi]; rfl
        refine h.trans ?_
        rw [mach_act act pos en nxt dir mv (X t) (hdir _ (hok t)) (hmv _ (hok t))
          (hown _ (hok t)) (htab _ (hok t)) (e.adv t) i, hX]
        by_cases he : i = en (X t)
        · rw [if_pos he, if_pos (he ▸ hi)]; try rfl
        · rw [if_neg he]
          split_ifs
          · rw [hother _ (hok t) i he]; try rfl
          · rfl
      · refine (step_inactive _ _ _ _ _ hi).trans ?_
        show (pos (X t) i, (0 : Fin 1)) = (pos (X (t + 1)) i, 0)
        rw [hX]
        split_ifs with he
        · have hne : i ≠ en (X t) := fun h => hi (h ▸ he)
          rw [hother _ (hok t) i hne]; try rfl
        · rfl
  obtain ⟨k, i, hk⟩ := hcover (X T) (hok T) v
  obtain ⟨t, ht, hXt⟩ := iterate_reach X e.sched hfair en nxt hX k T
  refine ⟨t, ht, i, ?_⟩
  rw [hconf t]
  show (pos (X t) i).1 = v
  rw [hXt]; exact hk

theorem perp_fwd' (f : GFrame) (g : ℤ × ℤ → Prop) (u : ℤ × ℤ) :
    Perp g (f.fwd u) = Perp (fun e => g (f.fwd e)) u := propext (perp_fwd f g u)



open Classical in
noncomputable def t2Act (v : HopView (ℤ × ℤ) (Fin 2)) (d : ℤ × ℤ) :
    Option (Fin 2 × RobotAct (ℤ × ℤ)) :=
  if v.colours 0 = {1} ∧ v.colours (-d) = {0} ∧ v.colours (-d + -d) = {0} then
    (if d ∈ v.visible then some (1, .step d) else some (0, .stay))
  else if v.colours 0 = {0} ∧ v.colours (-d) = {0} ∧ v.colours d = 0 ∧
      v.colours (d + d) = {1} then some (0, .step d)
  else if v.colours 0 = {0} ∧ v.colours d = 0 ∧ v.colours (d + d) = {0} ∧
      v.colours (-d) = 0 then some (0, .step d)
  else if v.colours 0 = {0} ∧ d ∈ v.visible ∧ v.colours d = 0 ∧ d + d ∉ v.visible ∧
      -d ∉ v.visible then
    (if Perp (fun e => e ∉ v.visible ∧ v.colours (-e) = {0} ∧ v.colours (-e + -e) = {0}) d then
      some (0, .step d)
    else if Perp (fun e => e ∈ v.visible ∧ v.colours e = 0 ∧ e + e ∉ v.visible ∧
        v.colours (-e) = {0} ∧ v.colours (d + e) = {0}) d then some (0, .step d)
    else if Perp (fun e => -e ∈ v.visible ∧ v.colours e = 0 ∧ v.colours (-e) = 0 ∧
        v.colours (d + e) = {0}) d then some (1, .step d)
    else none)
  else none

inductive TSt
  | r0 (p : ℕ) | r1 (p : ℕ) | r2 (p : ℕ) | wr | wr1 | wr2
  | l0 (q : ℕ) | l1 (h : ℕ) | l2 (h : ℕ) | wl | wl1 | wl2

def TSt.ok (m : ℕ) : TSt → Prop
  | r0 p => p ≤ m + 1 | r1 p => p ≤ m | r2 p => p ≤ m
  | l0 q => q ≤ m + 1 | l1 h => h ≤ m | l2 h => h ≤ m
  | _ => True

def TSt.ys (m : ℕ) : TSt → Fin 3 → ℕ
  | r0 p => ![p, p + 1, p + 2] | r1 p => ![p, p + 1, p + 3] | r2 p => ![p, p + 2, p + 3]
  | wr | wr1 | wr2 => ![m + 1, m + 2, m + 3]
  | l0 q => ![q, q + 1, q + 2] | l1 h => ![h, h + 2, h + 3] | l2 h => ![h, h + 1, h + 3]
  | wl | wl1 | wl2 => ![0, 1, 2]

def TSt.row (x : ℕ) : TSt → Fin 3 → ℕ
  | wr1 => ![x, x, 1 - x] | wr2 => ![x, 1 - x, 1 - x]
  | wl1 => ![1 - x, x, x] | wl2 => ![1 - x, 1 - x, x]
  | _ => fun _ => x

def TSt.lt : TSt → Fin 3 → Fin 2
  | r0 _ | r1 _ | r2 _ => ![0, 0, 1]
  | l0 _ | l1 _ | l2 _ => ![1, 0, 0]
  | _ => ![0, 0, 0]

def TSt.en : TSt → Fin 3
  | r0 _ => 2 | r1 _ => 1 | r2 _ => 0 | wr => 2 | wr1 => 1 | wr2 => 0
  | l0 _ => 0 | l1 _ => 1 | l2 _ => 2 | wl => 0 | wl1 => 1 | wl2 => 2

def TSt.nxt (m : ℕ) : TSt × ℕ → TSt × ℕ
  | (r0 p, x) => if p ≤ m then (r1 p, x) else (wr, x)
  | (r1 p, x) => (r2 p, x)
  | (r2 p, x) => (r0 (p + 1), x)
  | (wr, x) => (wr1, x)
  | (wr1, x) => (wr2, x)
  | (wr2, x) => (l0 (m + 1), 1 - x)
  | (l0 0, x) => (wl, x)
  | (l0 (q + 1), x) => (l1 q, x)
  | (l1 h, x) => (l2 h, x)
  | (l2 h, x) => (l0 h, x)
  | (wl, x) => (wl1, x)
  | (wl1, x) => (wl2, x)
  | (wl2, x) => (r0 0, 1 - x)

def TSt.dir : TSt × ℕ → ℤ × ℤ
  | (r0 _, _) | (r1 _, _) | (r2 _, _) => (0, 1)
  | (l0 _, _) | (l1 _, _) | (l2 _, _) => (0, -1)
  | (_, x) => (if x = 0 then 1 else -1, 0)

def TSt.mv (m : ℕ) : TSt → Bool
  | r0 p => decide (p ≤ m)
  | l0 0 => false
  | _ => true

def tnode (m r y : ℕ) : Fin 2 × Fin (m + 4) := (⟨min r 1, by omega⟩, ⟨min y (m + 3), by omega⟩)

def TSt.pos (m : ℕ) (sx : TSt × ℕ) (j : Fin 3) : (Fin 2 × Fin (m + 4)) × Fin 2 :=
  (tnode m (sx.1.row sx.2 j) (sx.1.ys m j), sx.1.lt j)

theorem TSt.row_le {s : TSt} {x : ℕ} (hx : x ≤ 1) (j : Fin 3) : s.row x j ≤ 1 := by
  cases s <;> fin_cases j <;> simp [TSt.row] <;> omega

theorem TSt.ys_le {m : ℕ} {s : TSt} (hs : s.ok m) (j : Fin 3) : s.ys m j ≤ m + 3 := by
  cases s <;> simp only [TSt.ok] at hs <;> fin_cases j <;> simp [TSt.ys] <;> omega

theorem TSt.gAx_pos {m : ℕ} {s : TSt} {x : ℕ} (hs : s.ok m) (hx : x ≤ 1) (j : Fin 3) :
    gAx (TSt.pos m (s, x) j).1 = (((s.row x j : ℕ) : ℤ), ((s.ys m j : ℕ) : ℤ)) := by
  have h1 := TSt.row_le (s := s) hx j
  have h2 := TSt.ys_le hs j
  simp [gAx, TSt.pos, tnode, min_eq_left h1, min_eq_left h2]


theorem TSt.tab_r0 {m : ℕ} (p : ℕ) (hp : p ≤ m) (x : ℕ) (hx : x ≤ 1) (adv : Fin 3 → GFrame)
    (i : Fin 3) (u : ℤ × ℤ) (hu : mNorm u = 1) :
    t2Act (egoView 2 (m + 4) 2 adv (TSt.pos m (TSt.r0 p, x)) i) ((adv i).fwd u) =
      if i = (TSt.r0 p).en ∧ u = TSt.dir (TSt.r0 p, x) then
        some ((TSt.pos m (TSt.nxt m (TSt.r0 p, x)) i).2,
          if TSt.mv m (TSt.r0 p) then .step ((adv i).fwd u) else .stay)
      else none := by
  have hs : (TSt.r0 p).ok m := by simp only [TSt.ok]; omega
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [t2Act]
  rw [perp_fwd', perp_fwd', perp_fwd']
  simp only [Perp, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible, TSt.gAx_pos hs hx, grid_visible, filter_map_fin3]
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> fin_cases i <;>
    rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [TSt.pos, TSt.ys, TSt.row, TSt.lt, TSt.en, TSt.dir, TSt.nxt, TSt.mv, Prod.ext_iff, mNorm, qRot, qRotInv, hp] <;> omega

theorem TSt.tab_r0w {m : ℕ}  (x : ℕ) (hx : x ≤ 1) (adv : Fin 3 → GFrame)
    (i : Fin 3) (u : ℤ × ℤ) (hu : mNorm u = 1) :
    t2Act (egoView 2 (m + 4) 2 adv (TSt.pos m (TSt.r0 (m + 1), x)) i) ((adv i).fwd u) =
      if i = (TSt.r0 (m + 1)).en ∧ u = TSt.dir (TSt.r0 (m + 1), x) then
        some ((TSt.pos m (TSt.nxt m (TSt.r0 (m + 1), x)) i).2,
          if TSt.mv m (TSt.r0 (m + 1)) then .step ((adv i).fwd u) else .stay)
      else none := by
  have hs : (TSt.r0 (m + 1)).ok m := by simp only [TSt.ok]; omega
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [t2Act]
  rw [perp_fwd', perp_fwd', perp_fwd']
  simp only [Perp, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible, TSt.gAx_pos hs hx, grid_visible, filter_map_fin3]
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> fin_cases i <;>
    rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [TSt.pos, TSt.ys, TSt.row, TSt.lt, TSt.en, TSt.dir, TSt.nxt, TSt.mv, Prod.ext_iff, mNorm, qRot, qRotInv] <;> omega

theorem TSt.tab_r1 {m : ℕ} (p : ℕ) (hp : p ≤ m) (x : ℕ) (hx : x ≤ 1) (adv : Fin 3 → GFrame)
    (i : Fin 3) (u : ℤ × ℤ) (hu : mNorm u = 1) :
    t2Act (egoView 2 (m + 4) 2 adv (TSt.pos m (TSt.r1 p, x)) i) ((adv i).fwd u) =
      if i = (TSt.r1 p).en ∧ u = TSt.dir (TSt.r1 p, x) then
        some ((TSt.pos m (TSt.nxt m (TSt.r1 p, x)) i).2,
          if TSt.mv m (TSt.r1 p) then .step ((adv i).fwd u) else .stay)
      else none := by
  have hs : (TSt.r1 p).ok m := by simp only [TSt.ok]; omega
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [t2Act]
  rw [perp_fwd', perp_fwd', perp_fwd']
  simp only [Perp, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible, TSt.gAx_pos hs hx, grid_visible, filter_map_fin3]
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> fin_cases i <;>
    rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [TSt.pos, TSt.ys, TSt.row, TSt.lt, TSt.en, TSt.dir, TSt.nxt, TSt.mv, Prod.ext_iff, mNorm, qRot, qRotInv, hp] <;> omega

theorem TSt.tab_r2 {m : ℕ} (p : ℕ) (hp : p ≤ m) (x : ℕ) (hx : x ≤ 1) (adv : Fin 3 → GFrame)
    (i : Fin 3) (u : ℤ × ℤ) (hu : mNorm u = 1) :
    t2Act (egoView 2 (m + 4) 2 adv (TSt.pos m (TSt.r2 p, x)) i) ((adv i).fwd u) =
      if i = (TSt.r2 p).en ∧ u = TSt.dir (TSt.r2 p, x) then
        some ((TSt.pos m (TSt.nxt m (TSt.r2 p, x)) i).2,
          if TSt.mv m (TSt.r2 p) then .step ((adv i).fwd u) else .stay)
      else none := by
  have hs : (TSt.r2 p).ok m := by simp only [TSt.ok]; omega
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [t2Act]
  rw [perp_fwd', perp_fwd', perp_fwd']
  simp only [Perp, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible, TSt.gAx_pos hs hx, grid_visible, filter_map_fin3]
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> fin_cases i <;>
    rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [TSt.pos, TSt.ys, TSt.row, TSt.lt, TSt.en, TSt.dir, TSt.nxt, TSt.mv, Prod.ext_iff, mNorm, qRot, qRotInv, hp] <;> omega

theorem TSt.tab_l0 {m : ℕ} (q : ℕ) (hq : q ≤ m) (x : ℕ) (hx : x ≤ 1) (adv : Fin 3 → GFrame)
    (i : Fin 3) (u : ℤ × ℤ) (hu : mNorm u = 1) :
    t2Act (egoView 2 (m + 4) 2 adv (TSt.pos m (TSt.l0 (q + 1), x)) i) ((adv i).fwd u) =
      if i = (TSt.l0 (q + 1)).en ∧ u = TSt.dir (TSt.l0 (q + 1), x) then
        some ((TSt.pos m (TSt.nxt m (TSt.l0 (q + 1), x)) i).2,
          if TSt.mv m (TSt.l0 (q + 1)) then .step ((adv i).fwd u) else .stay)
      else none := by
  have hs : (TSt.l0 (q + 1)).ok m := by simp only [TSt.ok]; omega
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [t2Act]
  rw [perp_fwd', perp_fwd', perp_fwd']
  simp only [Perp, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible, TSt.gAx_pos hs hx, grid_visible, filter_map_fin3]
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> fin_cases i <;>
    rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [TSt.pos, TSt.ys, TSt.row, TSt.lt, TSt.en, TSt.dir, TSt.nxt, TSt.mv, Prod.ext_iff, mNorm, qRot, qRotInv, hq] <;> omega

theorem TSt.tab_l0w {m : ℕ}  (x : ℕ) (hx : x ≤ 1) (adv : Fin 3 → GFrame)
    (i : Fin 3) (u : ℤ × ℤ) (hu : mNorm u = 1) :
    t2Act (egoView 2 (m + 4) 2 adv (TSt.pos m (TSt.l0 0, x)) i) ((adv i).fwd u) =
      if i = (TSt.l0 0).en ∧ u = TSt.dir (TSt.l0 0, x) then
        some ((TSt.pos m (TSt.nxt m (TSt.l0 0, x)) i).2,
          if TSt.mv m (TSt.l0 0) then .step ((adv i).fwd u) else .stay)
      else none := by
  have hs : (TSt.l0 0).ok m := by simp only [TSt.ok]; omega
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [t2Act]
  rw [perp_fwd', perp_fwd', perp_fwd']
  simp only [Perp, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible, TSt.gAx_pos hs hx, grid_visible, filter_map_fin3]
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> fin_cases i <;>
    rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [TSt.pos, TSt.ys, TSt.row, TSt.lt, TSt.en, TSt.dir, TSt.nxt, TSt.mv, Prod.ext_iff, mNorm, qRot, qRotInv] <;> omega

theorem TSt.tab_l1 {m : ℕ} (h : ℕ) (hh : h ≤ m) (x : ℕ) (hx : x ≤ 1) (adv : Fin 3 → GFrame)
    (i : Fin 3) (u : ℤ × ℤ) (hu : mNorm u = 1) :
    t2Act (egoView 2 (m + 4) 2 adv (TSt.pos m (TSt.l1 h, x)) i) ((adv i).fwd u) =
      if i = (TSt.l1 h).en ∧ u = TSt.dir (TSt.l1 h, x) then
        some ((TSt.pos m (TSt.nxt m (TSt.l1 h, x)) i).2,
          if TSt.mv m (TSt.l1 h) then .step ((adv i).fwd u) else .stay)
      else none := by
  have hs : (TSt.l1 h).ok m := by simp only [TSt.ok]; omega
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [t2Act]
  rw [perp_fwd', perp_fwd', perp_fwd']
  simp only [Perp, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible, TSt.gAx_pos hs hx, grid_visible, filter_map_fin3]
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> fin_cases i <;>
    rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [TSt.pos, TSt.ys, TSt.row, TSt.lt, TSt.en, TSt.dir, TSt.nxt, TSt.mv, Prod.ext_iff, mNorm, qRot, qRotInv, hh] <;> omega

theorem TSt.tab_l2 {m : ℕ} (h : ℕ) (hh : h ≤ m) (x : ℕ) (hx : x ≤ 1) (adv : Fin 3 → GFrame)
    (i : Fin 3) (u : ℤ × ℤ) (hu : mNorm u = 1) :
    t2Act (egoView 2 (m + 4) 2 adv (TSt.pos m (TSt.l2 h, x)) i) ((adv i).fwd u) =
      if i = (TSt.l2 h).en ∧ u = TSt.dir (TSt.l2 h, x) then
        some ((TSt.pos m (TSt.nxt m (TSt.l2 h, x)) i).2,
          if TSt.mv m (TSt.l2 h) then .step ((adv i).fwd u) else .stay)
      else none := by
  have hs : (TSt.l2 h).ok m := by simp only [TSt.ok]; omega
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [t2Act]
  rw [perp_fwd', perp_fwd', perp_fwd']
  simp only [Perp, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible, TSt.gAx_pos hs hx, grid_visible, filter_map_fin3]
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> fin_cases i <;>
    rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [TSt.pos, TSt.ys, TSt.row, TSt.lt, TSt.en, TSt.dir, TSt.nxt, TSt.mv, Prod.ext_iff, mNorm, qRot, qRotInv, hh] <;> omega

theorem TSt.tab_wr {m : ℕ}  (x : ℕ) (hx : x ≤ 1) (adv : Fin 3 → GFrame)
    (i : Fin 3) (u : ℤ × ℤ) (hu : mNorm u = 1) :
    t2Act (egoView 2 (m + 4) 2 adv (TSt.pos m (TSt.wr, x)) i) ((adv i).fwd u) =
      if i = (TSt.wr).en ∧ u = TSt.dir (TSt.wr, x) then
        some ((TSt.pos m (TSt.nxt m (TSt.wr, x)) i).2,
          if TSt.mv m (TSt.wr) then .step ((adv i).fwd u) else .stay)
      else none := by
  have hs : (TSt.wr).ok m := by trivial
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [t2Act]
  rw [perp_fwd', perp_fwd', perp_fwd']
  simp only [Perp, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible, TSt.gAx_pos hs hx, grid_visible, filter_map_fin3]
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> fin_cases i <;>
    rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [TSt.pos, TSt.ys, TSt.row, TSt.lt, TSt.en, TSt.dir, TSt.nxt, TSt.mv, Prod.ext_iff, mNorm, qRot, qRotInv] <;> omega

theorem TSt.tab_wr1 {m : ℕ}  (x : ℕ) (hx : x ≤ 1) (adv : Fin 3 → GFrame)
    (i : Fin 3) (u : ℤ × ℤ) (hu : mNorm u = 1) :
    t2Act (egoView 2 (m + 4) 2 adv (TSt.pos m (TSt.wr1, x)) i) ((adv i).fwd u) =
      if i = (TSt.wr1).en ∧ u = TSt.dir (TSt.wr1, x) then
        some ((TSt.pos m (TSt.nxt m (TSt.wr1, x)) i).2,
          if TSt.mv m (TSt.wr1) then .step ((adv i).fwd u) else .stay)
      else none := by
  have hs : (TSt.wr1).ok m := by trivial
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [t2Act]
  rw [perp_fwd', perp_fwd', perp_fwd']
  simp only [Perp, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible, TSt.gAx_pos hs hx, grid_visible, filter_map_fin3]
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> fin_cases i <;>
    rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [TSt.pos, TSt.ys, TSt.row, TSt.lt, TSt.en, TSt.dir, TSt.nxt, TSt.mv, Prod.ext_iff, mNorm, qRot, qRotInv] <;> omega

theorem TSt.tab_wr2 {m : ℕ}  (x : ℕ) (hx : x ≤ 1) (adv : Fin 3 → GFrame)
    (i : Fin 3) (u : ℤ × ℤ) (hu : mNorm u = 1) :
    t2Act (egoView 2 (m + 4) 2 adv (TSt.pos m (TSt.wr2, x)) i) ((adv i).fwd u) =
      if i = (TSt.wr2).en ∧ u = TSt.dir (TSt.wr2, x) then
        some ((TSt.pos m (TSt.nxt m (TSt.wr2, x)) i).2,
          if TSt.mv m (TSt.wr2) then .step ((adv i).fwd u) else .stay)
      else none := by
  have hs : (TSt.wr2).ok m := by trivial
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [t2Act]
  rw [perp_fwd', perp_fwd', perp_fwd']
  simp only [Perp, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible, TSt.gAx_pos hs hx, grid_visible, filter_map_fin3]
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> fin_cases i <;>
    rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [TSt.pos, TSt.ys, TSt.row, TSt.lt, TSt.en, TSt.dir, TSt.nxt, TSt.mv, Prod.ext_iff, mNorm, qRot, qRotInv] <;> omega

theorem TSt.tab_wl {m : ℕ}  (x : ℕ) (hx : x ≤ 1) (adv : Fin 3 → GFrame)
    (i : Fin 3) (u : ℤ × ℤ) (hu : mNorm u = 1) :
    t2Act (egoView 2 (m + 4) 2 adv (TSt.pos m (TSt.wl, x)) i) ((adv i).fwd u) =
      if i = (TSt.wl).en ∧ u = TSt.dir (TSt.wl, x) then
        some ((TSt.pos m (TSt.nxt m (TSt.wl, x)) i).2,
          if TSt.mv m (TSt.wl) then .step ((adv i).fwd u) else .stay)
      else none := by
  have hs : (TSt.wl).ok m := by trivial
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [t2Act]
  rw [perp_fwd', perp_fwd', perp_fwd']
  simp only [Perp, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible, TSt.gAx_pos hs hx, grid_visible, filter_map_fin3]
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> fin_cases i <;>
    rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [TSt.pos, TSt.ys, TSt.row, TSt.lt, TSt.en, TSt.dir, TSt.nxt, TSt.mv, Prod.ext_iff, mNorm, qRot, qRotInv] <;> omega

theorem TSt.tab_wl1 {m : ℕ}  (x : ℕ) (hx : x ≤ 1) (adv : Fin 3 → GFrame)
    (i : Fin 3) (u : ℤ × ℤ) (hu : mNorm u = 1) :
    t2Act (egoView 2 (m + 4) 2 adv (TSt.pos m (TSt.wl1, x)) i) ((adv i).fwd u) =
      if i = (TSt.wl1).en ∧ u = TSt.dir (TSt.wl1, x) then
        some ((TSt.pos m (TSt.nxt m (TSt.wl1, x)) i).2,
          if TSt.mv m (TSt.wl1) then .step ((adv i).fwd u) else .stay)
      else none := by
  have hs : (TSt.wl1).ok m := by trivial
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [t2Act]
  rw [perp_fwd', perp_fwd', perp_fwd']
  simp only [Perp, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible, TSt.gAx_pos hs hx, grid_visible, filter_map_fin3]
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> fin_cases i <;>
    rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [TSt.pos, TSt.ys, TSt.row, TSt.lt, TSt.en, TSt.dir, TSt.nxt, TSt.mv, Prod.ext_iff, mNorm, qRot, qRotInv] <;> omega

theorem TSt.tab_wl2 {m : ℕ}  (x : ℕ) (hx : x ≤ 1) (adv : Fin 3 → GFrame)
    (i : Fin 3) (u : ℤ × ℤ) (hu : mNorm u = 1) :
    t2Act (egoView 2 (m + 4) 2 adv (TSt.pos m (TSt.wl2, x)) i) ((adv i).fwd u) =
      if i = (TSt.wl2).en ∧ u = TSt.dir (TSt.wl2, x) then
        some ((TSt.pos m (TSt.nxt m (TSt.wl2, x)) i).2,
          if TSt.mv m (TSt.wl2) then .step ((adv i).fwd u) else .stay)
      else none := by
  have hs : (TSt.wl2).ok m := by trivial
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [t2Act]
  rw [perp_fwd', perp_fwd', perp_fwd']
  simp only [Perp, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible, TSt.gAx_pos hs hx, grid_visible, filter_map_fin3]
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> fin_cases i <;>
    rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [TSt.pos, TSt.ys, TSt.row, TSt.lt, TSt.en, TSt.dir, TSt.nxt, TSt.mv, Prod.ext_iff, mNorm, qRot, qRotInv] <;> omega


theorem TSt.tab {m : ℕ} (s : TSt) (x : ℕ) (hs : s.ok m) (hx : x ≤ 1) (adv : Fin 3 → GFrame)
    (i : Fin 3) (u : ℤ × ℤ) (hu : mNorm u = 1) :
    t2Act (egoView 2 (m + 4) 2 adv (TSt.pos m (s, x)) i) ((adv i).fwd u) =
      if i = s.en ∧ u = TSt.dir (s, x) then
        some ((TSt.pos m (TSt.nxt m (s, x)) i).2,
          if TSt.mv m s then .step ((adv i).fwd u) else .stay)
      else none := by
  cases s with
  | r0 p =>
    simp only [TSt.ok] at hs
    rcases (show p ≤ m ∨ p = m + 1 by omega) with hp | rfl
    · exact TSt.tab_r0 p hp x hx adv i u hu
    · exact TSt.tab_r0w x hx adv i u hu
  | r1 p => exact TSt.tab_r1 p hs x hx adv i u hu
  | r2 p => exact TSt.tab_r2 p hs x hx adv i u hu
  | l0 q =>
    cases q with
    | zero => exact TSt.tab_l0w x hx adv i u hu
    | succ q => exact TSt.tab_l0 q (by simp only [TSt.ok] at hs; omega) x hx adv i u hu
  | l1 h => exact TSt.tab_l1 h hs x hx adv i u hu
  | l2 h => exact TSt.tab_l2 h hs x hx adv i u hu
  | wr => exact TSt.tab_wr x hx adv i u hu
  | wr1 => exact TSt.tab_wr1 x hx adv i u hu
  | wr2 => exact TSt.tab_wr2 x hx adv i u hu
  | wl => exact TSt.tab_wl x hx adv i u hu
  | wl1 => exact TSt.tab_wl1 x hx adv i u hu
  | wl2 => exact TSt.tab_wl2 x hx adv i u hu

theorem TSt.own {m : ℕ} (s : TSt) (x : ℕ) (hs : s.ok m) (hx : x ≤ 1) (i : Fin 3) :
    ((Finset.univ.filter fun j => mNorm (gAx (TSt.pos m (s, x) j).1 -
        gAx (TSt.pos m (s, x) i).1) ≤ 2 ∧
        gAx (TSt.pos m (s, x) j).1 - gAx (TSt.pos m (s, x) i).1 = 0).val).map
      (fun j => (TSt.pos m (s, x) j).2) = {(TSt.pos m (s, x) i).2} := by
  simp only [TSt.gAx_pos hs hx, filter_map_fin3]
  cases s <;> fin_cases i <;> simp [TSt.pos, TSt.ys, TSt.lt, Prod.ext_iff, mNorm]

theorem TSt.nxt_ok {m : ℕ} (s : TSt) (x : ℕ) (hs : s.ok m) (hx : x ≤ 1) :
    (TSt.nxt m (s, x)).1.ok m ∧ (TSt.nxt m (s, x)).2 ≤ 1 := by
  cases s with
  | r0 p => simp only [TSt.nxt]; split_ifs <;> simp_all [TSt.ok]
  | l0 q => cases q <;> simp_all [TSt.nxt, TSt.ok] <;> omega
  | _ => simp_all [TSt.nxt, TSt.ok] <;> omega

theorem TSt.nxt_other {m : ℕ} (s : TSt) (x : ℕ) (hs : s.ok m) (i : Fin 3) (hi : i ≠ s.en) :
    (TSt.nxt m (s, x)).1.ys m i = s.ys m i ∧
      (TSt.nxt m (s, x)).1.row (TSt.nxt m (s, x)).2 i = s.row x i ∧
      (TSt.nxt m (s, x)).1.lt i = s.lt i := by
  cases s with
  | r0 p =>
    simp only [TSt.ok] at hs
    simp only [TSt.nxt]
    split_ifs <;> fin_cases i <;> simp_all [TSt.ys, TSt.row, TSt.lt, TSt.en] <;> omega
  | l0 q => cases q <;> fin_cases i <;> simp_all [TSt.nxt, TSt.ys, TSt.row, TSt.lt, TSt.en]
  | _ => fin_cases i <;> simp_all [TSt.nxt, TSt.ys, TSt.row, TSt.lt, TSt.en]

theorem TSt.other {m : ℕ} (s : TSt) (x : ℕ) (hs : s.ok m) (i : Fin 3) (hi : i ≠ s.en) :
    TSt.pos m (TSt.nxt m (s, x)) i = TSt.pos m (s, x) i := by
  obtain ⟨h1, h2, h3⟩ := TSt.nxt_other s x hs i hi
  simp only [TSt.pos, h1, h2, h3]

theorem TSt.hmv {m : ℕ} (s : TSt) (x : ℕ) (hs : s.ok m) (hx : x ≤ 1) :
    if TSt.mv m s then
      gAx (TSt.pos m (TSt.nxt m (s, x)) s.en).1 - gAx (TSt.pos m (s, x) s.en).1 = TSt.dir (s, x)
    else (TSt.pos m (TSt.nxt m (s, x)) s.en).1 = (TSt.pos m (s, x) s.en).1 := by
  cases s with
  | r0 p =>
    simp only [TSt.ok] at hs
    rcases (show p ≤ m ∨ p = m + 1 by omega) with hp | rfl
    · rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> simp [TSt.mv, TSt.nxt, TSt.pos, TSt.en, TSt.ys, TSt.row, TSt.dir, gAx, tnode, Prod.ext_iff, hp] <;> omega
    · rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> simp [TSt.mv, TSt.nxt, TSt.pos, TSt.en, TSt.ys, TSt.row, TSt.dir, gAx, tnode, Prod.ext_iff] <;> omega
  | l0 q =>
    cases q with
    | zero => rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> simp [TSt.mv, TSt.nxt, TSt.pos, TSt.en, TSt.ys, TSt.row, TSt.dir, gAx, tnode, Prod.ext_iff] <;> omega
    | succ q =>
      simp only [TSt.ok] at hs
      rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> simp [TSt.mv, TSt.nxt, TSt.pos, TSt.en, TSt.ys, TSt.row, TSt.dir, gAx, tnode, Prod.ext_iff] <;> omega
  | _ =>
    simp only [TSt.ok] at hs
    rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> simp [TSt.mv, TSt.nxt, TSt.pos, TSt.en, TSt.ys, TSt.row, TSt.dir, gAx, tnode, Prod.ext_iff] <;> omega

theorem TSt.mNorm_dir (s : TSt) (x : ℕ) : mNorm (TSt.dir (s, x)) = 1 := by
  by_cases h : x = 0 <;> cases s <;> simp [TSt.dir, mNorm, h]

theorem TSt.from_r0 (m x p : ℕ) :
    ∀ j, p + j ≤ m + 1 → ∃ k, (TSt.nxt m)^[k] (TSt.r0 p, x) = (TSt.r0 (p + j), x) := by
  intro j
  induction j with
  | zero => intro _; exact ⟨0, rfl⟩
  | succ j ih =>
    intro hj
    refine reach_trans (ih (by omega)) ⟨3, ?_⟩
    have hp : p + j ≤ m := by omega
    simp [Function.iterate_succ, TSt.nxt, hp]
    try rfl

theorem TSt.from_l0 (m x q : ℕ) :
    ∀ j, ∃ k, (TSt.nxt m)^[k] (TSt.l0 (q + j), x) = (TSt.l0 q, x) := by
  intro j
  induction j with
  | zero => exact ⟨0, rfl⟩
  | succ j ih => exact reach_trans ⟨3, rfl⟩ ih

theorem TSt.r_wall (m x : ℕ) :
    (TSt.nxt m)^[4] (TSt.r0 (m + 1), x) = (TSt.l0 (m + 1), 1 - x) := by
  simp [Function.iterate_succ, TSt.nxt]

theorem TSt.to_start {m : ℕ} (s : TSt) (x : ℕ) (hs : s.ok m) :
    ∃ k x', x' ≤ 1 ∧ (TSt.nxt m)^[k] (s, x) = (TSt.r0 0, x') := by
  have hl : ∀ q y, ∃ k x', x' ≤ 1 ∧ (TSt.nxt m)^[k] (TSt.l0 q, y) = (TSt.r0 0, x') := by
    intro q y
    obtain ⟨k, hk⟩ := TSt.from_l0 m y 0 q
    rw [zero_add] at hk
    exact ⟨4 + k, 1 - y, by omega, by rw [Function.iterate_add_apply, hk]; rfl⟩
  have hr : ∀ p y, p ≤ m + 1 → ∃ k x', x' ≤ 1 ∧ (TSt.nxt m)^[k] (TSt.r0 p, y) = (TSt.r0 0, x') := by
    intro p y hp
    obtain ⟨k1, hk1⟩ := TSt.from_r0 m y p (m + 1 - p) (by omega)
    rw [show p + (m + 1 - p) = m + 1 by omega] at hk1
    obtain ⟨k, x', hx', hk⟩ := hl (m + 1) (1 - y)
    refine ⟨k + 4 + k1, x', hx', ?_⟩
    rw [Function.iterate_add_apply, hk1, Function.iterate_add_apply, TSt.r_wall]
    exact hk
  cases s with
  | r0 p => exact hr p x hs
  | r1 p =>
    obtain ⟨k, x', hx', hk⟩ := hr (p + 1) x (by simp only [TSt.ok] at hs; omega)
    exact ⟨k + 2, x', hx', by rw [Function.iterate_add_apply]; exact hk⟩
  | r2 p =>
    obtain ⟨k, x', hx', hk⟩ := hr (p + 1) x (by simp only [TSt.ok] at hs; omega)
    exact ⟨k + 1, x', hx', by rw [Function.iterate_add_apply]; exact hk⟩
  | wr =>
    obtain ⟨k, x', hx', hk⟩ := hl (m + 1) (1 - x)
    exact ⟨k + 3, x', hx', by rw [Function.iterate_add_apply]; exact hk⟩
  | wr1 =>
    obtain ⟨k, x', hx', hk⟩ := hl (m + 1) (1 - x)
    exact ⟨k + 2, x', hx', by rw [Function.iterate_add_apply]; exact hk⟩
  | wr2 =>
    obtain ⟨k, x', hx', hk⟩ := hl (m + 1) (1 - x)
    exact ⟨k + 1, x', hx', by rw [Function.iterate_add_apply]; exact hk⟩
  | l0 q => exact hl q x
  | l1 h =>
    obtain ⟨k, x', hx', hk⟩ := hl h x
    exact ⟨k + 2, x', hx', by rw [Function.iterate_add_apply]; exact hk⟩
  | l2 h =>
    obtain ⟨k, x', hx', hk⟩ := hl h x
    exact ⟨k + 1, x', hx', by rw [Function.iterate_add_apply]; exact hk⟩
  | wl => exact ⟨3, 1 - x, by omega, rfl⟩
  | wl1 => exact ⟨2, 1 - x, by omega, rfl⟩
  | wl2 => exact ⟨1, 1 - x, by omega, rfl⟩

theorem TSt.cover_start {m x : ℕ} (hx : x ≤ 1) (v : Fin 2 × Fin (m + 4)) :
    ∃ k i, (TSt.pos m ((TSt.nxt m)^[k] (TSt.r0 0, x)) i).1 = v := by
  obtain ⟨vr, vc⟩ := v
  have hvr := vr.isLt
  have hvc := vc.isLt
  have hcol : ∀ (s : TSt) (y : ℕ) (i : Fin 3), s.row y i = vr.val → s.ys m i = vc.val →
      (TSt.pos m (s, y) i).1 = (vr, vc) := by
    intro s y i h1 h2
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · show min (s.row y i) 1 = vr.val; omega
    · show min (s.ys m i) (m + 3) = vc.val; omega
  have pick : ∀ (s : TSt) (y q : ℕ), (s = TSt.r0 q ∨ s = TSt.l0 q) → y = vr.val →
      q = min vc.val (m + 1) → ∃ i, (TSt.pos m (s, y) i).1 = (vr, vc) := by
    intro s y q hs hy hq
    have hrow : ∀ i, s.row y i = vr.val := by
      intro i; rcases hs with rfl | rfl <;> simp [TSt.row, hy]
    have hys : s.ys m 0 = q ∧ s.ys m 1 = q + 1 ∧ s.ys m 2 = q + 2 := by
      rcases hs with rfl | rfl <;> simp [TSt.ys]
    rcases (show vc.val ≤ m + 1 ∨ vc.val = m + 2 ∨ vc.val = m + 3 by omega) with h2 | h2 | h2
    · exact ⟨0, hcol s y 0 (hrow 0) (by omega)⟩
    · exact ⟨1, hcol s y 1 (hrow 1) (by omega)⟩
    · exact ⟨2, hcol s y 2 (hrow 2) (by omega)⟩
  rcases (show vr.val = x ∨ vr.val = 1 - x by omega) with h | h
  · obtain ⟨k, hk⟩ := TSt.from_r0 m x 0 (min vc.val (m + 1)) (by omega)
    obtain ⟨i, hi⟩ := pick (TSt.r0 (min vc.val (m + 1))) x (min vc.val (m + 1)) (Or.inl rfl) h.symm rfl
    exact ⟨k, i, by rw [hk, zero_add]; exact hi⟩
  · obtain ⟨k1, hk1⟩ := TSt.from_r0 m x 0 (m + 1) (by omega)
    simp only [zero_add] at hk1
    obtain ⟨k2, hk2⟩ := TSt.from_l0 m (1 - x) (min vc.val (m + 1))
      (m + 1 - min vc.val (m + 1))
    rw [show min vc.val (m + 1) + (m + 1 - min vc.val (m + 1)) = m + 1 by omega] at hk2
    obtain ⟨i, hi⟩ := pick (TSt.l0 (min vc.val (m + 1))) (1 - x) (min vc.val (m + 1)) (Or.inr rfl) h.symm rfl
    refine ⟨k2 + 4 + k1, i, ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, hk1, TSt.r_wall, hk2]
    exact hi

theorem TSt.cover {m : ℕ} (sx : TSt × ℕ) (hs : sx.1.ok m ∧ sx.2 ≤ 1)
    (v : Fin 2 × Fin (m + 4)) : ∃ k i, (TSt.pos m ((TSt.nxt m)^[k] sx) i).1 = v := by
  obtain ⟨s, x⟩ := sx
  obtain ⟨k1, x', hx', hk1⟩ := TSt.to_start s x hs.1
  obtain ⟨k2, i, hk2⟩ := TSt.cover_start hx' v
  exact ⟨k2 + k1, i, by rw [Function.iterate_add_apply, hk1]; exact hk2⟩

/-- Two rows and `m + 4` columns: the train switches rows at each wall. -/
theorem free2 (m : ℕ) :
    ExploresFree a2Lights 0 (fun i => (TSt.pos m (TSt.r0 0, 0) i).1) (mkRule t2Act) := by
  refine mach_explores t2Act (fun sx : TSt × ℕ => sx.1.ok m ∧ sx.2 ≤ 1) (TSt.pos m)
    (fun sx => sx.1.en) (TSt.nxt m) TSt.dir (fun sx => TSt.mv m sx.1)
    (fun sx _ => TSt.mNorm_dir sx.1 sx.2)
    (fun sx hs => TSt.hmv sx.1 sx.2 hs.1 hs.2)
    (fun sx hs => TSt.own sx.1 sx.2 hs.1 hs.2)
    (fun sx hs => TSt.tab sx.1 sx.2 hs.1 hs.2)
    (fun sx hs => TSt.nxt_ok sx.1 sx.2 hs.1 hs.2)
    (fun sx hs => TSt.other sx.1 sx.2 hs.1)
    (fun sx hs => TSt.cover sx hs) _ ⟨by simp [TSt.ok], by simp⟩ ?_
  intro i; fin_cases i <;> rfl


open Classical in
noncomputable def c23Act (v : HopView (ℤ × ℤ) (Fin 2)) (d : ℤ × ℤ) :
    Option (Fin 2 × RobotAct (ℤ × ℤ)) :=
  if v.colours 0 = {1} ∧ d ∈ v.visible ∧ v.colours d = 0 ∧ d + d ∉ v.visible ∧
      -d ∉ v.visible ∧ Perp (fun e => v.colours (-e) = {0} ∧ v.colours (-e + -e) = {0}) d then
    some (1, .step d)
  else if v.colours 0 = {0} ∧ d ∈ v.visible ∧ v.colours d = 0 ∧ d + d ∉ v.visible ∧
      -d ∉ v.visible ∧ Perp (fun e => v.colours (-e) = {0} ∧ v.colours (d + e) = {1}) d then
    some (0, .step d)
  else if v.colours 0 = {0} ∧ d ∈ v.visible ∧ v.colours d = 0 ∧ d + d ∉ v.visible ∧
      -d ∉ v.visible ∧
      Perp (fun e => v.colours e = 0 ∧ v.colours (-e) = 0 ∧ v.colours (d + e) = {0}) d then
    some (0, .step d)
  else none

inductive CSt
  | c0 | c1 | c2

def CSt.row (x : ℕ) : CSt → Fin 3 → ℕ
  | c0 => fun _ => x
  | c1 => ![x, x, 1 - x]
  | c2 => ![x, 1 - x, 1 - x]

def CSt.en : CSt → Fin 3
  | c0 => 2 | c1 => 1 | c2 => 0

def CSt.ok (_ : CSt) : Prop := True

def CSt.nxt : CSt × ℕ → CSt × ℕ
  | (c0, x) => (c1, x)
  | (c1, x) => (c2, x)
  | (c2, x) => (c0, 1 - x)

def CSt.dir (sx : CSt × ℕ) : ℤ × ℤ := (if sx.2 = 0 then 1 else -1, 0)

def CSt.mv (_ : CSt) : Bool := true

def cnode (r y : ℕ) : Fin 2 × Fin 3 := (⟨min r 1, by omega⟩, ⟨min y 2, by omega⟩)

def CSt.pos (sx : CSt × ℕ) (j : Fin 3) : (Fin 2 × Fin 3) × Fin 2 :=
  (cnode (sx.1.row sx.2 j) j.val, a2Lights j)

theorem CSt.row_le {s : CSt} {x : ℕ} (hx : x ≤ 1) (j : Fin 3) : s.row x j ≤ 1 := by
  cases s <;> fin_cases j <;> simp [CSt.row] <;> omega

theorem CSt.gAx_pos {s : CSt} {x : ℕ} (_hs : s.ok) (hx : x ≤ 1) (j : Fin 3) :
    gAx (CSt.pos (s, x) j).1 = (((s.row x j : ℕ) : ℤ), ((j.val : ℕ) : ℤ)) := by
  have h1 := CSt.row_le (s := s) hx j
  have h2 := j.isLt
  simp [gAx, CSt.pos, cnode, min_eq_left h1, show j.val ≤ 2 by omega]

theorem CSt.tab_c0 (x : ℕ) (hx : x ≤ 1) (adv : Fin 3 → GFrame)
    (i : Fin 3) (u : ℤ × ℤ) (hu : mNorm u = 1) :
    c23Act (egoView 2 3 2 adv (CSt.pos (CSt.c0, x)) i) ((adv i).fwd u) =
      if i = (CSt.c0).en ∧ u = CSt.dir (CSt.c0, x) then
        some ((CSt.pos (CSt.nxt (CSt.c0, x)) i).2,
          if CSt.mv (CSt.c0) then .step ((adv i).fwd u) else .stay)
      else none := by
  have hs : (CSt.c0).ok := trivial
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [c23Act]
  rw [perp_fwd', perp_fwd', perp_fwd']
  simp only [Perp, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible, CSt.gAx_pos hs hx, grid_visible, filter_map_fin3]
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> fin_cases i <;>
    rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [CSt.pos, CSt.row, CSt.en, CSt.dir, CSt.nxt, CSt.mv, Prod.ext_iff, mNorm, qRot, qRotInv, a2Lights] <;> omega

theorem CSt.tab_c1 (x : ℕ) (hx : x ≤ 1) (adv : Fin 3 → GFrame)
    (i : Fin 3) (u : ℤ × ℤ) (hu : mNorm u = 1) :
    c23Act (egoView 2 3 2 adv (CSt.pos (CSt.c1, x)) i) ((adv i).fwd u) =
      if i = (CSt.c1).en ∧ u = CSt.dir (CSt.c1, x) then
        some ((CSt.pos (CSt.nxt (CSt.c1, x)) i).2,
          if CSt.mv (CSt.c1) then .step ((adv i).fwd u) else .stay)
      else none := by
  have hs : (CSt.c1).ok := trivial
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [c23Act]
  rw [perp_fwd', perp_fwd', perp_fwd']
  simp only [Perp, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible, CSt.gAx_pos hs hx, grid_visible, filter_map_fin3]
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> fin_cases i <;>
    rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [CSt.pos, CSt.row, CSt.en, CSt.dir, CSt.nxt, CSt.mv, Prod.ext_iff, mNorm, qRot, qRotInv, a2Lights] <;> omega

theorem CSt.tab_c2 (x : ℕ) (hx : x ≤ 1) (adv : Fin 3 → GFrame)
    (i : Fin 3) (u : ℤ × ℤ) (hu : mNorm u = 1) :
    c23Act (egoView 2 3 2 adv (CSt.pos (CSt.c2, x)) i) ((adv i).fwd u) =
      if i = (CSt.c2).en ∧ u = CSt.dir (CSt.c2, x) then
        some ((CSt.pos (CSt.nxt (CSt.c2, x)) i).2,
          if CSt.mv (CSt.c2) then .step ((adv i).fwd u) else .stay)
      else none := by
  have hs : (CSt.c2).ok := trivial
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [c23Act]
  rw [perp_fwd', perp_fwd', perp_fwd']
  simp only [Perp, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible, CSt.gAx_pos hs hx, grid_visible, filter_map_fin3]
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> fin_cases i <;>
    rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [CSt.pos, CSt.row, CSt.en, CSt.dir, CSt.nxt, CSt.mv, Prod.ext_iff, mNorm, qRot, qRotInv, a2Lights] <;> omega


theorem CSt.tab (s : CSt) (x : ℕ) (hx : x ≤ 1) (adv : Fin 3 → GFrame)
    (i : Fin 3) (u : ℤ × ℤ) (hu : mNorm u = 1) :
    c23Act (egoView 2 3 2 adv (CSt.pos (s, x)) i) ((adv i).fwd u) =
      if i = s.en ∧ u = CSt.dir (s, x) then
        some ((CSt.pos (CSt.nxt (s, x)) i).2, if CSt.mv s then .step ((adv i).fwd u) else .stay)
      else none := by
  cases s
  · exact CSt.tab_c0 x hx adv i u hu
  · exact CSt.tab_c1 x hx adv i u hu
  · exact CSt.tab_c2 x hx adv i u hu

theorem CSt.own (s : CSt) (x : ℕ) (hx : x ≤ 1) (i : Fin 3) :
    ((Finset.univ.filter fun j => mNorm (gAx (CSt.pos (s, x) j).1 -
        gAx (CSt.pos (s, x) i).1) ≤ 2 ∧
        gAx (CSt.pos (s, x) j).1 - gAx (CSt.pos (s, x) i).1 = 0).val).map
      (fun j => (CSt.pos (s, x) j).2) = {(CSt.pos (s, x) i).2} := by
  simp only [CSt.gAx_pos trivial hx, filter_map_fin3]
  cases s <;> fin_cases i <;> simp [CSt.pos, Prod.ext_iff, mNorm]

theorem CSt.other (s : CSt) (x : ℕ) (i : Fin 3) (hi : i ≠ s.en) :
    CSt.pos (CSt.nxt (s, x)) i = CSt.pos (s, x) i := by
  have h : (CSt.nxt (s, x)).1.row (CSt.nxt (s, x)).2 i = s.row x i := by
    cases s <;> fin_cases i <;> simp_all [CSt.nxt, CSt.row, CSt.en]
  simp only [CSt.pos, h]

theorem CSt.hmv (s : CSt) (x : ℕ) (hx : x ≤ 1) :
    if CSt.mv s then
      gAx (CSt.pos (CSt.nxt (s, x)) s.en).1 - gAx (CSt.pos (s, x) s.en).1 = CSt.dir (s, x)
    else (CSt.pos (CSt.nxt (s, x)) s.en).1 = (CSt.pos (s, x) s.en).1 := by
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> cases s <;> rfl

theorem CSt.cover (sx : CSt × ℕ) (hx : sx.2 ≤ 1) (v : Fin 2 × Fin 3) :
    ∃ k i, (CSt.pos ((CSt.nxt)^[k] sx) i).1 = v := by
  obtain ⟨s, x⟩ := sx
  obtain ⟨vr, vc⟩ := v
  have hvr := vr.isLt
  have hcol : ∀ y, y ≤ 1 → vr.val = y → (CSt.pos (CSt.c0, y) vc).1 = (vr, vc) := by
    intro y hy h
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · show min y 1 = vr.val; omega
    · show min vc.val 2 = vc.val; have := vc.isLt; omega
  have key : ∃ k0 x0, x0 ≤ 1 ∧ (CSt.nxt)^[k0] (s, x) = (CSt.c0, x0) := by
    cases s
    · exact ⟨0, x, hx, rfl⟩
    · exact ⟨2, 1 - x, by omega, rfl⟩
    · exact ⟨1, 1 - x, by omega, rfl⟩
  obtain ⟨k0, x0, hx0, hk0⟩ := key
  rcases (show vr.val = x0 ∨ vr.val = 1 - x0 by omega) with h | h
  · exact ⟨k0, vc, by rw [hk0]; exact hcol x0 hx0 h⟩
  · exact ⟨3 + k0, vc, by rw [Function.iterate_add_apply, hk0]; exact hcol (1 - x0) (by omega) h⟩

/-- Two rows and three columns: the robots hop to the other row one after the other. -/
theorem free23 :
    ExploresFree a2Lights 0 (fun i => (CSt.pos (CSt.c0, 0) i).1) (mkRule c23Act) :=
  mach_explores c23Act (fun sx : CSt × ℕ => sx.2 ≤ 1) CSt.pos (fun sx => sx.1.en) CSt.nxt
    CSt.dir (fun sx => CSt.mv sx.1)
    (fun sx _ => by by_cases h : sx.2 = 0 <;> simp [CSt.dir, mNorm, h])
    (fun sx hs => CSt.hmv sx.1 sx.2 hs)
    (fun sx hs => CSt.own sx.1 sx.2 hs)
    (fun sx hs => CSt.tab sx.1 sx.2 hs)
    (fun sx hs => by obtain ⟨s, x⟩ := sx; cases s <;> simp [CSt.nxt] <;> omega)
    (fun sx _ => CSt.other sx.1 sx.2)
    (fun sx hs => CSt.cover sx hs) _ (by simp) (fun _ => rfl)


open Classical in
noncomputable def o22Act (v : HopView (ℤ × ℤ) (Fin 2)) (d : ℤ × ℤ) :
    Option (Fin 2 × RobotAct (ℤ × ℤ)) :=
  if v.colours 0 = {1} ∧ d ∈ v.visible ∧ v.colours d = 0 then some (1, .step d) else none

inductive DSt
  | d0 | d1

def DSt.ok (_ : DSt) : Prop := True

def DSt.col : DSt → Fin 3 → ℕ
  | d0 => ![0, 1, 0]
  | d1 => ![0, 1, 1]

def DSt.en (_ : DSt) : Fin 3 := 2

def DSt.nxt : DSt → DSt
  | d0 => d1
  | d1 => d0

def DSt.dir : DSt → ℤ × ℤ
  | d0 => (0, 1)
  | d1 => (0, -1)

def DSt.mv (_ : DSt) : Bool := true

def DSt.pos (s : DSt) (j : Fin 3) : (Fin 2 × Fin 2) × Fin 2 :=
  ((⟨min (![0, 0, 1] j) 1, by omega⟩, ⟨min (s.col j) 1, by omega⟩), a2Lights j)

theorem DSt.gAx_pos {s : DSt} (j : Fin 3) :
    gAx (DSt.pos s j).1 = ((((![0, 0, 1] j : ℕ)) : ℤ), ((s.col j : ℕ) : ℤ)) := by
  cases s <;> fin_cases j <;> rfl

theorem DSt.tab_d0 (adv : Fin 3 → GFrame)
    (i : Fin 3) (u : ℤ × ℤ) (hu : mNorm u = 1) :
    o22Act (egoView 2 2 2 adv (DSt.pos DSt.d0) i) ((adv i).fwd u) =
      if i = (DSt.d0).en ∧ u = DSt.dir DSt.d0 then
        some ((DSt.pos (DSt.nxt DSt.d0) i).2,
          if DSt.mv (DSt.d0) then .step ((adv i).fwd u) else .stay)
      else none := by
  have hs : (DSt.d0).ok := trivial
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [o22Act]
  simp only [Perp, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible, DSt.gAx_pos, grid_visible, filter_map_fin3]
  fin_cases i <;>
    rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [DSt.pos, DSt.col, DSt.en, DSt.dir, DSt.nxt, DSt.mv, Prod.ext_iff, mNorm, qRot, qRotInv, a2Lights] <;> omega

theorem DSt.tab_d1 (adv : Fin 3 → GFrame)
    (i : Fin 3) (u : ℤ × ℤ) (hu : mNorm u = 1) :
    o22Act (egoView 2 2 2 adv (DSt.pos DSt.d1) i) ((adv i).fwd u) =
      if i = (DSt.d1).en ∧ u = DSt.dir DSt.d1 then
        some ((DSt.pos (DSt.nxt DSt.d1) i).2,
          if DSt.mv (DSt.d1) then .step ((adv i).fwd u) else .stay)
      else none := by
  have hs : (DSt.d1).ok := trivial
  have hu' := mem_uDirs hu
  simp only [uDirs, List.mem_cons, List.mem_nil_iff, or_false] at hu'
  simp only [o22Act]
  simp only [Perp, ← GFrame.fwd_neg, ← GFrame.fwd_add, view_colours, view_colours_zero,
    view_visible, DSt.gAx_pos, grid_visible, filter_map_fin3]
  fin_cases i <;>
    rcases hu' with rfl | rfl | rfl | rfl <;>
    simp [DSt.pos, DSt.col, DSt.en, DSt.dir, DSt.nxt, DSt.mv, Prod.ext_iff, mNorm, qRot, qRotInv, a2Lights] <;> omega


theorem DSt.tab (s : DSt) (adv : Fin 3 → GFrame) (i : Fin 3) (u : ℤ × ℤ) (hu : mNorm u = 1) :
    o22Act (egoView 2 2 2 adv (DSt.pos s) i) ((adv i).fwd u) =
      if i = s.en ∧ u = DSt.dir s then
        some ((DSt.pos (DSt.nxt s) i).2, if DSt.mv s then .step ((adv i).fwd u) else .stay)
      else none := by
  cases s
  · exact DSt.tab_d0 adv i u hu
  · exact DSt.tab_d1 adv i u hu

theorem DSt.own (s : DSt) (i : Fin 3) :
    ((Finset.univ.filter fun j => mNorm (gAx (DSt.pos s j).1 - gAx (DSt.pos s i).1) ≤ 2 ∧
        gAx (DSt.pos s j).1 - gAx (DSt.pos s i).1 = 0).val).map
      (fun j => (DSt.pos s j).2) = {(DSt.pos s i).2} := by
  simp only [DSt.gAx_pos, filter_map_fin3]
  cases s <;> fin_cases i <;> simp [DSt.pos, DSt.col, Prod.ext_iff, mNorm, a2Lights]

/-- Two rows and two columns: the `B` robot shuttles between the two free corners. -/
theorem free22 : ExploresFree a2Lights 0 (fun i => (DSt.pos DSt.d0 i).1) (mkRule o22Act) :=
  mach_explores o22Act (fun _ : DSt => True) DSt.pos DSt.en DSt.nxt DSt.dir DSt.mv
    (fun s _ => by cases s <;> rfl)
    (fun s _ => by cases s <;> rfl)
    (fun s _ => DSt.own s)
    (fun s _ => DSt.tab s)
    (fun _ _ => trivial)
    (fun s _ i hi => by
      cases s <;> fin_cases i <;> simp_all [DSt.en] <;> rfl)
    (fun s _ v => by
      obtain ⟨r, c⟩ := v
      fin_cases r <;> fin_cases c <;> cases s
      exacts [⟨0, 0, rfl⟩, ⟨0, 0, rfl⟩, ⟨0, 1, rfl⟩, ⟨0, 1, rfl⟩,
        ⟨0, 2, rfl⟩, ⟨1, 2, rfl⟩, ⟨1, 2, rfl⟩, ⟨0, 2, rfl⟩])
    _ trivial (fun _ => rfl)


/-- `a2Cover` without orientation: the robots never move. -/
theorem freeCover (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a * b ≤ 3) :
    ExploresFree a2Lights 0 (a2CoverStart a b ha hb) a2StayRule := by
  intro e h0 _ v T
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

open Classical in
/-- `lineExplores` without orientation: the proof never uses the frames' orientation. -/
theorem freeLine (m : ℕ) : ExploresFree a2Lights 0 (lineStart m) lineRule := by
  intro e h0 hfair v T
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

theorem fview_qTurn {a b k : ℕ} {C : Type*} (adv : Fin k → GFrame)
    (c : Fin k → (Fin b × Fin a) × C) (i : Fin k) :
    egoView b a 2 (fun j => rotM (adv j)) c i =
      egoView a b 2 adv (fun j => (qTurnNode (c j).1, (c j).2)) i := by
  simp only [egoView, rotM_fwd, gAx_qTurn_sub, mNorm_qRot, HopView.mk.injEq, and_true]
  ext δ
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw⟩; exact ⟨qTurnNode w, by rwa [gAx_qTurn_sub, mNorm_qRot]⟩
  · rintro ⟨w, hw⟩
    refine ⟨qTurnInv w, ?_⟩
    rw [← qTurnNode_inv w, gAx_qTurn_sub, mNorm_qRot] at hw; exact hw

theorem fmove_qTurn {a b k : ℕ} {C : Type*} (adv : Fin k → GFrame)
    (c : Fin k → (Fin b × Fin a) × C) (i : Fin k) (act) :
    qTurnNode ((egoSystem b a 2 C k).move (fun j => rotM (adv j)) c i act) =
      (egoSystem a b 2 C k).move adv (fun j => (qTurnNode (c j).1, (c j).2)) i act := by
  cases act with
  | stay => rfl
  | step δ =>
    show qTurnNode (if h : _ then _ else _) = (if h : _ then _ else _)
    simp only [rotM_fwd]
    by_cases h' : ∃ w : Fin b × Fin a, mNorm (gAx w - gAx (c i).1) = 1 ∧
        (adv i).fwd (qRot (gAx w - gAx (c i).1)) = δ
    · have hs := Classical.choose_spec h'
      have h : ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (qTurnNode (c i).1)) = 1 ∧
          (adv i).fwd (gAx w - gAx (qTurnNode (c i).1)) = δ :=
        ⟨qTurnNode (Classical.choose h'), by rwa [gAx_qTurn_sub, mNorm_qRot]⟩
      rw [dite_eq_left h', dite_eq_left h]
      have ht := Classical.choose_spec h
      apply gAx_injective
      have e2 : (adv i).fwd (gAx (qTurnNode (Classical.choose h')) -
          gAx (qTurnNode (c i).1)) = δ := by
        rw [gAx_qTurn_sub]; exact hs.2
      have := (adv i).fwd_injective (ht.2.trans e2.symm)
      simpa using this.symm
    · have h : ¬ ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (qTurnNode (c i).1)) = 1 ∧
          (adv i).fwd (gAx w - gAx (qTurnNode (c i).1)) = δ := by
        rintro ⟨w, hw⟩
        refine h' ⟨qTurnInv w, ?_⟩
        rw [← qTurnNode_inv w, gAx_qTurn_sub, mNorm_qRot] at hw; exact hw
      rw [dite_eq_right h', dite_eq_right h]

theorem fmove_qTurn' {a b k : ℕ} {C : Type*} (adv : Fin k → GFrame)
    (c : Fin k → (Fin a × Fin b) × C) (i : Fin k) (act) :
    (egoSystem b a 2 C k).move (fun j => rotM (adv j)) (fun j => (qTurnInv (c j).1, (c j).2))
      i act = qTurnInv ((egoSystem a b 2 C k).move adv c i act) := by
  have := congrArg qTurnInv (fmove_qTurn adv (fun j => (qTurnInv (c j).1, (c j).2)) i act)
  simp only [qTurnNode_inv] at this
  exact (qTurnInv_node _).symm.trans this

theorem fview_qTurn' {a b k : ℕ} {C : Type*} (adv : Fin k → GFrame)
    (c : Fin k → (Fin a × Fin b) × C) (i : Fin k) :
    egoView b a 2 (fun j => rotM (adv j)) (fun j => (qTurnInv (c j).1, (c j).2)) i =
      egoView a b 2 adv c i := by
  simpa only [qTurnNode_inv] using fview_qTurn adv (fun j => (qTurnInv (c j).1, (c j).2)) i

/-- A quarter turn of the grid, for frames of either orientation. -/
theorem fexplores_qTurn {a b k c : ℕ} (lights : Fin k → Fin c) (d : Fin c)
    (start : Fin k → Fin b × Fin a) (rule : Rule c)
    (h : ExploresFree lights d start rule) :
    ExploresFree lights d (fun i => qTurnNode (start i)) rule := by
  intro e h0 hfair v T
  let conf' : ℕ → Configuration (egoSystem b a 2 (Fin c) k) (Fin 1) := fun t i =>
    ((qTurnInv (e.conf t i).1.1, (e.conf t i).1.2), (e.conf t i).2)
  let e' : Execution (egoSystem b a 2 (Fin c) k)
      { init := (0 : Fin 1), initLight := d, compute := fun _ v => (0, rule v) } :=
    { conf := conf'
      sched := e.sched
      adv := fun t j => rotM (e.adv t j)
      step_eq := by
        intro t; funext i
        have hv' : (egoSystem b a 2 (Fin c) k).look (fun j => rotM (e.adv t j))
            (fun j => (conf' t j).1) i =
            (egoSystem a b 2 (Fin c) k).look (e.adv t) (fun j => (e.conf t j).1) i := by
          exact fview_qTurn' (e.adv t) (fun j => (e.conf t j).1) i
        have hm : ∀ act, (egoSystem b a 2 (Fin c) k).move (fun j => rotM (e.adv t j))
            (fun j => (conf' t j).1) i act = qTurnInv ((egoSystem a b 2 (Fin c) k).move
              (e.adv t) (fun j => (e.conf t j).1) i act) := fun act => by
          exact fmove_qTurn' (C := Fin c) (e.adv t) (fun j => (e.conf t j).1) i act
        show ((qTurnInv (e.conf (t+1) i).1.1, (e.conf (t+1) i).1.2), (e.conf (t+1) i).2) = _
        rw [e.step_eq t]
        unfold step
        by_cases hi : i ∈ e.sched t
        · simp only [ite_eq_left hi]
          rw [hv', hm]; rfl
        · simp only [ite_eq_right hi]; rfl }
  have h0' : e'.conf 0 = fun i => ((start i, lights i), 0) := by
    funext i; simp only [e', conf', h0, qTurnInv_node]; rfl
  obtain ⟨t, ht, i, hti⟩ := h e' h0' hfair (qTurnInv v) T
  refine ⟨t, ht, i, ?_⟩
  have := congrArg qTurnNode hti
  exact (qTurnNode_inv _).symm.trans (this.trans (qTurnNode_inv v))

/-- Every grid with at most two rows. -/
theorem freeRows (r n : ℕ) (hr : 1 ≤ r) (hr2 : r ≤ 2) (hn : 1 ≤ n) :
    ∃ (start : Fin 3 → Fin r × Fin n) (rule : Rule 2), ExploresFree a2Lights 0 start rule := by
  by_cases hab : r * n ≤ 3
  · exact ⟨_, _, freeCover r n hr hn hab⟩
  interval_cases r
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    exact ⟨_, _, freeLine m⟩
  · rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | hn4
    · exact ⟨_, _, free22⟩
    · exact ⟨_, _, free23⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      exact ⟨_, _, free2 m⟩

/-- **Thin grids without chirality.** -/
theorem a2FreeThin (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hsize : a ≤ 2 ∨ b ≤ 2) :
    ∃ (start : Fin 3 → Fin a × Fin b) (rule : Rule 2),
      ∀ e : Execution (egoSystem a b 2 (Fin 2) 3)
          { init := (0 : Fin 1), initLight := (0 : Fin 2), compute := fun _ v => (0, rule v) },
        e.conf 0 = (fun i => ((start i, a2Lights i), 0)) →
        e.sched.Fair → ∀ v T, ∃ t ≥ T, ∃ i, (e.conf t i).1.1 = v := by
  rcases hsize with h | h
  · obtain ⟨start, rule, hex⟩ := freeRows a b ha h hb
    exact ⟨start, rule, hex⟩
  · obtain ⟨start, rule, hex⟩ := freeRows b a hb h ha
    exact ⟨_, rule, fexplores_qTurn a2Lights 0 start rule hex⟩


end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
