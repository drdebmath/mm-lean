module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.Certificate

@[expose] public section

/-! Supplementary thin-grid case (GR4) of Bramas2026AsyncGrid §4.1: grids of width two. -/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

/-!
| Source | Lean name | Status |
|---|---|---|
| Supplement to Bramas2026AsyncGrid §2 p. 3 and §4.1 (GR4) | `a1ThinWidth2` | PROVED |

The certificate uses fair atomic rounds (GR-async) with common chirality. Every node of the
width-two grid lies on the boundary cycle. Each robot follows the boundary with the wall on
its right, stepping only when the next node is empty. The four start nodes are distinct.
-/

abbrev WidthTwoIndex (m : ℕ) := Fin ((m + 3) + (m + 3))

/-- Number the boundary starting at the far end of row zero, then return along row one. -/
def widthTwoNumbering (m : ℕ) : WidthTwoIndex m ≃ Fin 2 × Fin (m + 3) where
  toFun k := if k.val < m + 3 then (0, ⟨m + 2 - k.val, by omega⟩)
             else (1, ⟨k.val - (m + 3), by have := k.isLt; omega⟩)
  invFun p := if p.1.val = 0 then ⟨m + 2 - p.2.val, by omega⟩
              else ⟨m + 3 + p.2.val, by have := p.2.isLt; omega⟩
  left_inv k := by
    have hk := k.isLt
    by_cases h : k.val < m + 3
    · apply Fin.ext
      simp [h]
      omega
    · apply Fin.ext
      simp [h]
      omega
  right_inv p := by
    have hx := p.1.isLt
    have hy := p.2.isLt
    by_cases h : p.1.val = 0
    · have hp : p.1 = 0 := Fin.ext h
      have hb : m + 2 - p.2.val < m + 3 := by omega
      apply Prod.ext
      · simp [hp, hb]
      · apply Fin.ext
        simp [h, hb]
        omega
    · have hp : p.1 = 1 := Fin.ext (by change p.1.val = 1; omega)
      have hb : ¬m + 3 + p.2.val < m + 3 := by omega
      apply Prod.ext
      · simp [hp, hb]
      · apply Fin.ext
        simp [h, hb]

def widthTwoUnitDirs : List (ℤ × ℤ) := [(1, 0), (0, 1), (-1, 0), (0, -1)]

open MobilityMatters.Assemble.GridEgo in
private theorem widthTwo_unit_iff (d : ℤ × ℤ) : d ∈ widthTwoUnitDirs ↔ mNorm d = 1 := by
  rcases d with ⟨x, y⟩
  simp only [widthTwoUnitDirs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    mNorm]
  omega

/-- Displacements which end at a grid node. -/
def widthTwoInGrid {a b : ℕ} (p : Fin a × Fin b) (d : ℤ × ℤ) : Prop :=
  0 ≤ (p.1.val : ℤ) + d.1 ∧ (p.1.val : ℤ) + d.1 < a ∧
  0 ≤ (p.2.val : ℤ) + d.2 ∧ (p.2.val : ℤ) + d.2 < b

open MobilityMatters.Assemble.GridEgo in
private theorem widthTwo_inGrid_iff {a b : ℕ} (p : Fin a × Fin b) (d : ℤ × ℤ) :
    widthTwoInGrid p d ↔ ∃ q : Fin a × Fin b, gAx q - gAx p = d := by
  rcases d with ⟨x, y⟩
  simp only [widthTwoInGrid, gAx, Prod.mk_sub_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨hx, hx', hy, hy'⟩
    refine ⟨(⟨((p.1.val : ℤ) + x).toNat, by omega⟩,
      ⟨((p.2.val : ℤ) + y).toNat, by omega⟩), ?_, ?_⟩ <;> dsimp <;> omega
  · rintro ⟨q, hq, hq'⟩
    have hx := q.1.isLt
    have hy := q.2.isLt
    omega

open MobilityMatters.Assemble.GridEgo in
def widthTwoDirection {m : ℕ} (p : Fin 2 × Fin (m + 3)) : ℤ × ℤ :=
  if p.1.val = 0 then
    if p.2.val = 0 then (1, 0) else (0, -1)
  else
    if p.2.val = m + 2 then (-1, 0) else (0, 1)

open MobilityMatters.Assemble.GridEgo in
private theorem widthTwo_wall {m : ℕ} (p : Fin 2 × Fin (m + 3)) {d : ℤ × ℤ}
    (hd : mNorm d = 1) :
    (widthTwoInGrid p d ∧ ¬widthTwoInGrid p (qRotInv d)) ↔ d = widthTwoDirection p := by
  have hx := p.1.isLt
  have hy := p.2.isLt
  have hd' := (widthTwo_unit_iff d).mpr hd
  simp only [widthTwoUnitDirs, List.mem_cons, List.not_mem_nil, or_false] at hd'
  by_cases h₁ : p.1.val = 0
  · by_cases h₂ : p.2.val = 0 <;>
      rcases hd' with rfl | rfl | rfl | rfl <;>
      simp [widthTwoInGrid, qRotInv, widthTwoDirection, h₁, h₂] <;> omega
  · by_cases h₂ : p.2.val = m + 2 <;>
      rcases hd' with rfl | rfl | rfl | rfl <;>
      simp [widthTwoInGrid, qRotInv, widthTwoDirection, h₁, h₂] <;> omega

open MobilityMatters.Assemble.GridEgo in
private theorem widthTwo_cycle_delta {m : ℕ} (k : WidthTwoIndex m) :
    gAx (widthTwoNumbering m (k + 1)) - gAx (widthTwoNumbering m k) =
      widthTwoDirection (widthTwoNumbering m k) := by
  have hk := k.isLt
  by_cases hwrap : k.val + 1 < (m + 3) + (m + 3)
  · have hnext : (k + 1).val = k.val + 1 := by
      rw [Fin.val_add]
      change (k.val + 1) % ((m + 3) + (m + 3)) = k.val + 1
      exact Nat.mod_eq_of_lt hwrap
    by_cases hcur : k.val < m + 3
    · by_cases hstay : k.val + 1 < m + 3
      · have hy : m + 2 - k.val ≠ 0 := by omega
        simp [widthTwoNumbering, widthTwoDirection, hnext, hcur, hstay, hy, gAx]
        omega
      · have hy : m + 2 - k.val = 0 := by omega
        simp [widthTwoNumbering, widthTwoDirection, hnext, hcur, hstay, hy, gAx]
        omega
    · have hstay : ¬ k.val + 1 < m + 3 := by omega
      have hy : k.val - (m + 3) ≠ m + 2 := by omega
      simp [widthTwoNumbering, widthTwoDirection, hnext, hcur, hstay, hy, gAx]
      omega
  · have heq : k.val + 1 = (m + 3) + (m + 3) := by omega
    have hnext : (k + 1).val = 0 := by
      rw [Fin.val_add]
      change (k.val + 1) % ((m + 3) + (m + 3)) = 0
      rw [heq, Nat.mod_self]
    have hcur : ¬ k.val < m + 3 := by omega
    have hy : k.val - (m + 3) = m + 2 := by omega
    simp [widthTwoNumbering, widthTwoDirection, hnext, hcur, hy, gAx]

open MobilityMatters.Assemble.GridEgo in
private theorem widthTwo_direction_unit {m : ℕ} (p : Fin 2 × Fin (m + 3)) :
    mNorm (widthTwoDirection p) = 1 := by
  unfold widthTwoDirection
  split <;> split <;> rfl

open MobilityMatters.Assemble.GridEgo in
private theorem widthTwo_frame_wall (f : GFrame) (hf : f.Oriented) (d : ℤ × ℤ) :
    qRotInv (f.fwd d) = f.fwd (qRotInv d) := by
  have hmirror : f.mirror = false := hf
  simp only [GFrame.fwd, hmirror, Bool.false_eq_true, ite_false]
  generalize f.turns.val = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      GFrame.qRotInv_qRot, ← ih, GFrame.qRot_qRotInv]

open MobilityMatters.Assemble.GridEgo in
/-- The same boundary numbering with the grid quarter-turned, preserving chirality. -/
def widthTwoTurned (m : ℕ) : WidthTwoIndex m ≃ Fin (m + 3) × Fin 2 :=
  (widthTwoNumbering m).trans
    { toFun := fun p => (⟨m + 2 - p.2.val, by omega⟩, p.1)
      invFun := fun p => (p.2, ⟨m + 2 - p.1.val, by omega⟩)
      left_inv := fun p => Prod.ext rfl (Fin.ext (by have := p.2.isLt; dsimp; omega))
      right_inv := fun p => Prod.ext (Fin.ext (by have := p.1.isLt; dsimp; omega)) rfl }

open MobilityMatters.Assemble.GridEgo in
private theorem widthTwo_turned_delta {m : ℕ} (j k : WidthTwoIndex m) :
    gAx (widthTwoTurned m j) - gAx (widthTwoTurned m k) =
      (GFrame.mk 1 false).fwd (gAx (widthTwoNumbering m j) - gAx (widthTwoNumbering m k)) := by
  have hj := (widthTwoNumbering m j).2.isLt
  have hk := (widthTwoNumbering m k).2.isLt
  change (((m + 2 - (widthTwoNumbering m j).2.val : ℕ) : ℤ) -
      ((m + 2 - (widthTwoNumbering m k).2.val : ℕ) : ℤ),
    ((widthTwoNumbering m j).1.val : ℤ) - (widthTwoNumbering m k).1.val) =
    qRot (((widthTwoNumbering m j).1.val : ℤ) - (widthTwoNumbering m k).1.val,
      ((widthTwoNumbering m j).2.val : ℤ) - (widthTwoNumbering m k).2.val)
  exact Prod.ext (by simp only [qRot]; omega) rfl

open Classical MobilityMatters.Assemble.GridEgo MobilityMatters.Graphs in
/-- Select the unit step with its right-hand neighbour outside the grid. -/
noncomputable def widthTwoRule : Rule 1 := fun v =>
  (0, if h : ∃ d, mNorm d = 1 ∧ d ∈ v.visible ∧ qRotInv d ∉ v.visible then
    let d := Classical.choose h
    if v.colours d = 0 then .step d else .stay
  else .stay)

open MobilityMatters.Assemble.GridEgo in
private theorem widthTwo_visible {a b : ℕ} (adv : Fin 4 → GFrame)
    (c : Fin 4 → (Fin a × Fin b) × Fin 1) (i : Fin 4) (d : ℤ × ℤ) (hd : mNorm d = 1) :
    (adv i).fwd d ∈ (egoView a b 2 adv c i).visible ↔ widthTwoInGrid (c i).1 d := by
  rw [widthTwo_inGrid_iff]
  change (∃ q, mNorm (gAx q - gAx (c i).1) ≤ 2 ∧
    (adv i).fwd (gAx q - gAx (c i).1) = (adv i).fwd d) ↔ _
  simp only [(adv i).fwd_injective.eq_iff]
  exact ⟨fun ⟨q, _, heq⟩ => ⟨q, heq⟩, fun ⟨q, heq⟩ => ⟨q, by rw [heq, hd]; omega, heq⟩⟩

open MobilityMatters.Assemble.GridEgo in
private theorem widthTwo_colour_empty {a b : ℕ} (adv : Fin 4 → GFrame)
    (c : Fin 4 → (Fin a × Fin b) × Fin 1) (i : Fin 4) (q : Fin a × Fin b)
    (hd : mNorm (gAx q - gAx (c i).1) = 1) :
    (egoView a b 2 adv c i).colours ((adv i).fwd (gAx q - gAx (c i).1)) = 0 ↔
      ∀ j, (c j).1 ≠ q := by
  have h (j : Fin 4) : gAx (c j).1 - gAx (c i).1 = gAx q - gAx (c i).1 ↔ (c j).1 = q := by
    rw [sub_left_inj, (gAx_injective a b).eq_iff]
  simp only [egoView, Multiset.map_eq_zero, Finset.val_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, true_implies, (adv i).fwd_injective.eq_iff]
  exact ⟨fun H j heq => H ⟨by rw [heq, hd]; omega, (h j).mpr heq⟩,
    fun H j hj => H j ((h j).mp hj.2)⟩

open Classical MobilityMatters.Assemble.GridEgo in
private theorem widthTwo_rule_move {a b m : ℕ} (e : WidthTwoIndex m ≃ Fin a × Fin b)
    (o : GFrame) (ho : o.Oriented)
    (hgeom : ∀ j k, gAx (e j) - gAx (e k) =
      o.fwd (gAx (widthTwoNumbering m j) - gAx (widthTwoNumbering m k)))
    (adv : Fin 4 → GFrame) (c : Fin 4 → (Fin a × Fin b) × Fin 1) (i : Fin 4)
    (hf : (adv i).Oriented) :
    let q := e (e.symm (c i).1 + 1)
    let next := (egoSystem a b 2 (Fin 1) 4).move adv c i (widthTwoRule (egoView a b 2 adv c i)).2
    ((∀ j, (c j).1 ≠ q) → next = q) ∧ ((¬∀ j, (c j).1 ≠ q) → next = (c i).1) := by
  let k := e.symm (c i).1
  have hk : e k = (c i).1 := e.apply_symm_apply _
  let p := widthTwoNumbering m k
  let q := e (k + 1)
  let δ := gAx q - gAx (c i).1
  let v := egoView a b 2 adv c i
  have hshift (j) : gAx (e j) - gAx (c i).1 =
      o.fwd (gAx (widthTwoNumbering m j) - gAx p) := by rw [← hk, hgeom]
  have hδ : δ = o.fwd (widthTwoDirection p) := by
    change gAx (e (k + 1)) - gAx (c i).1 = _
    rw [hshift, widthTwo_cycle_delta]
  have hunit : mNorm δ = 1 := by rw [hδ, GFrame.mNorm_fwd, widthTwo_direction_unit]
  have hvisible (d) (hd : mNorm d = 1) :
      (adv i).fwd (o.fwd d) ∈ v.visible ↔ widthTwoInGrid p d := by
    rw [widthTwo_visible adv c i _ (by rwa [GFrame.mNorm_fwd])]
    rw [widthTwo_inGrid_iff, widthTwo_inGrid_iff]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨widthTwoNumbering m (e.symm w), o.fwd_injective ?_⟩
      rw [← hshift, e.apply_symm_apply, hw]
    · rintro ⟨w, hw⟩
      refine ⟨e ((widthTwoNumbering m).symm w), ?_⟩
      rw [hshift, Equiv.apply_symm_apply, hw]
  have hwall (u) (hu : mNorm u = 1) :
      (u ∈ v.visible ∧ qRotInv u ∉ v.visible) ↔ u = (adv i).fwd δ := by
    let d := o.bwd ((adv i).bwd u)
    have heq : (adv i).fwd (o.fwd d) = u := by dsimp [d]; rw [GFrame.fwd_bwd, GFrame.fwd_bwd]
    have hd : mNorm d = 1 := by
      rw [← heq, GFrame.mNorm_fwd, GFrame.mNorm_fwd] at hu
      exact hu
    have hright : mNorm (qRotInv d) = 1 := by
      simpa [mNorm, qRotInv, Int.natAbs_neg, Nat.add_comm] using hd
    rw [← heq, widthTwo_frame_wall (adv i) hf, widthTwo_frame_wall o ho,
      hvisible d hd, hvisible (qRotInv d) hright, widthTwo_wall p hd, hδ]
    simp only [(adv i).fwd_injective.eq_iff, o.fwd_injective.eq_iff]
  have hframeUnit : mNorm ((adv i).fwd δ) = 1 := by rwa [GFrame.mNorm_fwd]
  have hex : ∃ d, mNorm d = 1 ∧ d ∈ v.visible ∧ qRotInv d ∉ v.visible :=
    ⟨_, hframeUnit, (hwall _ hframeUnit).mpr rfl⟩
  have hchosen : Classical.choose hex = (adv i).fwd δ :=
    (hwall _ (Classical.choose_spec hex).1).mp (Classical.choose_spec hex).2
  have hstep : (egoSystem a b 2 (Fin 1) 4).move adv c i (.step ((adv i).fwd δ)) = q := by
    have hw : ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (c i).1) = 1 ∧
        (adv i).fwd (gAx w - gAx (c i).1) = (adv i).fwd δ := ⟨q, hunit, rfl⟩
    change (if h : _ then Classical.choose h else _) = q
    rw [dite_eq_left hw]
    apply gAx_injective a b
    have h := (adv i).fwd_injective (Classical.choose_spec hw).2
    exact sub_left_inj.mp h
  have hmove : (egoSystem a b 2 (Fin 1) 4).move adv c i (widthTwoRule v).2 =
      if ∀ j, (c j).1 ≠ q then q else (c i).1 := by
    simp only [widthTwoRule, dite_eq_left hex, hchosen]
    have hfree := widthTwo_colour_empty adv c i q hunit
    by_cases hw : ∀ j, (c j).1 ≠ q
    · rw [ite_eq_left (hfree.mpr hw), ite_eq_left hw]
      exact hstep
    · rw [ite_eq_right (fun h => hw (hfree.mp h)), ite_eq_right hw]
      rfl
  exact ⟨fun h => hmove.trans (ite_eq_left h), fun h => hmove.trans (ite_eq_right h)⟩

/-- Distinct positions are preserved, and a node empty from round `T` forces its predecessor
to be empty throughout the same tail. The latter implication propagates around the cycle. -/
private theorem widthTwo_rounds {m : ℕ}
    (pos : ℕ → Fin 4 → WidthTwoIndex m) (active : ℕ → Set (Fin 4))
    (hstart : Function.Injective (pos 0))
    (hfair : ∀ i T, ∃ t ≥ T, i ∈ active t)
    (hstep : ∀ t i, pos (t + 1) i =
      open Classical in
      if i ∈ active t ∧ (∀ j, pos t j ≠ pos t i + 1) then pos t i + 1 else pos t i) :
    (∀ t, Function.Injective (pos t)) ∧
      (∀ v T, ∃ t ≥ T, ∃ i, pos t i = v) := by
  classical
  constructor
  · intro t
    induction t with
    | zero => exact hstart
    | succ t ih =>
      intro i j hij
      rw [hstep, hstep] at hij
      split at hij <;> rename_i hi <;> split at hij <;> rename_i hj
      · exact ih (add_right_cancel hij)
      · exact False.elim (hi.2 j hij.symm)
      · exact False.elim (hj.2 i hij)
      · exact ih hij
  · intro v T
    by_contra! hv
    let EmptyAfter (u : WidthTwoIndex m) : Prop := ∀ t ≥ T, ∀ i, pos t i ≠ u
    have back (u) (hempty : EmptyAfter (u + 1)) : EmptyAfter u := by
      intro t ht i hi
      obtain ⟨s, hst, hs⟩ := hfair i t
      have hstay (d : ℕ) : pos (t + d) i = u := by
        induction d with
        | zero => exact hi
        | succ d ih =>
          have hnext : pos (t + d + 1) i = u + 1 ∨ pos (t + d + 1) i = u := by
            rw [hstep, ih]
            split <;> simp
          exact hnext.resolve_left (hempty _ (by omega) i)
      have hsi : pos s i = u := by simpa [Nat.add_sub_of_le hst] using hstay (s - t)
      have hmove : pos (s + 1) i = u + 1 := by
        rw [hstep, hsi, ite_eq_left ⟨hs, hempty s (ht.trans hst)⟩]
      exact hempty (s + 1) (by omega) i hmove
    let length := (m + 3) + (m + 3)
    have backMany (u : WidthTwoIndex m) (d : ℕ) (h : EmptyAfter (u + Fin.ofNat length d)) :
        EmptyAfter u := by
      induction d with
      | zero =>
        have hz : Fin.ofNat length 0 = (0 : WidthTwoIndex m) := rfl
        simpa only [hz, add_zero] using h
      | succ d ih =>
        apply ih
        apply back
        have hone : Fin.ofNat length d + 1 = Fin.ofNat length (d + 1) := Fin.ofNat_add d 1
        rwa [add_assoc, hone]
    let u := pos T 0
    let d := v - u
    have hcast : Fin.ofNat length d.val = d := Fin.ext (Nat.mod_eq_of_lt d.isLt)
    have hdist : u + Fin.ofNat length d.val = v := by
      rw [hcast, add_comm u]
      exact sub_add_cancel v u
    apply backMany u d.val _ T le_rfl 0 rfl
    rw [hdist]
    exact hv

open Classical MobilityMatters.Common MobilityMatters.Assemble.GridEgo in
private theorem widthTwo_explores {a b m : ℕ} (e : WidthTwoIndex m ≃ Fin a × Fin b)
    (o : GFrame) (ho : o.Oriented)
    (hgeom : ∀ j k, gAx (e j) - gAx (e k) =
      o.fwd (gAx (widthTwoNumbering m j) - gAx (widthTwoNumbering m k))) :
    ∃ start : Fin 4 → Fin a × Fin b, Explores (fun _ => 0) 0 start widthTwoRule := by
  let place (i : Fin 4) : WidthTwoIndex m := ⟨i.val, by have := i.isLt; omega⟩
  refine ⟨fun i => e (place i), ?_⟩
  intro run h0 hfair hf v T
  let pos (t : ℕ) (i : Fin 4) := e.symm (run.conf t i).1.1
  have hpos (t : ℕ) (i : Fin 4) : e (pos t i) = (run.conf t i).1.1 :=
    e.apply_symm_apply _
  have hstart (i : Fin 4) : pos 0 i = place i := by
    dsimp [pos]
    rw [h0]
    exact e.symm_apply_apply _
  have hinj : Function.Injective (pos 0) := by
    intro i j h
    rw [hstart, hstart] at h
    exact Fin.ext (congrArg (fun k : WidthTwoIndex m => k.val) h)
  have hstep (t : ℕ) (i : Fin 4) : pos (t + 1) i =
      if i ∈ run.sched t ∧ (∀ j, pos t j ≠ pos t i + 1) then pos t i + 1 else pos t i := by
    apply e.injective
    rw [hpos, run.step_eq t]
    by_cases ha : i ∈ run.sched t
    · rw [step_active_position _ _ _ _ _ ha]
      change (egoSystem a b 2 (Fin 1) 4).move (run.adv t) (fun j => (run.conf t j).1) i
        (widthTwoRule (egoView a b 2 (run.adv t) (fun j => (run.conf t j).1) i)).2 = _
      have hm := widthTwo_rule_move e o ho hgeom (run.adv t) (fun j => (run.conf t j).1) i (hf t i)
      have hfree :
          (∀ j : Fin 4, (run.conf t j).1.1 ≠ e (pos t i + 1)) ↔
            (∀ j, pos t j ≠ pos t i + 1) := by
        constructor
        · intro h j hj
          exact h j ((hpos t j).symm.trans (congrArg e hj))
        · intro h j hj
          exact h j (e.injective ((hpos t j).trans hj))
      by_cases hv : ∀ j, pos t j ≠ pos t i + 1
      · rw [ite_eq_left ⟨ha, hv⟩]
        exact hm.1 (hfree.mpr hv)
      · rw [ite_eq_right (fun h => hv h.2), hpos]
        exact hm.2 (fun h => hv (hfree.mp h))
    · rw [step_inactive _ _ _ _ _ ha, ite_eq_right (fun h => ha h.1)]
      exact (hpos t i).symm
  obtain ⟨t, ht, i, hi⟩ := (widthTwo_rounds pos run.sched hinj hfair hstep).2 (e.symm v) T
  refine ⟨t, ht, i, ?_⟩
  rw [← hpos, hi]
  exact e.apply_symm_apply v

/-- Four oblivious one-colour robots perpetually explore the grids of this width. -/
theorem a1ThinWidth2 (a b : ℕ) (hsize : (a = 2 ∧ 3 ≤ b) ∨ (b = 2 ∧ 3 ≤ a)) :
    ∃ (start : Fin 4 → Fin a × Fin b) (rule : Rule 1),
      Explores (fun _ => 0) 0 start rule := by
  rcases hsize with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
  · obtain ⟨m, rfl⟩ : ∃ m, b = m + 3 := ⟨b - 3, by omega⟩
    obtain ⟨start, hex⟩ := widthTwo_explores (widthTwoNumbering m) ⟨0, false⟩ rfl
      (fun _ _ => rfl)
    exact ⟨start, widthTwoRule, hex⟩
  · obtain ⟨m, rfl⟩ : ∃ m, a = m + 3 := ⟨a - 3, by omega⟩
    obtain ⟨start, hex⟩ := widthTwo_explores (widthTwoTurned m) ⟨1, false⟩ rfl widthTwo_turned_delta
    exact ⟨start, widthTwoRule, hex⟩

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
