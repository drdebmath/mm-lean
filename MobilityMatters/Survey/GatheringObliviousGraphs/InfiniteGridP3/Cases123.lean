module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.InfiniteGridRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers11

@[expose] public section

/-!
# Infinite grid, round robin, three-node paths: the rule cases (1)-(3)

Piece (A) of hub task 1154 (`InfiniteGridP3.grid_P3_question`, [Cicerone2025Gathering] Theorem 3,
Corollary 1 p.8, p.20).  Views (robot at `(0,0)`, frame chosen by the adversary):
`viewP2 = {(0,0),(1,0)}`, `viewI = {(0,0),(1,0),(2,0)}`, `viewL = {(0,0),(1,0),(1,1)}`;
`east` moves toward the neighbour `(1,0)`.

| Source | Lean name | Status |
| --- | --- | --- |
| Cor 1 p.8 / Thm 1 p.6 adversaries, rule cases (1)-(3) (hub task 1412) | `grid_P3_cases123` | PROVED |

Proof.  All starts are three single robots `A, B, C` on a three-node path of class `none`, the
round-robin order `A, B, C`.

* (1) `viewP2` is not answered `east` (`gp_case1`): the run is built by recursion; every robot's
  frame turns a unit vector toward some robot on another node into the east (`gp_c1fr`).  A step
  into a gathered configuration needs a lone robot `p` moving onto the node `x` of all the
  others; then `x − p` is a unit vector (`gp_delta_cases`), the frame turns it into the east, the
  view is `viewP2` (`gp_viewP2`), and the rule would have to answer `east` (`gp_c1_step`).
* (2), (3) `viewP2` is answered `east`, and `viewI` (row start) or `viewL` (corner start) too
  (`gp_cycle`): `A` steps onto `B`; afterwards the occupied nodes are `P, P + v` for good and every
  activated robot crosses to the other node, by the period-6 table `gp_tb`
  ([Cicerone2025Gathering] Theorem 1 p.6), both nodes always occupied.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridP3

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## Views -/

/-- `gcount c x = 0` iff no robot of the configuration `c` is at the node `x`. -/
theorem gp_count_zero_iff {k : ℕ} (c : Fin k → ℤ × ℤ) (x : ℤ × ℤ) :
    gcount c x = 0 ↔ ∀ j, c j ≠ x := by
  simp [gcount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- The `.none`-multiplicity view of a robot at `p` through the frame `g` is the
indicator function of `V`: for each `z`, a robot lies at `p + gsym g z` iff `V z`
holds, by `hV`. -/
theorem gp_view_of {k : ℕ} (c : Fin k → ℤ × ℤ) (p : ℤ × ℤ) (g : Bool × Bool × Bool)
    (V : ℤ × ℤ → Prop) [DecidablePred V] (hV : ∀ z, (∃ j, c j = p + gsym g z) ↔ V z) :
    gview .none c p g = fun z => if V z then 1 else 0 := by
  funext z
  simp only [gview, RingRRUC.cap_none_eq, gp_count_zero_iff]
  by_cases h : V z
  · rw [ite_eq_left h, ite_eq_right]
    obtain ⟨l, hl⟩ := (hV z).2 h
    exact fun hh => hh l hl
  · rw [ite_eq_right h, ite_eq_left]
    intro l hl
    exact h ((hV z).1 ⟨l, hl⟩)

/-- The view `viewP2`. -/
def gp_V2 : ℤ × ℤ → ℕ := fun z => if z = (0, 0) ∨ z = (1, 0) then 1 else 0
/-- The view `viewI`. -/
def gp_VI : ℤ × ℤ → ℕ := fun z => if z = (0, 0) ∨ z = (1, 0) ∨ z = (2, 0) then 1 else 0
/-- The view `viewL`. -/
def gp_VL : ℤ × ℤ → ℕ := fun z => if z = (0, 0) ∨ z = (1, 0) ∨ z = (1, 1) then 1 else 0

/-- The four unit vectors. -/
def gp_unit (w : ℤ × ℤ) : Prop := w = (1, 0) ∨ w = (-1, 0) ∨ w = (0, 1) ∨ w = (0, -1)

/-- A frame turning the east `(1,0)` into the unit vector `w`. -/
def gp_frame (w : ℤ × ℤ) : Bool × Bool × Bool :=
  if w = (1, 0) then (false, false, false) else if w = (-1, 0) then (false, true, false)
  else if w = (0, 1) then (true, false, false) else (true, false, true)

/-- For a unit vector `w`, the canonical frame `gp_frame w` sends the east
`(1, 0)` to `w`; it also fixes the origin and sends no other `z` to `w`, so the
preimages of `(0, 0)` and `w` are exactly `(0, 0)` and `(1, 0)`. -/
theorem gp_frame_spec (w : ℤ × ℤ) (hw : gp_unit w) :
    gsym (gp_frame w) (1, 0) = w ∧
      ∀ z, (gsym (gp_frame w) z = (0, 0) ↔ z = (0, 0)) ∧ (gsym (gp_frame w) z = w ↔ z = (1, 0)) := by
  rcases hw with rfl | rfl | rfl | rfl <;>
    refine ⟨by simp [gp_frame, gsym], fun z => ?_⟩ <;> obtain ⟨a, b⟩ := z <;>
    simp [gp_frame, gsym, Prod.ext_iff] <;> omega

/-- Any frame `g` applied to the displacement `m.delta` of any move `m` gives
either `(0, 0)` (the stay move) or a unit vector (one of the four unit steps). -/
theorem gp_delta_cases (g : Bool × Bool × Bool) (m : GMove) :
    gsym g m.delta = (0, 0) ∨ gp_unit (gsym g m.delta) := by
  obtain ⟨b1, b2, b3⟩ := g
  cases b1 <;> cases b2 <;> cases b3 <;> cases m <;> simp [gsym, GMove.delta, gp_unit]

/-- The only move whose displacement is `(1, 0)` is `.east`. -/
theorem gp_east (m : GMove) (h : m.delta = ((1, 0) : ℤ × ℤ)) : m = .east := by
  cases m <;> simp [GMove.delta] at h ⊢

/-- The negation of a unit vector is again a unit vector. -/
theorem gp_unit_neg {w : ℤ × ℤ} (hw : gp_unit w) : gp_unit (-w) := by
  rcases hw with rfl | rfl | rfl | rfl <;> simp [gp_unit]

/-- A unit vector is never `(0, 0)`. -/
theorem gp_unit_ne {w : ℤ × ℤ} (hw : gp_unit w) : w ≠ 0 := by
  rcases hw with rfl | rfl | rfl | rfl <;> simp [Prod.ext_iff]

/-- **Two adjacent occupied nodes, canonical frame**: the view is `viewP2`. -/
theorem gp_viewP2 {k : ℕ} (c : Fin k → ℤ × ℤ) (p w : ℤ × ℤ) (hw : gp_unit w)
    (hall : ∀ j, c j = p ∨ c j = p + w) (hp : ∃ j, c j = p) (hq : ∃ j, c j = p + w) :
    gview .none c p (gp_frame w) = gp_V2 := by
  obtain ⟨hs1, hs⟩ := gp_frame_spec w hw
  refine gp_view_of c p _ (fun z => z = (0, 0) ∨ z = (1, 0)) (fun z => ?_)
  constructor
  · rintro ⟨j, hj⟩
    rcases hall j with h | h
    · left
      apply (hs z).1.1
      apply add_left_cancel (a := p)
      rw [← hj, h]
      exact (add_zero p).symm
    · right
      exact (hs z).2.1 (add_left_cancel (hj.symm.trans h))
  · rintro (rfl | rfl)
    · obtain ⟨j, hj⟩ := hp
      exact ⟨j, by rw [hj, (hs (0, 0)).1.2 rfl]; exact (add_zero p).symm⟩
    · obtain ⟨j, hj⟩ := hq
      exact ⟨j, by rw [hj, hs1]⟩

/-- If the rule `u` answers `.east` on the two-node view `gp_V2`, and every
robot of `c` is at `p` or at `p + w` for a unit vector `w`, with both nodes
occupied (`hp`, `hq`), then a robot at `p` under the canonical frame
`gp_frame w` moves to `p + w`. -/
theorem gp_p2_dest {k : ℕ} (u : GRule) (hP2 : u.move gp_V2 = .east) (c : Fin k → ℤ × ℤ)
    (p w : ℤ × ℤ) (hw : gp_unit w) (hall : ∀ j, c j = p ∨ c j = p + w) (hp : ∃ j, c j = p)
    (hq : ∃ j, c j = p + w) : gdest .none u c p (gp_frame w) = p + w := by
  unfold gdest
  rw [gp_viewP2 c p w hw hall hp hq, hP2, show (GMove.east.delta : ℤ × ℤ) = (1, 0) from rfl,
    (gp_frame_spec w hw).1]

/-! ## Round robin on three robots -/

/-- The positivity bound `0 < 3` needed to form `rrSchedule 3 gp_hk`. -/
theorem gp_hk : (0 : ℕ) < 3 := by norm_num

/-- The schedule `rrSchedule 3 gp_hk` is a round robin: it cycles through the
three robots, activating each in turn. -/
theorem gp_rr : RoundRobin (rrSchedule 3 gp_hk) :=
  ⟨Equiv.refl _, fun _t j htj => by
    simp only [rrSchedule, Equiv.refl_apply]
    congr 1
    exact Fin.ext htj⟩

/-- The schedule `rrSchedule 3 gp_hk` is sequential: exactly one robot is
active in each round, and every robot is active infinitely often. -/
theorem gp_seq : Schedule.IsSequential (rrSchedule 3 gp_hk) :=
  ⟨fun _ => ⟨_, rfl⟩, rrSchedule_fair _ gp_hk⟩

/-- If robot `j` is active in round `t` of `rrSchedule 3 gp_hk`, then
`j.val = t % 3`: the active robot is determined by the round modulo `3`. -/
theorem gp_act {t : ℕ} {j : Fin 3} (hj : j ∈ rrSchedule 3 gp_hk t) : j.val = t % 3 :=
  congrArg Fin.val (Set.mem_singleton_iff.mp hj)

theorem gp_nact {t : ℕ} {j : Fin 3} (hj : j ∉ rrSchedule 3 gp_hk t) : j.val ≠ t % 3 :=
  fun h => hj (Set.mem_singleton_iff.mpr (Fin.ext h))

/-! ## Case (1): `viewP2` is not answered `east` -/

/-- The frame of a robot at `p`: a unit vector toward some robot on another node is the east. -/
noncomputable def gp_c1fr {k : ℕ} (c : Fin k → ℤ × ℤ) (p : ℤ × ℤ) : Bool × Bool × Bool := by
  classical
  exact if h : ∃ j, c j ≠ p then gp_frame (c (Classical.choose h) - p) else (false, false, false)

/-- The positions of the case-(1) run. -/
noncomputable def gp_c1pos (u : GRule) (s0 : Fin 3 → ℤ × ℤ) : ℕ → Fin 3 → ℤ × ℤ
  | 0 => s0
  | t + 1 => fun j => if j.val = t % 3 then
      gdest .none u (gp_c1pos u s0 t) (gp_c1pos u s0 t j) (gp_c1fr (gp_c1pos u s0 t) (gp_c1pos u s0 t j))
    else gp_c1pos u s0 t j

/-- **No step gathers.** -/
theorem gp_c1_step {k : ℕ} (u : GRule) (hP2 : u.move gp_V2 ≠ .east) (c c' : Fin k → ℤ × ℤ)
    (hc : ¬ Gathered c) (a : Fin k)
    (ha : c' a = gdest .none u c (c a) (gp_c1fr c (c a))) (hother : ∀ j, j ≠ a → c' j = c j) :
    ¬ Gathered c' := by
  intro hg
  have hall : ∀ j, j ≠ a → c j = c' a := fun j hj => (hother j hj).symm.trans (hg j a)
  have hpx : c a ≠ c' a := by
    intro e
    apply hc
    have h' : ∀ i, c i = c' a := fun i => by
      by_cases h : i = a
      · rw [h]; exact e
      · exact hall i h
    intro i j
    rw [h' i, h' j]
  obtain ⟨i0, hi0⟩ : ∃ i, i ≠ a := by
    by_contra hne
    push Not at hne
    apply hc
    intro i j
    rw [hne i, hne j]
  have hex : ∃ j, c j ≠ c a := ⟨i0, by rw [hall i0 hi0]; exact Ne.symm hpx⟩
  have hfr : gp_c1fr c (c a) = gp_frame (c' a - c a) := by
    unfold gp_c1fr
    rw [dite_eq_left hex]
    have hs := Classical.choose_spec hex
    have hne : Classical.choose hex ≠ a := fun e => hs (by rw [e])
    rw [hall _ hne]
  obtain ⟨w, hw⟩ : ∃ w, c' a - c a = w := ⟨_, rfl⟩
  rw [hfr, hw] at ha
  have e1 : c' a = c a + gsym (gp_frame w)
      (u.move (gview .none c (c a) (gp_frame w))).delta := ha
  have hd : w = gsym (gp_frame w) (u.move (gview .none c (c a) (gp_frame w))).delta := by
    calc w = c' a - c a := hw.symm
      _ = (c a + gsym (gp_frame w) (u.move (gview .none c (c a) (gp_frame w))).delta) - c a := by
          rw [e1]
      _ = gsym (gp_frame w) (u.move (gview .none c (c a) (gp_frame w))).delta :=
          add_sub_cancel_left _ _
  rcases gp_delta_cases (gp_frame w) (u.move (gview .none c (c a) (gp_frame w))) with h0 | hu
  · have hw0 : c' a - c a = 0 := hw.trans (hd.trans h0)
    exact hpx (sub_eq_zero.mp hw0).symm
  · have hwu : gp_unit w := by rw [hd]; exact hu
    have hocc : ∀ j, c j = c a ∨ c j = c a + w := fun j => by
      by_cases h : j = a
      · left; rw [h]
      · right; rw [hall j h, ← hw, add_sub_cancel]
    have hv := gp_viewP2 c (c a) w hwu hocc ⟨a, rfl⟩
      ⟨i0, by rw [hall i0 hi0, ← hw, add_sub_cancel]⟩
    rw [hv] at hd
    exact hP2 (gp_east _ (((gp_frame_spec w hwu).2 _).2.1 hd.symm))

theorem gp_case1 (u : GRule) (hP2 : u.move gp_V2 ≠ .east) (s0 : Fin 3 → ℤ × ℤ)
    (hs0 : ¬ Gathered s0) :
    ∃ e : GExecution infiniteGridRrAxes ⟨3, by norm_num, s0⟩ u, ¬ Gathers e.pos := by
  have hng : ∀ t, ¬ Gathered (gp_c1pos u s0 t) := by
    intro t
    induction t with
    | zero => exact hs0
    | succ t ih =>
      refine gp_c1_step u hP2 _ _ ih ⟨t % 3, Nat.mod_lt _ gp_hk⟩ ?_ ?_
      · show (if t % 3 = t % 3 then _ else _) = _
        rw [ite_eq_left rfl]
      · intro j hj
        show (if j.val = t % 3 then _ else _) = _
        rw [ite_eq_right (fun h => hj (Fin.ext h))]
  refine ⟨{ pos := gp_c1pos u s0
            active := rrSchedule 3 gp_hk
            frame := fun t j => gp_c1fr (gp_c1pos u s0 t) (gp_c1pos u s0 t j)
            start := rfl
            step_active := fun t j hj => ?_
            step_idle := fun t j hj => ?_
            sched := ?_ }, ?_⟩
  · show (if j.val = t % 3 then _ else _) = _
    rw [ite_eq_left (gp_act hj)]
    rfl
  · show (if j.val = t % 3 then _ else _) = _
    rw [ite_eq_right (gp_nact hj)]
  · show Schedule.IsSequential (rrSchedule 3 gp_hk) ∧ RoundRobin (rrSchedule 3 gp_hk)
    exact ⟨gp_seq, gp_rr⟩
  · exact not_gathers_of_forall hng

/-! ## Cases (2), (3): the period-6 cycle on two adjacent nodes -/

/-- The cycle: robot `j` is on `P + v` (`true`) or `P` (`false`) after `r + 1` rounds. -/
def gp_tb (r : ℕ) (j : Fin 3) : Bool :=
  ([[false, false, true], [false, true, true], [false, true, false], [true, true, false],
    [true, false, false], [true, false, true]].getD r []).getD j.val false

theorem gp_tb_step : ∀ r, r < 6 → ∀ j : Fin 3,
    gp_tb ((r + 1) % 6) j = if j.val = (r + 1) % 3 then !gp_tb r j else gp_tb r j := by
  decide

theorem gp_tb_both : ∀ r, r < 6 → (∃ j : Fin 3, gp_tb r j = true) ∧ (∃ j : Fin 3, gp_tb r j = false) := by
  decide

/-- The positions of the cycle run. -/
def gp_cpos (s0 : Fin 3 → ℤ × ℤ) (P v : ℤ × ℤ) : ℕ → Fin 3 → ℤ × ℤ
  | 0 => s0
  | t + 1 => fun j => if gp_tb (t % 6) j then P + v else P

/-- The frames of the cycle run. -/
def gp_cfr (g0 : Bool × Bool × Bool) (v : ℤ × ℤ) : ℕ → Fin 3 → Bool × Bool × Bool
  | 0 => fun _ => g0
  | t + 1 => fun j => if gp_tb (t % 6) j then gp_frame (-v) else gp_frame v

theorem gp_cyc_dest (u : GRule) (hP2 : u.move gp_V2 = .east) (P v : ℤ × ℤ) (hv : gp_unit v)
    (r : ℕ) (hr : r < 6) (a : Fin 3) :
    gdest .none u (fun i => if gp_tb r i then P + v else P) (if gp_tb r a then P + v else P)
      (if gp_tb r a then gp_frame (-v) else gp_frame v) = if gp_tb r a then P else P + v := by
  obtain ⟨⟨jt, hjt⟩, ⟨jf, hjf⟩⟩ := gp_tb_both r hr
  cases ha : gp_tb r a
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact gp_p2_dest u hP2 _ P v hv
      (fun i => by by_cases h : gp_tb r i = true <;> simp [h])
      ⟨jf, by simp [hjf]⟩ ⟨jt, by simp [hjt]⟩
  · simp only [↓reduceIte]
    have := gp_p2_dest u hP2 (fun i => if gp_tb r i then P + v else P) (P + v) (-v)
      (gp_unit_neg hv) (fun i => by by_cases h : gp_tb r i = true <;> simp [h])
      ⟨jt, by simp [hjt]⟩ ⟨jf, by simp [hjf]⟩
    rw [add_neg_cancel_right] at this
    exact this

/-- **The cycle never gathers.** -/
theorem gp_cycle (u : GRule) (hP2 : u.move gp_V2 = .east) (s0 : Fin 3 → ℤ × ℤ) (P v : ℤ × ℤ)
    (hv : gp_unit v) (g0 : Bool × Bool × Bool) (h0 : gdest .none u s0 (s0 0) g0 = P)
    (h1 : s0 1 = P) (h2 : s0 2 = P + v) :
    ∃ e : GExecution infiniteGridRrAxes ⟨3, by norm_num, s0⟩ u, ¬ Gathers e.pos := by
  refine ⟨{ pos := gp_cpos s0 P v
            active := rrSchedule 3 gp_hk
            frame := gp_cfr g0 v
            start := rfl
            step_active := fun t j hj => ?_
            step_idle := fun t j hj => ?_
            sched := ?_ }, ?_⟩
  · have hj' := gp_act hj
    cases t with
    | zero =>
      have hj0 : j = 0 := Fin.ext (by simpa using hj')
      subst hj0
      show (if gp_tb 0 0 then P + v else P) = gdest .none u s0 (s0 0) g0
      rw [h0]
      rfl
    | succ t =>
      have hr : t % 6 < 6 := Nat.mod_lt _ (by norm_num)
      show (if gp_tb ((t + 1) % 6) j then P + v else P) =
        gdest .none u (fun i => if gp_tb (t % 6) i then P + v else P)
          (if gp_tb (t % 6) j then P + v else P)
          (if gp_tb (t % 6) j then gp_frame (-v) else gp_frame v)
      rw [gp_cyc_dest u hP2 P v hv (t % 6) hr j]
      have e1 : (t + 1) % 6 = (t % 6 + 1) % 6 := by omega
      have e2 : j.val = (t % 6 + 1) % 3 := by omega
      rw [e1, gp_tb_step _ hr j, ite_eq_left e2]
      cases gp_tb (t % 6) j <;> rfl
  · have hj' := gp_nact hj
    cases t with
    | zero =>
      fin_cases j
      · exact absurd rfl hj'
      · show (if gp_tb 0 1 then P + v else P) = s0 1
        rw [h1]; rfl
      · show (if gp_tb 0 2 then P + v else P) = s0 2
        rw [h2]; rfl
    | succ t =>
      have hr : t % 6 < 6 := Nat.mod_lt _ (by norm_num)
      show (if gp_tb ((t + 1) % 6) j then P + v else P) = (if gp_tb (t % 6) j then P + v else P)
      have e1 : (t + 1) % 6 = (t % 6 + 1) % 6 := by omega
      have e2 : ¬ j.val = (t % 6 + 1) % 3 := by omega
      rw [e1, gp_tb_step _ hr j, ite_eq_right e2]
  · show Schedule.IsSequential (rrSchedule 3 gp_hk) ∧ RoundRobin (rrSchedule 3 gp_hk)
    exact ⟨gp_seq, gp_rr⟩
  · refine not_gathers_of_forall fun t hg => ?_
    cases t with
    | zero =>
      have e : s0 1 = s0 2 := hg 1 2
      rw [h1, h2] at e
      exact gp_unit_ne hv (add_left_cancel (a := P) (by rw [← e, add_zero]))
    | succ t =>
      obtain ⟨⟨jt, hjt⟩, ⟨jf, hjf⟩⟩ := gp_tb_both (t % 6) (Nat.mod_lt _ (by norm_num))
      have e : (if gp_tb (t % 6) jt then P + v else P) = (if gp_tb (t % 6) jf then P + v else P) :=
        hg jt jf
      rw [hjt, hjf] at e
      simp only [↓reduceIte, Bool.false_eq_true] at e
      exact gp_unit_ne hv (add_eq_left.mp e)

/-! ## The starts -/

/-- Three robots on a row. -/
def gp_sI : Fin 3 → ℤ × ℤ := ![(0, 0), (1, 0), (2, 0)]
/-- Three robots on a corner. -/
def gp_sL : Fin 3 → ℤ × ℤ := ![(0, 0), (1, 0), (1, 1)]

theorem gp_classI : Models.occClass_infinite_grid_rr none ⟨3, by norm_num, gp_sI⟩ := by
  show ∃ x y z : ℤ × ℤ, gridGraph.Adj x y ∧ gridGraph.Adj y z ∧ x ≠ z ∧
    occupied gp_sI = {x, y, z}
  exact ⟨(0, 0), (1, 0), (2, 0), gridGraph_adj.2 rfl, gridGraph_adj.2 rfl, by decide, by decide⟩

theorem gp_classL : Models.occClass_infinite_grid_rr none ⟨3, by norm_num, gp_sL⟩ := by
  show ∃ x y z : ℤ × ℤ, gridGraph.Adj x y ∧ gridGraph.Adj y z ∧ x ≠ z ∧
    occupied gp_sL = {x, y, z}
  exact ⟨(0, 0), (1, 0), (1, 1), gridGraph_adj.2 rfl, gridGraph_adj.2 rfl, by decide, by decide⟩

theorem gp_ngI : ¬ Gathered gp_sI := fun h => absurd (h 0 1) (by decide)
theorem gp_ngL : ¬ Gathered gp_sL := fun h => absurd (h 0 1) (by decide)

theorem gp_gsym_id (z : ℤ × ℤ) : gsym (false, false, false) z = z := by
  obtain ⟨a, b⟩ := z; simp [gsym]

theorem gp_zero_add (z : ℤ × ℤ) : ((0, 0) : ℤ × ℤ) + z = z := zero_add z

theorem gp_I_dest (u : GRule) (hI : u.move gp_VI = .east) :
    gdest .none u gp_sI (gp_sI 0) (false, false, false) = (1, 0) := by
  have hv : gview .none gp_sI (0, 0) (false, false, false) = gp_VI := by
    refine gp_view_of gp_sI (0, 0) _ (fun z => z = (0, 0) ∨ z = (1, 0) ∨ z = (2, 0)) (fun z => ?_)
    rw [gp_gsym_id, gp_zero_add]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j <;> decide
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  show (0, 0) + gsym (false, false, false)
    (u.move (gview .none gp_sI (0, 0) (false, false, false))).delta = (1, 0)
  rw [hv, hI]
  decide

theorem gp_L_dest (u : GRule) (hL : u.move gp_VL = .east) :
    gdest .none u gp_sL (gp_sL 0) (false, false, false) = (1, 0) := by
  have hv : gview .none gp_sL (0, 0) (false, false, false) = gp_VL := by
    refine gp_view_of gp_sL (0, 0) _ (fun z => z = (0, 0) ∨ z = (1, 0) ∨ z = (1, 1)) (fun z => ?_)
    rw [gp_gsym_id, gp_zero_add]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j <;> decide
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  show (0, 0) + gsym (false, false, false)
    (u.move (gview .none gp_sL (0, 0) (false, false, false))).delta = (1, 0)
  rw [hv, hL]
  decide

/-- **Cases (1)-(3)**: a rule that does not move a `P₂` robot onto its partner, or moves an end
of a straight or bent three-node path to its middle, fails on some start of class `none`. -/
theorem grid_P3_cases123 (u : GRule)
    (h : u.move (fun z => if z = (0, 0) ∨ z = (1, 0) then 1 else 0) ≠ .east ∨
      u.move (fun z => if z = (0, 0) ∨ z = (1, 0) ∨ z = (2, 0) then 1 else 0) = .east ∨
      u.move (fun z => if z = (0, 0) ∨ z = (1, 0) ∨ z = (1, 1) then 1 else 0) = .east) :
    ∃ w : GInstance, Models.occClass_infinite_grid_rr none w ∧
      ∃ e : GExecution infiniteGridRrAxes w u, ¬ Gathers e.pos := by
  rcases h with h1 | h2 | h3
  · exact ⟨_, gp_classI, gp_case1 u h1 gp_sI gp_ngI⟩
  · by_cases hP : u.move gp_V2 = .east
    · exact ⟨_, gp_classI, gp_cycle u hP gp_sI (1, 0) (1, 0) (Or.inl rfl) (false, false, false)
        (gp_I_dest u h2) rfl (by decide)⟩
    · exact ⟨_, gp_classI, gp_case1 u hP gp_sI gp_ngI⟩
  · by_cases hP : u.move gp_V2 = .east
    · exact ⟨_, gp_classL, gp_cycle u hP gp_sL (1, 0) (0, 1) (Or.inr (Or.inr (Or.inl rfl)))
        (false, false, false) (gp_L_dest u h3) rfl (by decide)⟩
    · exact ⟨_, gp_classL, gp_case1 u hP gp_sL gp_ngL⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridP3
