module

public import MobilityMatters.Survey.ExplorationLuminous.GridNagahamaRun

@[expose] public section

/-!
# [Nagahama2022Grid] §4.2.3: three robots, one colour, on the egocentric grid engine (12 Nov 2026)

[Nagahama2022Grid] §4.2.3 (FSYNC, `φ = 2`, one colour, a common chirality, `k = 3`): "In
executions of Algorithm 1, robots do not change their colors and robots with different colors do
not occupy a single node.  Therefore, by representing the robot of color `W` in Algorithm 1 with
two robots of color `G`, we can construct a terminating exploration algorithm".

**The program** (`tProgram`): three robots of the one colour; a robot reads a node with one robot
as `G`, with two as `W`, with three as the tower `{G, W}` (`tr`), reads its own colour the same way
on its node (`ownCol3`), and applies the rule table of `GridNagahama.lean` (R1–R10, and R11, R12
for the `2 × 2` grid).  The designated start is `GridNagahamaRun`'s, with the robot `W` replaced by
the robots `1` and `2` on one node.

**Simulated first** (`search/grid-ego-three/sim3.py`, every grid `1 ≤ a, b ≤ 16`, every
combination of the three robots' choices among the enabled rules in the four rotations): no
failure, the scheduler never has a choice, the `W`-tower never splits.

**The proof**: robot `0` sees what `G` sees in Algorithm 1, robots `1` and `2` see what `W` sees
(`localCell3_eq`: the counts `1`, `2`, `3` are read as `G`, `W`, `{G, W}`), so in every round robot
`0` takes `G`'s step and robots `1`, `2` both take `W`'s (`robot_step3`); the run is the abstract
run `stepA` of `GridNagahama.lean` (`step_corr3`), which explores every grid and ends (`runA`).

Row: `Nagahama2022Grid_grid_fsync_stop_chirality_phi2_1`.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridNagahama.Three

open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GridEgo
open MobilityMatters.Survey.ExplorationLuminous.GridNagahama

/-! ## The program -/

/-- A node with `k` robots, read in the colours of Algorithm 1: one robot is `G`, two are `W`,
three are the tower `{G, W}`. -/
def tr : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (0, 1)
  | 3 => (1, 1)
  | k => (k, k)

open Classical in
/-- What a robot reads on a cell of its view, in the colours of Algorithm 1. -/
noncomputable def localCell3 (v : HopView (ℤ × ℤ) (Fin 1)) (δ : ℤ × ℤ) : Cell :=
  if δ ∈ v.visible then some (tr (Multiset.card (v.colours δ))) else none

/-- The robot's own colour: `W` on a node of two robots, `G` otherwise. -/
def ownCol3 (k : ℕ) : Col := if k = 2 then cW else cG

/-- **The Compute phase**: the rule table of Algorithm 1 on the cells read in its colours. -/
noncomputable def logic3 (v : HopView (ℤ × ℤ) (Fin 1)) : RobotAct (ℤ × ℤ) :=
  match decideN (ownCol3 (Multiset.card (v.colours 0))) (localCell3 v) with
  | some x => .step x.2
  | none => .stay

/-- The role of a robot: robot `0` is `G`, robots `1` and `2` together are `W`. -/
def rl (i : Fin 3) : Bool := decide (i.val = 0)

/-- The designated start: robot `0` on `G`'s node, robots `1` and `2` on `W`'s. -/
def initNat3 (a b : ℕ) (i : Fin 3) : ℕ × ℕ := initNat a b (if rl i then 0 else 1)

theorem initNat3_lt {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (i : Fin 3) :
    (initNat3 a b i).1 < a ∧ (initNat3 a b i).2 < b := initNat_lt ha hb _

/-- **The program of §4.2.3**: three robots, one colour, one state. -/
noncomputable def tProgram : EgoProgram 1 1 where
  robots := 3
  initPos a b ha hb i := (⟨(initNat3 a b i).1, (initNat3_lt ha hb i).1⟩,
    ⟨(initNat3 a b i).2, (initNat3_lt ha hb i).2⟩)
  init := 0
  initLight := 0
  startLights _ := 0
  compute st v := (st, 0, logic3 v)
  stopped _ := False
  staysWhenStopped _ _ h := h.elim

/-- **The algorithm**: three robots, one colour, one state. -/
noncomputable def tAlg : EgoAlgorithm := ⟨1, 1, tProgram⟩

/-! ## The view, read in the colours of Algorithm 1 -/

/-- The node of a robot in the abstract run `s` (`G` first, `W` second). -/
def posOf (s : (ℤ × ℤ) × (ℤ × ℤ)) (i : Fin 3) : ℤ × ℤ := if rl i then s.1 else s.2
/-- The node of the other role. -/
def partner (s : (ℤ × ℤ) × (ℤ × ℤ)) (i : Fin 3) : ℤ × ℤ := if rl i then s.2 else s.1

/-- **The configuration and the abstract run agree**: robot `0` is on `G`'s node, robots `1` and
`2` on `W`'s. -/
def CorrN3 {a b : ℕ} (c : Fin 3 → (Fin a × Fin b) × Fin 1) (s : (ℤ × ℤ) × (ℤ × ℤ)) : Prop :=
  gAx (c 0).1 = s.1 ∧ gAx (c 1).1 = s.2 ∧ gAx (c 2).1 = s.2

theorem rl_0 : rl 0 = true := rfl
theorem rl_1 : rl 1 = false := rfl
theorem rl_2 : rl 2 = false := rfl
theorem posOf_0 (s : (ℤ × ℤ) × (ℤ × ℤ)) : posOf s 0 = s.1 := rfl
theorem posOf_1 (s : (ℤ × ℤ) × (ℤ × ℤ)) : posOf s 1 = s.2 := rfl
theorem posOf_2 (s : (ℤ × ℤ) × (ℤ × ℤ)) : posOf s 2 = s.2 := rfl
theorem partner_0 (s : (ℤ × ℤ) × (ℤ × ℤ)) : partner s 0 = s.2 := rfl
theorem partner_1 (s : (ℤ × ℤ) × (ℤ × ℤ)) : partner s 1 = s.1 := rfl
theorem partner_2 (s : (ℤ × ℤ) × (ℤ × ℤ)) : partner s 2 = s.1 := rfl

theorem corr_pos {a b : ℕ} {c : Fin 3 → (Fin a × Fin b) × Fin 1} {s : (ℤ × ℤ) × (ℤ × ℤ)}
    (hc : CorrN3 c s) (j : Fin 3) : gAx (c j).1 = posOf s j := by
  obtain ⟨h0, h1, h2⟩ := hc
  fin_cases j <;> simp [posOf, rl, h0, h1, h2]

section view
variable {a b : ℕ} (adv : Fin 3 → GFrame) (c : Fin 3 → (Fin a × Fin b) × Fin 1) (i : Fin 3)

theorem mem_visible3 (δ : ℤ × ℤ) (hδ : mNorm δ ≤ 2) :
    δ ∈ (egoView a b 2 adv c i).visible ↔ InG a b (gAx (c i).1 + (adv i).bwd δ) := by
  simp only [egoView, Set.mem_ofPred_eq, GFrame.fwd_eq_iff]
  constructor
  · rintro ⟨w, -, hw⟩
    rw [← hw, add_sub_cancel]; exact inG_gAx w
  · intro h
    refine ⟨nodeAt _ h, ?_, ?_⟩
    · rw [gAx_nodeAt, add_sub_cancel_left, GFrame.mNorm_bwd]; exact hδ
    · rw [gAx_nodeAt, add_sub_cancel_left]

theorem card_view3 (δ : ℤ × ℤ) (hδ : mNorm δ ≤ 2) :
    Multiset.card ((egoView a b 2 adv c i).colours δ) =
      ∑ j : Fin 3, if gAx (c j).1 - gAx (c i).1 = (adv i).bwd δ then 1 else 0 := by
  have key : ∀ j : Fin 3, (mNorm (gAx (c j).1 - gAx (c i).1) ≤ 2 ∧
      (adv i).fwd (gAx (c j).1 - gAx (c i).1) = δ) ↔
      gAx (c j).1 - gAx (c i).1 = (adv i).bwd δ := by
    intro j
    rw [GFrame.fwd_eq_iff]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h, GFrame.mNorm_bwd]; exact hδ, h⟩⟩
  simp only [egoView, Multiset.card_map, Finset.card_val, key]
  rw [Finset.card_filter]

end view

/-- **The translation is exact**: a node with `[d = 0]` robots of the robot's role and
`[d = po]` of the other role (two robots for `W`, one for `G`) reads as `cellAt` reads it. -/
theorem tr_eq' (p q : Prop) [Decidable p] [Decidable q] (g : Bool) :
    some (tr ((if p then (if g then 1 else 2) else 0) + (if q then (if g then 2 else 1) else 0))) =
      some ((if p ∧ colOf g = cG then 1 else 0) + (if q ∧ pcOf g = cG then 1 else 0),
        (if p ∧ colOf g = cW then 1 else 0) + (if q ∧ pcOf g = cW then 1 else 0)) := by
  by_cases hp : p <;> by_cases hq : q <;> cases g <;> simp [hp, hq, tr, colOf, pcOf, cG, cW]

theorem tr_eq (d po : ℤ × ℤ) (g : Bool) :
    some (tr ((if d = 0 then (if g then 1 else 2) else 0) + (if d = po then (if g then 2 else 1) else 0))) =
      some ((if d = 0 ∧ colOf g = cG then 1 else 0) + (if d = po ∧ pcOf g = cG then 1 else 0),
        (if d = 0 ∧ colOf g = cW then 1 else 0) + (if d = po ∧ pcOf g = cW then 1 else 0)) :=
  tr_eq' _ _ g

theorem sumG (d x : ℤ × ℤ) :
    (((if 0 = d then 1 else 0) + if x = d then 1 else 0) + if x = d then 1 else 0 : ℕ) =
      (if d = 0 then 1 else 0) + if d = x then 2 else 0 := by
  simp only [@eq_comm _ 0 d, @eq_comm _ x d]; split_ifs <;> omega

theorem sumW (d x : ℤ × ℤ) :
    (((if x = d then 1 else 0) + if 0 = d then 1 else 0) + if 0 = d then 1 else 0 : ℕ) =
      (if d = 0 then 2 else 0) + if d = x then 1 else 0 := by
  simp only [@eq_comm _ 0 d, @eq_comm _ x d]; split_ifs <;> omega

section view2
variable {a b : ℕ} (adv : Fin 3 → GFrame) (c : Fin 3 → (Fin a × Fin b) × Fin 1) (i : Fin 3)

/-- **The view of robot `i`, read in the colours of Algorithm 1**: what the robot of its role
sees in Algorithm 1, in the global frame, through the robot's frame. -/
theorem localCell3_eq (s : (ℤ × ℤ) × (ℤ × ℤ)) (hc : CorrN3 c s) (δ : ℤ × ℤ) (hδ : mNorm δ ≤ 2) :
    localCell3 (egoView a b 2 adv c i) δ =
      cellR a b (posOf s i) (partner s i) (colOf (rl i)) (pcOf (rl i)) ((adv i).bwd δ) := by
  have hP : InG a b (posOf s i) := by rw [← corr_pos hc i]; exact inG_gAx _
  have hpos := corr_pos hc
  unfold localCell3 cellR cellAt
  rw [card_view3 adv c i δ hδ, mem_visible3 adv c i δ hδ, Fin.sum_univ_three, hpos 0, hpos 1,
    hpos 2, hpos i]
  have hiff : InG a b (posOf s i + (adv i).bwd δ) ↔
      (-((posOf s i).1.toNat : ℤ) ≤ ((adv i).bwd δ).1 ∧
        ((adv i).bwd δ).1 ≤ (((a : ℤ) - 1 - (posOf s i).1).toNat : ℤ) ∧
        -((posOf s i).2.toNat : ℤ) ≤ ((adv i).bwd δ).2 ∧
        ((adv i).bwd δ).2 ≤ (((b : ℤ) - 1 - (posOf s i).2).toNat : ℤ)) := by
    unfold InG at hP ⊢; simp only [Prod.fst_add, Prod.snd_add]; omega
  by_cases hin : InG a b (posOf s i + (adv i).bwd δ)
  · rw [if_pos hin, if_pos (hiff.1 hin)]
    set d := (adv i).bwd δ
    have := tr_eq d (partner s i - posOf s i) (rl i)
    rw [← this]
    clear this
    clear_value d
    congr 2
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
    · simp only [posOf_0, posOf_1, posOf_2, partner_0, rl_0, sub_self, if_true]
      exact sumG _ _
    · simp only [posOf_0, posOf_1, posOf_2, partner_1, rl_1, sub_self, Bool.false_eq_true,
        if_false]
      exact sumW _ _
    · simp only [posOf_0, posOf_1, posOf_2, partner_2, rl_2, sub_self, Bool.false_eq_true,
        if_false]
      exact sumW _ _
  · rw [if_neg hin, if_neg (fun h => hin (hiff.2 h))]

end view2


/-! ## One robot, one round -/

/-- The system of the program on the grid of `a` rows and `b` columns. -/
noncomputable abbrev TSys (a b : ℕ) := egoSystem a b 2 (Fin 1) tProgram.robots
/-- The algorithm of the program on that grid. -/
noncomputable abbrev TAlg (a b : ℕ) := tProgram.toAlgorithm a b 2

theorem move_step3 {a b : ℕ} (adv : Fin 3 → GFrame) (c : Fin 3 → (Fin a × Fin b) × Fin 1)
    (i : Fin 3) (m : ℤ × ℤ) (hm : mNorm m = 1) (hin : InG a b (gAx (c i).1 + m)) :
    gAx ((TSys a b).move adv c i (.step ((adv i).fwd m))) = gAx (c i).1 + m := by
  have h : ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (c i).1) = 1 ∧
      (adv i).fwd (gAx w - gAx (c i).1) = (adv i).fwd m :=
    ⟨nodeAt _ hin, by rw [gAx_nodeAt, add_sub_cancel_left]; exact hm,
      by rw [gAx_nodeAt, add_sub_cancel_left]⟩
  show gAx (if h : _ then Classical.choose h else (c i).1) = _
  rw [dif_pos h]
  have := GFrame.fwd_injective _ (Classical.choose_spec h).2
  exact eq_add_of_sub_eq' this

/-- In a tower no rule is enabled, whatever colour the robot reads. -/
theorem tower_cell' {a b : ℕ} (P : ℤ × ℤ) (c' col pc : Col) :
    (own c').ok (cellR a b P P col pc (0, 0)) = false := by
  have hcell : cellR a b P P col pc (0, 0) = some ((if col = cG then 1 else 0) +
      (if pc = cG then 1 else 0), (if col = cW then 1 else 0) + (if pc = cW then 1 else 0)) := by
    unfold cellR cellAt; simp
  rw [hcell]
  clear hcell
  revert c' col pc; decide

/-- The colour a robot reads on its node: `G` in a tower, the colour of its role otherwise. -/
theorem own_card {a b : ℕ} (adv : Fin 3 → GFrame) (c : Fin 3 → (Fin a × Fin b) × Fin 1)
    (s : (ℤ × ℤ) × (ℤ × ℤ)) (hc : CorrN3 c s) (i : Fin 3) :
    ownCol3 (Multiset.card ((egoView a b 2 adv c i).colours 0)) =
      if posOf s i = partner s i then cG else colOf (rl i) := by
  rw [card_view3 adv c i 0 (by decide), GFrame.bwd_zero, Fin.sum_univ_three, corr_pos hc 0,
    corr_pos hc 1, corr_pos hc 2, corr_pos hc i]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl <;>
    simp only [posOf_0, posOf_1, posOf_2, partner_0, partner_1, partner_2, rl_0, rl_1, rl_2,
      sub_self, sub_eq_zero] <;>
    by_cases h : s.1 = s.2 <;> simp [h, eq_comm (a := s.2), ownCol3, colOf, cG, cW]

/-- **One robot, one round**: it takes the step of its role in Algorithm 1 (none in a tower). -/
theorem robot_step3 {a b : ℕ} (adv : Fin 3 → GFrame)
    (cfg : Fin 3 → ((Fin a × Fin b) × Fin 1) × Fin 1) (s : (ℤ × ℤ) × (ℤ × ℤ))
    (hc : CorrN3 (fun j => (cfg j).1) s) (i : Fin 3) (hor : (adv i).mirror = false) :
    gAx (step (TSys a b) (TAlg a b) Set.univ adv cfg i).1.1 =
      posOf s i + mvOf (outR a b (posOf s i) (partner s i) (colOf (rl i)) (pcOf (rl i))) := by
  have hpos := step_active_position (TSys a b) (TAlg a b) Set.univ adv cfg (Set.mem_univ i)
  change _ = (TSys a b).move adv (fun j => (cfg j).1) i
    (logic3 (egoView a b 2 adv (fun j => (cfg j).1) i)) at hpos
  have hP : gAx (cfg i).1.1 = posOf s i := corr_pos hc i
  have hPin : InG a b (posOf s i) := by rw [← hP]; exact inG_gAx _
  have hcong : ∀ col', outcomes col' (localCell3 (egoView a b 2 adv (fun j => (cfg j).1) i)) =
      outcomes col' (fun δ => cellR a b (posOf s i) (partner s i) (colOf (rl i)) (pcOf (rl i))
        ((adv i).bwd δ)) := fun col' =>
    outcomes_congr _ _ _ (fun δ hδ => localCell3_eq adv _ i s hc δ (diamond_norm δ hδ))
  have hown := own_card adv (fun j => (cfg j).1) s hc i
  rw [outR_cellR]
  by_cases hT : posOf s i = partner s i
  · rw [if_pos hT] at hown
    have hnil : ∀ c', outcomes c' (cellR a b (posOf s i) (partner s i) (colOf (rl i))
        (pcOf (rl i))) = [] := by
      intro c'; apply outcomes_centre; rw [← hT]; exact tower_cell' _ _ _ _
    have hl : logic3 (egoView a b 2 adv (fun j => (cfg j).1) i) = .stay := by
      unfold logic3
      rw [hown, decideN_eq, hcong, head_frame (adv i) hor _ _ (by rw [hnil]; simp), hnil]
      rfl
    rw [hpos, hl, hnil, mvOf_nil, add_zero, ← hP]; rfl
  · rw [if_neg hT] at hown
    have hdet := det_real a b (posOf s i) (partner s i) (rl i)
    have hl : logic3 (egoView a b 2 adv (fun j => (cfg j).1) i) =
        match (outcomes (colOf (rl i)) (cellR a b (posOf s i) (partner s i) (colOf (rl i))
          (pcOf (rl i)))).head? with
        | some x => .step ((adv i).fwd x.2)
        | none => .stay := by
      unfold logic3
      rw [hown, decideN_eq, hcong, head_frame (adv i) hor _ _ hdet.1]
      cases (outcomes (colOf (rl i)) (cellR a b (posOf s i) (partner s i) (colOf (rl i))
        (pcOf (rl i)))).head? <;> rfl
    rcases hh : (outcomes (colOf (rl i)) (cellR a b (posOf s i) (partner s i) (colOf (rl i))
        (pcOf (rl i)))).head? with _ | x
    · rw [hh] at hl
      rw [hpos, hl, mvOf_none hh, add_zero, ← hP]; rfl
    · rw [hh] at hl
      obtain ⟨hx1, hx2⟩ := hdet.2 x hh
      have hin := (cellR_isSome hPin _ _ _ _).1 hx2
      rw [hpos, hl, mvOf_some hh]
      rw [← hP] at hin ⊢
      exact move_step3 adv (fun j => (cfg j).1) i x.2 hx1 hin

/-! ## The run of the program is the abstract run -/

theorem step_corr3 {a b : ℕ} (adv : Fin 3 → GFrame) (hor : ∀ i, (adv i).mirror = false)
    (cfg : Fin 3 → ((Fin a × Fin b) × Fin 1) × Fin 1) (s : (ℤ × ℤ) × (ℤ × ℤ))
    (hc : CorrN3 (fun j => (cfg j).1) s) :
    CorrN3 (fun j => (step (TSys a b) (TAlg a b) Set.univ adv cfg j).1) (stepA a b s) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [robot_step3 adv cfg s hc 0 (hor 0)]; rfl
  · rw [robot_step3 adv cfg s hc 1 (hor 1)]; rfl
  · rw [robot_step3 adv cfg s hc 2 (hor 2)]; rfl

theorem start_corr3 (w : GridRobotInstance) :
    CorrN3 (fun j => (Assumptions.Model.Topology.GridEgo.startConfig
        Assumptions.Engine.Start.Designated.meaning tProgram w 2 j).1) (startA w.a w.b) :=
  ⟨(start_corr w).1, (start_corr w).2.1, (start_corr w).2.1⟩

theorem conf_eq_of3 {a b : ℕ} (c c' : Fin 3 → ((Fin a × Fin b) × Fin 1) × Fin 1)
    (h : ∀ j, gAx (c j).1.1 = gAx (c' j).1.1) : c = c' := by
  funext j
  exact Prod.ext (Prod.ext (gAx_injective _ _ (h j)) (Subsingleton.elim _ _)) (Subsingleton.elim _ _)

/-- **§4.2.3 explores every grid and stops**: in every run the environment allows (any
rotations, FSYNC, no fault), every node is visited and the configuration is eventually
constant. -/
theorem t_solves (w : GridRobotInstance) :
    Assumptions.Model.Topology.GridEgo.task Models.parts_grid_fsync_stop_chirality_phi2 tAlg w := by
  intro e h0 henv hrun
  have hfs : ∀ t, e.sched t = Set.univ := hrun
  have hnf : NoFaults e := henv.2.2.1
  have hor : ∀ t i, (e.adv t i).mirror = false := fun t i => henv.1 t i trivial
  have hstep : ∀ t, e.conf (t + 1) =
      step (TSys w.a w.b) (TAlg w.a w.b) Set.univ (e.adv t) (e.conf t) := by
    intro t; funext i
    have := hnf t i
    rw [RelaxedExecution.FollowsStep, hfs t] at this
    exact this
  have hcorr : ∀ n, CorrN3 (fun j => (e.conf n j).1) ((stepA w.a w.b)^[n] (startA w.a w.b)) := by
    intro n
    induction n with
    | zero => rw [h0]; exact start_corr3 w
    | succ n ih =>
      rw [hstep n, Function.iterate_succ_apply']
      exact step_corr3 (e.adv n) (hor n) _ _ ih
  obtain ⟨hcov, T, s, hT, hfix⟩ := runA w.ha w.hb
  have habs : ∀ m, (stepA w.a w.b)^[T + m] (startA w.a w.b) = s := iterate_fixed hT hfix
  have hfinal : ∀ m, e.conf (T + m) = e.conf T := by
    intro m
    apply conf_eq_of3
    intro j
    have cA := corr_pos (hcorr (T + m)) j
    have cB := corr_pos (hcorr T) j
    rw [habs] at cA
    rw [show T = T + 0 by rfl, habs] at cB
    exact cA.trans cB.symm
  refine ⟨fun v => ?_, T, fun t ht => ?_⟩
  · obtain ⟨n, hn⟩ := hcov (gAx v).1 (gAx v).2 (inG_gAx v).1 (inG_gAx v).2.1 (inG_gAx v).2.2.1
      (inG_gAx v).2.2.2
    obtain ⟨c0, c1, -⟩ := hcorr n
    rcases hn with h | h
    · exact ⟨n, ⟨0, by decide⟩, gAx_injective _ _ (c0.trans h)⟩
    · exact ⟨n, ⟨1, by decide⟩, gAx_injective _ _ (c1.trans h)⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact hfinal m

/-! ## The row -/

theorem tAlg_admissible :
    Assumptions.Model.Topology.GridEgo.Admissible Models.parts_grid_fsync_stop_chirality_phi2 true tAlg :=
  ⟨⟨le_rfl, rfl⟩, fun h => absurd h (by decide)⟩

open MobilityMatters.Formalization in
/-- **[Nagahama2022Grid] §4.2.3, as generated**: an algorithm of at most three robots and one
colour explores every grid and stops (FSYNC, common chirality, `φ = 2`).  The witness is
Algorithm 1 with `W` read as two robots on one node: three robots, one colour, one state (the
robots are oblivious). -/
theorem Nagahama2022Grid_grid_fsync_stop_chirality_phi2_1 :
    Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_fsync_stop_chirality_phi2_1
      Models.model_grid_fsync_stop_chirality_phi2
      Models.model_grid_fsync_stop_chirality_phi2_assumptions :=
  ⟨⟨tAlg, tAlg_admissible⟩, fun _ => le_rfl, fun _ => le_rfl, trivial, trivial,
    ⟨grid1, And.intro trivial trivial⟩, fun w _ => t_solves w⟩

end MobilityMatters.Survey.ExplorationLuminous.GridNagahama.Three
#print axioms MobilityMatters.Survey.ExplorationLuminous.GridNagahama.Three.Nagahama2022Grid_grid_fsync_stop_chirality_phi2_1
