module

public import MobilityMatters.Survey.ExplorationLuminous.GridNagahama
public import MobilityMatters.Survey.ExplorationLuminous.Models.GridFsyncStopChiralityPhi2
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.GridFsyncStopChiralityPhi2

@[expose] public section

/-!
# [Nagahama2022Grid] Algorithm 1 in the generated model (12 Nov 2026)

The rule table of `GridNagahama.lean` run by the egocentric grid engine (`Assemble/GridEgo.lean`)
in the model of the variant `grid-fsync-stop-chirality-phi2`:

* **The view, read as cells** (`localCell_eq`): on each cell of its diamond a robot reads
  "outside" or the numbers of `G` and `W` robots; in its frame this is the global situation
  (`cellR`: the distances to the walls, the partner's offset) read through the frame.
* **The program** (`nProgram`): the robot reads its own colour on its node (in a tower it reads
  `G`: the engine gives no separate own light), applies the first enabled rule of the table in
  any of the four rotations, and stays when no rule is enabled.  The designated start is the
  paper's (`G` west of `W` in a corner), with the per-grid starts of `startA` for the narrow
  grids; the colours of the start come from `startLights` (the reviewed table of the generator).
* **One round** (`robot_step`, `step_corr`): by the determinism of the table (`det_all`) and the
  frame lemma (`head_frame`), a round of the program is a round of the abstract run `stepA`;
  in a tower both robots stay and show `G`.
* **The goal** (`n_solves`): every node is visited (`runA`), and the configuration is constant
  from the round after the abstract run's fixed point.

Row: `Nagahama2022Grid_grid_fsync_stop_chirality_phi2_0`.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridNagahama

open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GridEgo

def other (i : Fin 2) : Fin 2 := ⟨1 - i.val, by omega⟩

theorem rot_zero_vec (k : ℕ) : rot k (0, 0) = (0, 0) := by
  unfold rot
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [qRot]

theorem outcomes_centre (col : Col) (cell : ℤ × ℤ → Cell)
    (h : (own col).ok (cell (0, 0)) = false) : outcomes col cell = [] := by
  unfold outcomes
  simp only [List.flatMap_eq_nil_iff, List.filterMap_eq_nil_iff, List.mem_filter]
  intro r hr k _
  have hrc : r.col = col := by simpa using hr.2
  have : r.matches k cell = false := by
    unfold Rule.matches
    rw [List.all_eq_false]
    exact ⟨(0, 0), by decide, by simp [Rule.at, hrc, rot_zero_vec, h]⟩
  simp [this]

/-- Every rule keeps the robot's colour. -/
theorem rules_newc : ∀ r ∈ rules, r.newc = r.col := by decide

theorem outcomes_col (col : Col) (cell : ℤ × ℤ → Cell) (x : Col × (ℤ × ℤ))
    (hx : x ∈ outcomes col cell) : x.1 = col := by
  unfold outcomes at hx
  simp only [List.mem_flatMap, List.mem_filter, List.mem_filterMap] at hx
  obtain ⟨r, ⟨hr, hc⟩, k, -, hm⟩ := hx
  split_ifs at hm
  cases hm
  simp only [decide_eq_true_eq] at hc
  simp [rules_newc r hr, hc]

theorem GFrame.mNorm_bwd (f : GFrame) (v : ℤ × ℤ) : mNorm (f.bwd v) = mNorm v := by
  rw [← GFrame.mNorm_fwd f (f.bwd v), GFrame.fwd_bwd]

theorem GFrame.fwd_eq_iff (f : GFrame) (x δ : ℤ × ℤ) : f.fwd x = δ ↔ x = f.bwd δ :=
  ⟨fun h => h ▸ (GFrame.bwd_fwd f x).symm, fun h => h ▸ GFrame.fwd_bwd f δ⟩

/-- A point of the plane is a node of the grid. -/
def InG (a b : ℕ) (p : ℤ × ℤ) : Prop := 0 ≤ p.1 ∧ p.1 < a ∧ 0 ≤ p.2 ∧ p.2 < b

theorem inG_gAx {a b : ℕ} (w : Fin a × Fin b) : InG a b (gAx w) := by
  have := w.1.isLt; have := w.2.isLt
  simp only [InG, gAx]; omega

/-- The node at a point of the grid. -/
def nodeAt {a b : ℕ} (p : ℤ × ℤ) (h : InG a b p) : Fin a × Fin b :=
  (⟨p.1.toNat, by obtain ⟨h1, h2, -, -⟩ := h; omega⟩, ⟨p.2.toNat, by obtain ⟨-, -, h3, h4⟩ := h; omega⟩)

theorem gAx_nodeAt {a b : ℕ} (p : ℤ × ℤ) (h : InG a b p) : gAx (nodeAt p h) = p := by
  obtain ⟨x, y⟩ := p
  simp only [gAx, nodeAt, Prod.mk.injEq]
  unfold InG at h
  simp only at h
  omega

section view
variable {a b : ℕ} (adv : Fin 2 → GFrame) (c : Fin 2 → (Fin a × Fin b) × Col) (i : Fin 2)

theorem mem_visible (δ : ℤ × ℤ) (hδ : mNorm δ ≤ 2) :
    δ ∈ (egoView a b 2 adv c i).visible ↔ InG a b (gAx (c i).1 + (adv i).bwd δ) := by
  simp only [egoView, Set.mem_ofPred_eq, GFrame.fwd_eq_iff]
  constructor
  · rintro ⟨w, -, hw⟩
    rw [← hw, add_sub_cancel]; exact inG_gAx w
  · intro h
    refine ⟨nodeAt _ h, ?_, ?_⟩
    · rw [gAx_nodeAt, add_sub_cancel_left, GFrame.mNorm_bwd]; exact hδ
    · rw [gAx_nodeAt, add_sub_cancel_left]

theorem count_view (δ : ℤ × ℤ) (hδ : mNorm δ ≤ 2) (x : Col) :
    ((egoView a b 2 adv c i).colours δ).count x =
      (if (adv i).bwd δ = 0 ∧ (c i).2 = x then 1 else 0) +
      (if gAx (c (other i)).1 - gAx (c i).1 = (adv i).bwd δ ∧ (c (other i)).2 = x then 1 else 0) := by
  simp only [egoView]
  rw [Multiset.count_map, ← Finset.filter_val, Finset.filter_filter, Finset.card_val,
    Finset.card_filter, Fin.sum_univ_two]
  have key : ∀ j : Fin 2, (mNorm (gAx (c j).1 - gAx (c i).1) ≤ 2 ∧
      (adv i).fwd (gAx (c j).1 - gAx (c i).1) = δ) ∧ x = (c j).2 ↔
      gAx (c j).1 - gAx (c i).1 = (adv i).bwd δ ∧ (c j).2 = x := by
    intro j
    rw [GFrame.fwd_eq_iff]
    constructor
    · rintro ⟨⟨-, h⟩, hx⟩; exact ⟨h, hx.symm⟩
    · rintro ⟨h, hx⟩
      exact ⟨⟨by rw [h, GFrame.mNorm_bwd]; exact hδ, h⟩, hx.symm⟩
  simp only [key]
  fin_cases i
  · simp [other, @eq_comm _ (0 : ℤ × ℤ)]
  · simp [other, @eq_comm _ (0 : ℤ × ℤ)]; rw [add_comm]

end view

/-! ## The view of a robot, read as cells -/

theorem other_zero : other 0 = 1 := rfl
theorem other_one : other 1 = 0 := rfl

theorem diamond_norm : ∀ δ ∈ diamond, mNorm δ ≤ 2 := by decide

theorem GFrame.bwd_zero (f : GFrame) : f.bwd 0 = 0 := by
  have := GFrame.bwd_fwd f 0
  rwa [GFrame.fwd_zero] at this

/-- The cells of a robot at `P` whose partner is at `Q`, in the global frame. -/
def cellR (a b : ℕ) (P Q : ℤ × ℤ) (col pc : Col) : ℤ × ℤ → Cell :=
  cellAt P.1.toNat ((a : ℤ) - 1 - P.1).toNat P.2.toNat ((b : ℤ) - 1 - P.2).toNat col pc (Q - P)

theorem outR_cellR (a b : ℕ) (P Q : ℤ × ℤ) (col pc : Col) :
    outR a b P Q col pc = outcomes col (cellR a b P Q col pc) := rfl

theorem cellR_isSome {a b : ℕ} {P : ℤ × ℤ} (hP : InG a b P) (Q : ℤ × ℤ) (col pc : Col)
    (d : ℤ × ℤ) : (cellR a b P Q col pc d).isSome = true ↔ InG a b (P + d) := by
  unfold cellR cellAt InG at *
  simp only [Prod.fst_add, Prod.snd_add]
  split_ifs with h <;> simp <;> omega

open Classical in
/-- **What a robot reads on a cell of its view**: outside the grid, or the numbers of robots
coloured `G` and `W` on the node. -/
noncomputable def localCell (v : HopView (ℤ × ℤ) Col) (δ : ℤ × ℤ) : Cell :=
  if δ ∈ v.visible then some ((v.colours δ).count cG, (v.colours δ).count cW) else none

section view2
variable {a b : ℕ} (adv : Fin 2 → GFrame) (c : Fin 2 → (Fin a × Fin b) × Col) (i : Fin 2)

theorem localCell_eq (δ : ℤ × ℤ) (hδ : mNorm δ ≤ 2) :
    localCell (egoView a b 2 adv c i) δ =
      cellR a b (gAx (c i).1) (gAx (c (other i)).1) (c i).2 (c (other i)).2 ((adv i).bwd δ) := by
  have hP := inG_gAx (c i).1
  unfold localCell cellR cellAt
  rw [count_view adv c i δ hδ, count_view adv c i δ hδ]
  have hiff : InG a b (gAx (c i).1 + (adv i).bwd δ) ↔
      (-((gAx (c i).1).1.toNat : ℤ) ≤ ((adv i).bwd δ).1 ∧
        ((adv i).bwd δ).1 ≤ (((a : ℤ) - 1 - (gAx (c i).1).1).toNat : ℤ) ∧
        -((gAx (c i).1).2.toNat : ℤ) ≤ ((adv i).bwd δ).2 ∧
        ((adv i).bwd δ).2 ≤ (((b : ℤ) - 1 - (gAx (c i).1).2).toNat : ℤ)) := by
    unfold InG at hP ⊢; simp only [Prod.fst_add, Prod.snd_add]; omega
  by_cases hin : InG a b (gAx (c i).1 + (adv i).bwd δ)
  · rw [if_pos ((mem_visible adv c i δ hδ).2 hin), if_pos (hiff.1 hin)]
    simp only [eq_comm (a := gAx (c (other i)).1 - gAx (c i).1)]
  · rw [if_neg (fun h => hin ((mem_visible adv c i δ hδ).1 h)),
      if_neg (fun h => hin (hiff.2 h))]

theorem colours_zero_count (x : Col) :
    ((egoView a b 2 adv c i).colours 0).count x =
      (if (c i).2 = x then 1 else 0) +
      (if gAx (c (other i)).1 = gAx (c i).1 ∧ (c (other i)).2 = x then 1 else 0) := by
  rw [count_view adv c i 0 (by decide), GFrame.bwd_zero]
  simp [sub_eq_zero]

end view2

/-! ## The program -/

/-- The robot's own colour, read on its node (a tower reads `G`). -/
def ownCol (m : Multiset Col) : Col := if m = {cW} then cW else cG

/-- **The Compute phase**: the rules of Algorithm 1 on the cells of the view, in the colour the
robot reads on its node; no rule enabled: the robot stays. -/
noncomputable def logicN (v : HopView (ℤ × ℤ) Col) : Col × RobotAct (ℤ × ℤ) :=
  match decideN (ownCol (v.colours 0)) (localCell v) with
  | some x => (x.1, .step x.2)
  | none => (ownCol (v.colours 0), .stay)

/-- The designated start, as natural coordinates (`startA`). -/
def initNat (a b : ℕ) (i : Fin 2) : ℕ × ℕ :=
  if i.val = 0 then (0, if b = 2 ∧ 3 ≤ a then 1 else 0)
  else if b = 1 then (if a = 1 then (0, 0) else (1, 0))
  else if b = 2 ∧ 3 ≤ a then (1, 1) else (0, 1)

theorem initNat_lt {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (i : Fin 2) :
    (initNat a b i).1 < a ∧ (initNat a b i).2 < b := by
  unfold initNat; split_ifs <;> simp <;> omega

/-- **The program of Algorithm 1**: two robots, `G` and `W`, two colours, one state. -/
noncomputable def nProgram : EgoProgram 2 1 where
  robots := 2
  initPos a b ha hb i := (⟨(initNat a b i).1, (initNat_lt ha hb i).1⟩,
    ⟨(initNat a b i).2, (initNat_lt ha hb i).2⟩)
  init := 0
  initLight := cG
  startLights i := if i.val = 0 then cG else cW
  compute st v := (st, (logicN v).1, (logicN v).2)
  stopped _ := False
  staysWhenStopped _ _ h := h.elim

/-- **The algorithm**: two robots, two colours, one state. -/
noncomputable def nAlg : EgoAlgorithm := ⟨2, 1, nProgram⟩

/-! ## One robot, one round -/

theorem decideN_eq (col : Col) (cell : ℤ × ℤ → Cell) :
    decideN col cell = (outcomes col cell).head? := rfl

theorem logicN_eq {a b : ℕ} (adv : Fin 2 → GFrame) (c : Fin 2 → (Fin a × Fin b) × Col)
    (i : Fin 2) (hor : (adv i).mirror = false) (col' : Col)
    (hown : ownCol ((egoView a b 2 adv c i).colours 0) = col')
    (hlen : (outcomes col' (cellR a b (gAx (c i).1) (gAx (c (other i)).1) (c i).2
      (c (other i)).2)).length ≤ 1) :
    logicN (egoView a b 2 adv c i) =
      match (outcomes col' (cellR a b (gAx (c i).1) (gAx (c (other i)).1) (c i).2
          (c (other i)).2)).head? with
      | some x => (x.1, .step ((adv i).fwd x.2))
      | none => (col', .stay) := by
  have hcong : outcomes col' (localCell (egoView a b 2 adv c i)) =
      outcomes col' (fun δ => cellR a b (gAx (c i).1) (gAx (c (other i)).1) (c i).2
        (c (other i)).2 ((adv i).bwd δ)) :=
    outcomes_congr _ _ _ (fun δ hδ => localCell_eq adv c i δ (diamond_norm δ hδ))
  unfold logicN
  rw [hown, decideN_eq, hcong, head_frame (adv i) hor col' _ hlen]
  cases (outcomes col' (cellR a b (gAx (c i).1) (gAx (c (other i)).1) (c i).2
    (c (other i)).2)).head? <;> rfl

theorem move_step {a b : ℕ} (adv : Fin 2 → GFrame) (c : Fin 2 → (Fin a × Fin b) × Col)
    (i : Fin 2) (m : ℤ × ℤ) (hm : mNorm m = 1) (hin : InG a b (gAx (c i).1 + m)) :
    gAx ((egoSystem a b 2 Col 2).move adv c i (.step ((adv i).fwd m))) = gAx (c i).1 + m := by
  have h : ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (c i).1) = 1 ∧
      (adv i).fwd (gAx w - gAx (c i).1) = (adv i).fwd m :=
    ⟨nodeAt _ hin, by rw [gAx_nodeAt, add_sub_cancel_left]; exact hm,
      by rw [gAx_nodeAt, add_sub_cancel_left]⟩
  show gAx (if h : _ then Classical.choose h else (c i).1) = _
  rw [dif_pos h]
  have := GFrame.fwd_injective _ (Classical.choose_spec h).2
  exact eq_add_of_sub_eq' this

theorem unit_mem_diamond (v : ℤ × ℤ) (hu : mNorm v = 1) : v ∈ diamond := by
  obtain ⟨y, z⟩ := v
  simp only [mNorm] at hu
  have hy := Int.natAbs_eq y
  have hz := Int.natAbs_eq z
  have : (y, z) = ((1 : ℤ), (0 : ℤ)) ∨ (y, z) = (-1, 0) ∨ (y, z) = (0, 1) ∨ (y, z) = (0, -1) := by
    simp only [Prod.mk.injEq]; omega
  rcases this with h | h | h | h <;> rw [h] <;> decide

/-- The rule table is deterministic and moves to nodes, in every real situation. -/
theorem det_real (a b : ℕ) (P Q : ℤ × ℤ) (g : Bool) :
    (outcomes (colOf g) (cellR a b P Q (colOf g) (pcOf g))).length ≤ 1 ∧
      ∀ x ∈ (outcomes (colOf g) (cellR a b P Q (colOf g) (pcOf g))).head?,
        mNorm x.2 = 1 ∧ (cellR a b P Q (colOf g) (pcOf g) x.2).isSome = true := by
  have hpo : clipPo (Q - P) ∈ poList := by
    unfold clipPo poList; split_ifs with h
    · exact List.mem_append_left _ h
    · simp
  have hd := det_all (cl P.1) (cl ((a : ℤ) - 1 - P.1)) (cl P.2) (cl ((b : ℤ) - 1 - P.2)) _ hpo g
  have heq : outcomes (colOf g) (cellR a b P Q (colOf g) (pcOf g)) =
      outcomes (colOf g) (cellAt (cl P.1) (cl ((a : ℤ) - 1 - P.1)) (cl P.2)
        (cl ((b : ℤ) - 1 - P.2)) (colOf g) (pcOf g) (clipPo (Q - P))) :=
    outcomes_clip _ _ _ _ _ _ _
  unfold detOK at hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  rw [heq]
  refine ⟨hd.1, fun x hx => ?_⟩
  have h2 := hd.2
  rw [Option.mem_def] at hx
  rw [hx] at h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  refine ⟨h2.1, ?_⟩
  have hxd : x.2 ∈ diamond := unit_mem_diamond _ h2.1
  unfold cellR
  rw [cellAt_clip _ _ _ _ _ _ _ _ hxd]
  exact h2.2

/-! ## One round of the program -/

/-- The system of the program on the grid of `a` rows and `b` columns. -/
noncomputable abbrev NSys (a b : ℕ) := egoSystem a b 2 Col nProgram.robots
/-- The algorithm of the program on that grid. -/
noncomputable abbrev NAlg (a b : ℕ) := nProgram.toAlgorithm a b 2

theorem mvOf_some {l : List (Col × (ℤ × ℤ))} {x : Col × (ℤ × ℤ)} (h : l.head? = some x) :
    mvOf l = x.2 := by simp [mvOf, h]

theorem mvOf_none {l : List (Col × (ℤ × ℤ))} (h : l.head? = none) : mvOf l = 0 := by
  simp [mvOf, h]

theorem tower_cell {a b : ℕ} (P : ℤ × ℤ) (col pc : Col) :
    (own cG).ok (cellR a b P P col pc (0, 0)) = false := by
  have hcell : cellR a b P P col pc (0, 0) = some ((if col = cG then 1 else 0) +
      (if pc = cG then 1 else 0), (if col = cW then 1 else 0) + (if pc = cW then 1 else 0)) := by
    unfold cellR cellAt; simp
  rw [hcell]
  clear hcell
  revert col pc; decide

theorem ownCol_single (x : Col) : ownCol {x} = x := by
  fin_cases x <;> decide

theorem ownCol_tower (m : Multiset Col) (x y : Col)
    (h : ∀ z, m.count z = (if x = z then 1 else 0) + (if y = z then 1 else 0)) :
    ownCol m = cG := by
  unfold ownCol
  rw [if_neg]
  intro hm
  have h1 := h cG
  have h2 := h cW
  rw [hm] at h1 h2
  have e1 : Multiset.count cG ({cW} : Multiset Col) = 0 := by decide
  have e2 : Multiset.count cW ({cW} : Multiset Col) = 1 := by decide
  rw [e1] at h1; rw [e2] at h2
  clear h hm e1 e2
  revert h1 h2; revert x y; decide

theorem col_pair (col pc : Col) (h : col ≠ pc) : ∃ g, col = colOf g ∧ pc = pcOf g := by
  fin_cases col <;> fin_cases pc
  · exact absurd rfl h
  · exact ⟨true, rfl, rfl⟩
  · exact ⟨false, rfl, rfl⟩
  · exact absurd rfl h

/-- **One robot, one round**: in a tower it stays and shows `G`; otherwise, with its partner of
the other colour, it does what the rule table says in the global frame. -/
theorem robot_step {a b : ℕ} (adv : Fin 2 → GFrame)
    (cfg : Fin 2 → ((Fin a × Fin b) × Col) × Fin 1) (i : Fin 2) (hor : (adv i).mirror = false) :
    (gAx (cfg (other i)).1.1 = gAx (cfg i).1.1 →
      (step (NSys a b) (NAlg a b) Set.univ adv cfg i).1.1 = (cfg i).1.1 ∧
      (step (NSys a b) (NAlg a b) Set.univ adv cfg i).1.2 = cG) ∧
    (gAx (cfg (other i)).1.1 ≠ gAx (cfg i).1.1 → (cfg i).1.2 ≠ (cfg (other i)).1.2 →
      gAx (step (NSys a b) (NAlg a b) Set.univ adv cfg i).1.1 = gAx (cfg i).1.1 +
        mvOf (outcomes (cfg i).1.2 (cellR a b (gAx (cfg i).1.1) (gAx (cfg (other i)).1.1)
          (cfg i).1.2 (cfg (other i)).1.2)) ∧
      (step (NSys a b) (NAlg a b) Set.univ adv cfg i).1.2 = (cfg i).1.2) := by
  have hpos := step_active_position (NSys a b) (NAlg a b) Set.univ adv cfg (Set.mem_univ i)
  have hlight := step_active_light (NSys a b) (NAlg a b) Set.univ adv cfg (Set.mem_univ i)
  change _ = (NSys a b).move adv (fun j => (cfg j).1) i
    (logicN (egoView a b 2 adv (fun j => (cfg j).1) i)).2 at hpos
  change _ = (logicN (egoView a b 2 adv (fun j => (cfg j).1) i)).1 at hlight
  have hcnt := colours_zero_count adv (fun j => (cfg j).1) i
  constructor
  · intro hT
    have hown : ownCol ((egoView a b 2 adv (fun j => (cfg j).1) i).colours 0) = cG :=
      ownCol_tower _ (cfg i).1.2 (cfg (other i)).1.2 (fun z => by rw [hcnt z]; simp [hT])
    have hnil : outcomes cG (cellR a b (gAx (cfg i).1.1) (gAx (cfg (other i)).1.1)
        (cfg i).1.2 (cfg (other i)).1.2) = [] := by
      apply outcomes_centre
      rw [hT]; exact tower_cell _ _ _
    have hl := logicN_eq adv (fun j => (cfg j).1) i hor cG hown (by rw [hnil]; simp)
    simp only [hnil, List.head?_nil] at hl
    rw [hl] at hpos hlight
    exact ⟨hpos, hlight⟩
  · intro hne hcol
    have hown : ownCol ((egoView a b 2 adv (fun j => (cfg j).1) i).colours 0) = (cfg i).1.2 := by
      have : (egoView a b 2 adv (fun j => (cfg j).1) i).colours 0 = {(cfg i).1.2} := by
        ext z
        rw [hcnt z, Multiset.count_singleton]
        simp only [hne, false_and, if_false, add_zero]
        by_cases hz : (cfg i).1.2 = z
        · simp [hz]
        · rw [if_neg hz, if_neg (fun h => hz h.symm)]
      rw [this, ownCol_single]
    obtain ⟨g, hg1, hg2⟩ := col_pair _ _ hcol
    have hdet := det_real a b (gAx (cfg i).1.1) (gAx (cfg (other i)).1.1) g
    rw [← hg1, ← hg2] at hdet
    have hl := logicN_eq adv (fun j => (cfg j).1) i hor (cfg i).1.2 hown hdet.1
    rcases hh : (outcomes (cfg i).1.2 (cellR a b (gAx (cfg i).1.1) (gAx (cfg (other i)).1.1)
        (cfg i).1.2 (cfg (other i)).1.2)).head? with _ | x
    · rw [hh] at hl
      rw [hl] at hpos hlight
      refine ⟨?_, hlight⟩
      rw [hpos, mvOf_none hh, add_zero]; rfl
    · rw [hh] at hl
      rw [hl] at hpos hlight
      obtain ⟨hx1, hx2⟩ := hdet.2 x hh
      have hin := (cellR_isSome (inG_gAx (cfg i).1.1) _ _ _ _).1 hx2
      refine ⟨?_, ?_⟩
      · rw [hpos, mvOf_some hh]
        exact move_step adv (fun j => (cfg j).1) i x.2 hx1 hin
      · rw [hlight]
        exact outcomes_col _ _ x (List.mem_of_mem_head? hh)

/-! ## The run of the program is the abstract run -/

/-- **The configuration and the abstract run agree**: the nodes of `G` (robot `0`) and `W`
(robot `1`), and their colours while they are apart. -/
def CorrN {a b : ℕ} (cfg : Fin 2 → ((Fin a × Fin b) × Col) × Fin 1)
    (s : (ℤ × ℤ) × (ℤ × ℤ)) : Prop :=
  gAx (cfg 0).1.1 = s.1 ∧ gAx (cfg 1).1.1 = s.2 ∧
    (s.1 ≠ s.2 → (cfg 0).1.2 = cG ∧ (cfg 1).1.2 = cW)

theorem step_corr {a b : ℕ} (adv : Fin 2 → GFrame) (hor : ∀ i, (adv i).mirror = false)
    (cfg : Fin 2 → ((Fin a × Fin b) × Col) × Fin 1) (s : (ℤ × ℤ) × (ℤ × ℤ))
    (hc : CorrN cfg s) : CorrN (step (NSys a b) (NAlg a b) Set.univ adv cfg) (stepA a b s) := by
  obtain ⟨h0, h1, hl⟩ := hc
  have r0 := robot_step adv cfg 0 (hor 0)
  have r1 := robot_step adv cfg 1 (hor 1)
  rw [other_zero] at r0
  rw [other_one] at r1
  by_cases hT : s.1 = s.2
  · have hs : stepA a b s = s := by
      obtain ⟨p, q⟩ := s
      simp only at hT
      subst hT
      exact stepA_tower p
    rw [hs]
    have e0 := (r0.1 (by rw [h0, h1, hT])).1
    have e1 := (r1.1 (by rw [h0, h1, hT])).1
    exact ⟨by rw [e0, h0], by rw [e1, h1], fun h => absurd hT h⟩
  · obtain ⟨l0, l1⟩ := hl hT
    have hne : gAx (cfg 1).1.1 ≠ gAx (cfg 0).1.1 := by rw [h0, h1]; exact fun h => hT h.symm
    have hcol : (cfg 0).1.2 ≠ (cfg 1).1.2 := by rw [l0, l1]; decide
    obtain ⟨p0, c0⟩ := r0.2 hne hcol
    obtain ⟨p1, c1⟩ := r1.2 (Ne.symm hne) (Ne.symm hcol)
    refine ⟨?_, ?_, fun _ => ⟨by rw [c0, l0], by rw [c1, l1]⟩⟩
    · rw [p0, h0, h1, l0, l1]; rfl
    · rw [p1, h0, h1, l0, l1]; rfl

theorem start_corr (w : GridRobotInstance) :
    CorrN (Assumptions.Model.Topology.GridEgo.startConfig
        Assumptions.Engine.Start.Designated.meaning nProgram w 2) (startA w.a w.b) := by
  have ha := w.ha
  have hb := w.hb
  refine ⟨?_, ?_, fun _ => ⟨rfl, rfl⟩⟩
  · show ((((initNat w.a w.b 0).1 : ℕ) : ℤ), (((initNat w.a w.b 0).2 : ℕ) : ℤ)) =
      (startA w.a w.b).1
    unfold initNat startA C V E
    split_ifs <;> simp_all
  · show ((((initNat w.a w.b 1).1 : ℕ) : ℤ), (((initNat w.a w.b 1).2 : ℕ) : ℤ)) =
      (startA w.a w.b).2
    unfold initNat startA C V E
    split_ifs <;> simp_all

theorem tower_round {a b : ℕ} (adv : Fin 2 → GFrame) (hor : ∀ i, (adv i).mirror = false)
    (cfg : Fin 2 → ((Fin a × Fin b) × Col) × Fin 1) (hq : gAx (cfg 0).1.1 = gAx (cfg 1).1.1) :
    (step (NSys a b) (NAlg a b) Set.univ adv cfg (0 : Fin 2)).1.2 = cG ∧
      (step (NSys a b) (NAlg a b) Set.univ adv cfg (1 : Fin 2)).1.2 = cG :=
  ⟨((robot_step adv cfg 0 (hor 0)).1 (by rw [other_zero]; exact hq.symm)).2,
    ((robot_step adv cfg 1 (hor 1)).1 (by rw [other_one]; exact hq)).2⟩

theorem conf_eq_of {a b : ℕ} (c c' : Fin 2 → ((Fin a × Fin b) × Col) × Fin 1)
    (h0 : gAx (c 0).1.1 = gAx (c' 0).1.1) (h1 : gAx (c 1).1.1 = gAx (c' 1).1.1)
    (l0 : (c 0).1.2 = (c' 0).1.2) (l1 : (c 1).1.2 = (c' 1).1.2) : c = c' := by
  funext i
  fin_cases i
  · exact Prod.ext (Prod.ext (gAx_injective _ _ h0) l0) (Subsingleton.elim _ _)
  · exact Prod.ext (Prod.ext (gAx_injective _ _ h1) l1) (Subsingleton.elim _ _)

/-- **Algorithm 1 explores every grid and stops**, in the variant with chirality and `φ = 2`:
in every run the environment allows (any rotations, FSYNC, no fault), every node is visited and
the configuration is eventually constant. -/
theorem n_solves (w : GridRobotInstance) :
    Assumptions.Model.Topology.GridEgo.task Models.parts_grid_fsync_stop_chirality_phi2 nAlg w := by
  intro e h0 henv hrun
  have hfs : ∀ t, e.sched t = Set.univ := hrun
  have hnf : NoFaults e := henv.2.2.1
  have hor : ∀ t i, (e.adv t i).mirror = false := fun t i => henv.1 t i trivial
  have hstep : ∀ t, e.conf (t + 1) =
      step (NSys w.a w.b) (NAlg w.a w.b) Set.univ (e.adv t) (e.conf t) := by
    intro t; funext i
    have := hnf t i
    rw [RelaxedExecution.FollowsStep, hfs t] at this
    exact this
  have hcorr : ∀ n, CorrN (e.conf n) ((stepA w.a w.b)^[n] (startA w.a w.b)) := by
    intro n
    induction n with
    | zero => rw [h0]; exact start_corr w
    | succ n ih =>
      rw [hstep n, Function.iterate_succ_apply']
      exact step_corr (e.adv n) (hor n) _ _ ih
  obtain ⟨hcov, T, s, hT, hfix⟩ := runA w.ha w.hb
  have habs : ∀ m, (stepA w.a w.b)^[T + m] (startA w.a w.b) = s := iterate_fixed hT hfix
  have hconst : ∀ m, e.conf (T + 1 + m + 1) = e.conf (T + 1 + m) := by
    intro m
    have cA := hcorr (T + 1 + m)
    have cB := hcorr (T + 1 + m + 1)
    have cP := hcorr (T + m)
    rw [show T + 1 + m = T + (m + 1) by omega, habs] at cA
    rw [show T + 1 + m + 1 = T + (m + 2) by omega, habs] at cB
    rw [habs] at cP
    rw [show T + (m + 1) = T + 1 + m by omega] at cA
    rw [show T + (m + 2) = T + 1 + m + 1 by omega] at cB
    by_cases hT' : s.1 = s.2
    · have tA := tower_round (e.adv (T + 1 + m)) (hor _) (e.conf (T + 1 + m))
        (by rw [cA.1, cA.2.1, hT'])
      have tB := tower_round (e.adv (T + m)) (hor _) (e.conf (T + m)) (by rw [cP.1, cP.2.1, hT'])
      rw [← hstep] at tA tB
      rw [show T + m + 1 = T + 1 + m by omega] at tB
      exact conf_eq_of _ _ (cB.1.trans cA.1.symm) (cB.2.1.trans cA.2.1.symm)
        (tA.1.trans tB.1.symm) (tA.2.trans tB.2.symm)
    · exact conf_eq_of _ _ (cB.1.trans cA.1.symm) (cB.2.1.trans cA.2.1.symm)
        ((cB.2.2 hT').1.trans (cA.2.2 hT').1.symm) ((cB.2.2 hT').2.trans (cA.2.2 hT').2.symm)
  have hfinal : ∀ m, e.conf (T + 1 + m) = e.conf (T + 1) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [← add_assoc, hconst m, ih]
  refine ⟨fun v => ?_, T + 1, fun t ht => ?_⟩
  · obtain ⟨n, hn⟩ := hcov (gAx v).1 (gAx v).2 (inG_gAx v).1 (inG_gAx v).2.1 (inG_gAx v).2.2.1
      (inG_gAx v).2.2.2
    obtain ⟨c0, c1, -⟩ := hcorr n
    rcases hn with h | h
    · exact ⟨n, ⟨0, by decide⟩, gAx_injective _ _ (c0.trans h)⟩
    · exact ⟨n, ⟨1, by decide⟩, gAx_injective _ _ (c1.trans h)⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact hfinal m

/-! ## The row -/

theorem nAlg_admissible :
    Assumptions.Model.Topology.GridEgo.Admissible Models.parts_grid_fsync_stop_chirality_phi2 true nAlg :=
  ⟨⟨by decide, rfl⟩, fun h => absurd h (by decide)⟩

/-- The grid of one node (the adversary's placement is not read: the start is designated). -/
def grid1 : GridRobotInstance := ⟨1, 1, le_rfl, le_rfl, fun _ _ => (0, 0)⟩

open MobilityMatters.Formalization in
/-- **[Nagahama2022Grid] Algorithm 1, as generated**: an algorithm of at most two robots and at
most two colours explores every grid and stops (FSYNC, common chirality, `φ = 2`).  The witness
is the paper's rule table R1–R10, two rules for the `2 × 2` grid, two robots, two colours, one
state (the light is the only memory). -/
theorem Nagahama2022Grid_grid_fsync_stop_chirality_phi2_0 :
    Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_fsync_stop_chirality_phi2_0
      Models.model_grid_fsync_stop_chirality_phi2
      Models.model_grid_fsync_stop_chirality_phi2_assumptions :=
  ⟨⟨nAlg, nAlg_admissible⟩, fun _ => le_rfl, fun _ => le_rfl, trivial, trivial,
    ⟨grid1, And.intro trivial trivial⟩, fun w _ => n_solves w⟩

end MobilityMatters.Survey.ExplorationLuminous.GridNagahama
#print axioms MobilityMatters.Survey.ExplorationLuminous.GridNagahama.Nagahama2022Grid_grid_fsync_stop_chirality_phi2_0
