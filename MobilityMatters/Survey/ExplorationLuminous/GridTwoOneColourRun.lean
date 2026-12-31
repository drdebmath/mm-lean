module

public import MobilityMatters.Survey.ExplorationLuminous.GridTwoOneColour

@[expose] public section

/-!
# Two robots with one colour: the adversary in the egocentric engine (12 Nov 2026)

Part B of `GridTwoOneColour.lean`: the adversary's frames (`advS`), the run they define
(`runC`), and the proof that its positions follow the step relation `Step` (`step_sound`), from
three facts about the views of two robots of one colour and one state:

* `view_half`: two robots that see no wall, with frames a half turn apart, have equal views;
* `view_frozen`: a robot that sees neither wall nor partner has the same view in every frame;
* `view_E`: two such robots have equal views.

Then the rows `lb_Bramas2023Chirality_grid_fsync_stop_chirality_phi2_1` and
`optimal_colours_grid_fsync_stop_chirality_phi2`.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridTwoOneColour

open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GridEgo
open MobilityMatters.Survey.ExplorationLuminous.GridNagahama
open MobilityMatters.Survey.ExplorationLuminous.GridOneRobot

/-! ## B1. Frames, views, moves -/

/-- The half turn. -/
def halfF : GFrame := ⟨2, false⟩

theorem halfF_fwd (v : ℤ × ℤ) : halfF.fwd v = -v := by
  obtain ⟨x, y⟩ := v
  simp [halfF, GFrame.fwd, qRot, Function.iterate_succ]

theorem halfF_bwd (v : ℤ × ℤ) : halfF.bwd v = -v := by
  have h := GFrame.fwd_bwd halfF v
  rw [halfF_fwd] at h
  calc halfF.bwd v = -(-halfF.bwd v) := (neg_neg _).symm
    _ = -v := by rw [h]

/-- A deep point of the grid `20 × 20` is a complete node. -/
theorem complete_of_deepZ {q : Fin 20 × Fin 20} (h : deepZ (gAx q)) : Complete 20 20 2 q := by
  intro d hd
  obtain ⟨d1, d2⟩ := d
  simp only [deepZ, gAx] at h
  simp only [InG, gAx, mNorm, Prod.fst_add, Prod.snd_add] at hd ⊢
  omega

/-- Two multisets over a type with one element are equal when they have the same size. -/
theorem ms_eq_of_card {α : Type*} [DecidableEq α] [Subsingleton α] {m1 m2 : Multiset α}
    (h : Multiset.card m1 = Multiset.card m2) : m1 = m2 := by
  ext a
  rw [Multiset.count_eq_card.2 (fun x _ => Subsingleton.elim a x),
    Multiset.count_eq_card.2 (fun x _ => Subsingleton.elim a x), h]

section views

variable {C : Type*} [DecidableEq C] [Subsingleton C] {k : ℕ}

/-- The two robots of a team of two. -/
def j0 (hr : k = 2) : Fin k := ⟨0, by omega⟩
def j1 (hr : k = 2) : Fin k := ⟨1, by omega⟩

theorem fin_two' (hr : k = 2) (j : Fin k) : j = j0 hr ∨ j = j1 hr := by
  rcases j with ⟨v, hv⟩
  simp only [j0, j1, Fin.mk.injEq]; omega

theorem j0_ne_j1 (hr : k = 2) : j0 hr ≠ j1 hr := by
  simp [j0, j1, Fin.ext_iff]

theorem swap_j0 (hr : k = 2) : Equiv.swap (j0 hr) (j1 hr) (j0 hr) = j1 hr := Equiv.swap_apply_left _ _
theorem swap_j1 (hr : k = 2) : Equiv.swap (j0 hr) (j1 hr) (j1 hr) = j0 hr := Equiv.swap_apply_right _ _

/-- The colours seen on a cell, as a multiset over the one colour, are fixed by their number. -/
theorem colours_eq_of_equiv (adv adv' : Fin k → GFrame) (c : Fin k → (Fin 20 × Fin 20) × C)
    (i i' : Fin k) (δ : ℤ × ℤ) (σ : Fin k ≃ Fin k)
    (hσ : ∀ j, (mNorm (gAx (c j).1 - gAx (c i).1) ≤ 2 ∧
        (adv i).fwd (gAx (c j).1 - gAx (c i).1) = δ) ↔
      (mNorm (gAx (c (σ j)).1 - gAx (c i').1) ≤ 2 ∧
        (adv' i').fwd (gAx (c (σ j)).1 - gAx (c i').1) = δ)) :
    (egoView 20 20 2 adv c i).colours δ = (egoView 20 20 2 adv' c i').colours δ := by
  apply ms_eq_of_card
  simp only [egoView, Multiset.card_map, Finset.card_val]
  exact Finset.card_equiv σ (fun j => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hσ j)

/-- **Equal views under half-turn frames**: two robots that see no wall, the first with the
identity frame and the second with the half turn, see the same thing. -/
theorem view_half (hr : k = 2) (adv : Fin k → GFrame) (c : Fin k → (Fin 20 × Fin 20) × C)
    (h0 : adv (j0 hr) = idF) (h1 : adv (j1 hr) = halfF)
    (hc0 : Complete 20 20 2 (c (j0 hr)).1) (hc1 : Complete 20 20 2 (c (j1 hr)).1) :
    egoView 20 20 2 adv c (j0 hr) = egoView 20 20 2 adv c (j1 hr) := by
  refine HopView.ext' ((visible_complete adv c _ hc0).trans (visible_complete adv c _ hc1).symm)
    (funext fun δ => colours_eq_of_equiv adv adv c _ _ δ (Equiv.swap (j0 hr) (j1 hr))
      (fun j => ?_)) rfl
  rw [h0, h1, idF_fwd, halfF_fwd]
  rcases fin_two' hr j with rfl | rfl
  · rw [swap_j0, sub_self, sub_self, neg_zero]
  · rw [swap_j1, ← neg_sub (gAx (c (j0 hr)).1), mNorm_neg]

/-- **A robot that sees neither wall nor partner has the same view in every frame.** -/
theorem view_frozen (adv : Fin k → GFrame) (c : Fin k → (Fin 20 × Fin 20) × C) (i : Fin k)
    (hc : Complete 20 20 2 (c i).1)
    (hfar : ∀ j, j ≠ i → ¬ mNorm (gAx (c j).1 - gAx (c i).1) ≤ 2) :
    egoView 20 20 2 adv c i = egoView 20 20 2 (fun _ => idF) c i := by
  refine HopView.ext' ((visible_complete adv c i hc).trans
    (visible_complete (fun _ => idF) c i hc).symm)
    (funext fun δ => colours_eq_of_equiv adv (fun _ => idF) c i i δ (Equiv.refl _) (fun j => ?_)) rfl
  simp only [Equiv.refl_apply, idF_fwd]
  by_cases hj : j = i
  · subst hj; simp [GFrame.fwd_zero]
  · simp [hfar j hj]

/-- **Two robots that see neither wall nor partner have equal views.** -/
theorem view_E (hr : k = 2) (c : Fin k → (Fin 20 × Fin 20) × C)
    (hc0 : Complete 20 20 2 (c (j0 hr)).1) (hc1 : Complete 20 20 2 (c (j1 hr)).1)
    (hfar : ¬ mNorm (gAx (c (j1 hr)).1 - gAx (c (j0 hr)).1) ≤ 2) :
    egoView 20 20 2 (fun _ => idF) c (j0 hr) = egoView 20 20 2 (fun _ => idF) c (j1 hr) := by
  refine HopView.ext' ((visible_complete _ c _ hc0).trans (visible_complete _ c _ hc1).symm)
    (funext fun δ => colours_eq_of_equiv _ _ c _ _ δ (Equiv.swap (j0 hr) (j1 hr))
      (fun j => ?_)) rfl
  simp only [idF_fwd]
  rcases fin_two' hr j with rfl | rfl
  · rw [swap_j0, sub_self, sub_self]
  · rw [swap_j1]
    have hfar' : ¬ mNorm (gAx (c (j0 hr)).1 - gAx (c (j1 hr)).1) ≤ 2 := by
      rwa [← neg_sub, mNorm_neg]
    simp [hfar, hfar']

/-- A unit step from a complete node goes where the frame says. -/
theorem move_by (adv : Fin k → GFrame) (c : Fin k → (Fin 20 × Fin 20) × C) (i : Fin k)
    (δ : ℤ × ℤ) (hδ : mNorm δ = 1) (hc : Complete 20 20 2 (c i).1) :
    gAx ((egoSystem 20 20 2 C k).move adv c i (.step δ)) = gAx (c i).1 + (adv i).bwd δ := by
  have hin := hc ((adv i).bwd δ) (by rw [GFrame.mNorm_bwd, hδ]; omega)
  have hq : GAdj (c i).1 (nodeAt _ hin) := by
    unfold GAdj; rw [gAx_nodeAt, add_sub_cancel_left, GFrame.mNorm_bwd]; exact hδ
  rw [move_target adv c i δ (nodeAt _ hin) hq (by rw [gAx_nodeAt, add_sub_cancel_left,
    GFrame.fwd_bwd]), gAx_nodeAt]

/-- A step that is not a unit vector does not move the robot. -/
theorem move_nonunit (adv : Fin k → GFrame) (c : Fin k → (Fin 20 × Fin 20) × C) (i : Fin k)
    (δ : ℤ × ℤ) (hδ : mNorm δ ≠ 1) : (egoSystem 20 20 2 C k).move adv c i (.step δ) = (c i).1 := by
  by_contra h
  obtain ⟨δ', h1, h2⟩ := move_unit adv c i _ h
  cases h1; exact hδ h2

end views

/-! ## B2. The adversary and its run -/

/-- The grid `20 × 20` (the adversary's placement is not read: the start is designated). -/
def grid20 : GridRobotInstance := ⟨20, 20, by norm_num, by norm_num, fun _ _ => (0, 0)⟩

open Classical in
/-- The trap partner of a node. -/
noncomputable def trapNode (q : Fin 20 × Fin 20) : Fin 20 × Fin 20 :=
  if h : InG 20 20 (tr (gAx q)) then nodeAt _ h else q

theorem gAx_trapNode (q : Fin 20 × Fin 20) : gAx (trapNode q) = tr (gAx q) := by
  have h : InG 20 20 (tr (gAx q)) := by
    have := q.1.isLt; have := q.2.isLt
    simp only [InG, tr, trc, gAx]; omega
  unfold trapNode; rw [dif_pos h, gAx_nodeAt]

section run

variable {c K : ℕ} (p : EgoProgram c K) [Subsingleton (Fin c)] [Subsingleton (Fin K)]
  (hr : p.robots = 2)

/-- The nodes and lights of the robots. -/
def cpos (cfg : Configuration (Sys p grid20 2) (Fin K)) : Fin p.robots → (Fin 20 × Fin 20) × Fin c :=
  fun j => (cfg j).1

/-- The position of a robot. -/
def posI (cfg : Configuration (Sys p grid20 2) (Fin K)) (i : Fin p.robots) : Pt := gAx (cpos p cfg i).1

/-- The partner. -/
def other (i : Fin p.robots) : Fin p.robots := if i = j0 hr then j1 hr else j0 hr

/-- The frame that sends a step of the robot to its trap partner. -/
noncomputable def trapFrame (cfg : Configuration (Sys p grid20 2) (Fin K)) (i : Fin p.robots) :
    GFrame :=
  match idAct p grid20 2 cfg i with
  | .stay => idF
  | .step δ => frameFor (gAx (trapNode (cpos p cfg i).1) - gAx (cpos p cfg i).1) δ

open Classical in
/-- **The adversary's frames**. -/
noncomputable def advS (cfg : Configuration (Sys p grid20 2) (Fin K)) (i : Fin p.robots) : GFrame :=
  if deepZ (posI p cfg (j0 hr)) ∧ deepZ (posI p cfg (j1 hr)) ∧
      near (posI p cfg (j0 hr)) (posI p cfg (j1 hr)) then
    (if i = j0 hr then idF else halfF)
  else if deepZ (posI p cfg i) ∧ ¬ near (posI p cfg i) (posI p cfg (other p hr i)) then
    trapFrame p cfg i
  else idF

/-- **The run** of the program against the adversary. -/
noncomputable def runC : ℕ → Configuration (Sys p grid20 2) (Fin K)
  | 0 => Assumptions.Model.Topology.GridEgo.startConfig
      Assumptions.Engine.Start.Designated.meaning p grid20 2
  | t + 1 => step (Sys p grid20 2) (Alg p grid20 2) Set.univ (advS p hr (runC t)) (runC t)

end run


/-! ## B3. One round follows the step relation -/

section sound

variable {c K : ℕ} (p : EgoProgram c K) [Subsingleton (Fin c)] [Subsingleton (Fin K)]
  (hr : p.robots = 2)

theorem idF_bwd (v : ℤ × ℤ) : idF.bwd v = v := by simp [idF, GFrame.bwd]

instance instDecLight : DecidableEq (Sys p grid20 2).Light := inferInstanceAs (DecidableEq (Fin c))
instance instSubLight : Subsingleton (Sys p grid20 2).Light :=
  inferInstanceAs (Subsingleton (Fin c))

/-- The action of a robot under the adversary's frames. -/
noncomputable def actS (cfg : Configuration (Sys p grid20 2) (Fin K)) (i : Fin p.robots) :
    RobotAct (ℤ × ℤ) :=
  ((Alg p grid20 2).compute (cfg i).2
    ((Sys p grid20 2).look (advS p hr cfg) (cpos p cfg) i)).2.2

/-- The next configuration. -/
noncomputable abbrev nxt (cfg : Configuration (Sys p grid20 2) (Fin K)) :
    Configuration (Sys p grid20 2) (Fin K) :=
  step (Sys p grid20 2) (Alg p grid20 2) Set.univ (advS p hr cfg) cfg

theorem pos_nxt (cfg : Configuration (Sys p grid20 2) (Fin K)) (i : Fin p.robots) :
    posI p (nxt p hr cfg) i =
      gAx ((egoSystem 20 20 2 (Fin c) p.robots).move (advS p hr cfg) (cpos p cfg) i
        (actS p hr cfg i)) := by
  unfold posI actS nxt
  exact congrArg gAx (step_active_position (Sys p grid20 2) (Alg p grid20 2) Set.univ
    (advS p hr cfg) cfg (Set.mem_univ i))

theorem other_j0 : other p hr (j0 hr) = j1 hr := if_pos rfl
theorem other_j1 : other p hr (j1 hr) = j0 hr := if_neg (j0_ne_j1 hr).symm

theorem other_ne (i : Fin p.robots) : other p hr i ≠ i := by
  rcases fin_two' hr i with rfl | rfl
  · rw [other_j0]; exact (j0_ne_j1 hr).symm
  · rw [other_j1]; exact j0_ne_j1 hr

theorem eq_other (i j : Fin p.robots) (h : j ≠ i) : j = other p hr i := by
  rcases fin_two' hr i with rfl | rfl <;> rcases fin_two' hr j with rfl | rfl
  · exact absurd rfl h
  · exact (other_j0 p hr).symm
  · exact (other_j1 p hr).symm
  · exact absurd rfl h

/-- A robot that sees neither wall nor partner acts as in the identity frame. -/
theorem act_frozen (cfg : Configuration (Sys p grid20 2) (Fin K)) (i : Fin p.robots)
    (hd : deepZ (posI p cfg i)) (hfar : ¬ near (posI p cfg i) (posI p cfg (other p hr i))) :
    actS p hr cfg i = idAct p grid20 2 cfg i := by
  unfold actS idAct
  have hv : (Sys p grid20 2).look (advS p hr cfg) (cpos p cfg) i =
      (Sys p grid20 2).look (fun _ => idF) (cpos p cfg) i :=
    view_frozen _ _ i (complete_of_deepZ hd) (fun j hj => by
      rw [eq_other p hr i j hj]; exact hfar)
  rw [hv]; rfl

/-- **A trapped robot**: it goes to its trap partner when its action is a unit step, and stays
otherwise. -/
theorem trap_result (cfg : Configuration (Sys p grid20 2) (Fin K)) (i : Fin p.robots)
    (hadv : advS p hr cfg i = trapFrame p cfg i)
    (hd : deepZ (posI p cfg i)) (hfar : ¬ near (posI p cfg i) (posI p cfg (other p hr i))) :
    (∀ δ, idAct p grid20 2 cfg i = .step δ → mNorm δ = 1 → posI p (nxt p hr cfg) i = tr (posI p cfg i)) ∧
      ((∀ δ, idAct p grid20 2 cfg i = .step δ → mNorm δ ≠ 1) →
        posI p (nxt p hr cfg) i = posI p cfg i) := by
  have hact := act_frozen p hr cfg i hd hfar
  rw [pos_nxt, hact]
  have hunit : mNorm (gAx (trapNode (cpos p cfg i).1) - gAx (cpos p cfg i).1) = 1 := by
    rw [gAx_trapNode]; unfold posI at hd
    obtain ⟨x, y⟩ := gAx (cpos p cfg i).1
    simp only [tr, trc, deepZ, mNorm, Prod.mk_sub_mk] at hd ⊢; omega
  refine ⟨fun δ hδ hu => ?_, fun hno => ?_⟩
  · rw [hδ]
    have hf : (advS p hr cfg i).fwd (gAx (trapNode (cpos p cfg i).1) - gAx (cpos p cfg i).1) = δ := by
      rw [hadv]; unfold trapFrame; rw [hδ]
      exact frameFor_fwd _ _ hunit hu
    rw [move_target _ _ i δ (trapNode (cpos p cfg i).1) hunit hf, gAx_trapNode]; rfl
  · cases h : idAct p grid20 2 cfg i with
    | stay => rfl
    | step δ => exact congrArg gAx (move_nonunit _ _ i δ (hno δ h))

/-- The robots are not a pair: a robot alone and deep is trapped, any other moves at most one
step. -/
theorem mv_sound (cfg : Configuration (Sys p grid20 2) (Fin K))
    (hnp : ¬ (deepZ (posI p cfg (j0 hr)) ∧ deepZ (posI p cfg (j1 hr)) ∧
      near (posI p cfg (j0 hr)) (posI p cfg (j1 hr)))) (i : Fin p.robots) :
    Mv (posI p cfg i) (posI p cfg (other p hr i)) (posI p (nxt p hr cfg) i) := by
  by_cases hj : deepZ (posI p cfg i) ∧ ¬ near (posI p cfg i) (posI p cfg (other p hr i))
  · have hadv : advS p hr cfg i = trapFrame p cfg i := by
      unfold advS; rw [if_neg hnp, if_pos hj]
    obtain ⟨h1, h2⟩ := trap_result p hr cfg i hadv hj.1 hj.2
    refine Or.inl ⟨hj.1, hj.2, ?_⟩
    by_cases hu : ∃ δ, idAct p grid20 2 cfg i = .step δ ∧ mNorm δ = 1
    · obtain ⟨δ, hδ, hu⟩ := hu; exact Or.inr (h1 δ hδ hu)
    · push_neg at hu; exact Or.inl (h2 hu)
  · refine Or.inr ⟨hj, ?_⟩
    rw [pos_nxt]
    rcases move_cases (advS p hr cfg) (cpos p cfg) i (actS p hr cfg i) with h | h
    · rw [h]; simp [posI, mNorm]
    · exact le_of_eq h

/-- **One round of the run follows the step relation.** -/
theorem step_sound (cfg : Configuration (Sys p grid20 2) (Fin K)) :
    Step (posI p cfg (j0 hr)) (posI p cfg (j1 hr)) (posI p (nxt p hr cfg) (j0 hr))
      (posI p (nxt p hr cfg) (j1 hr)) := by
  by_cases hpair : deepZ (posI p cfg (j0 hr)) ∧ deepZ (posI p cfg (j1 hr)) ∧
      near (posI p cfg (j0 hr)) (posI p cfg (j1 hr))
  · -- a pair: half-turn frames, equal views, opposite moves
    have ha0 : advS p hr cfg (j0 hr) = idF := by unfold advS; rw [if_pos hpair, if_pos rfl]
    have ha1 : advS p hr cfg (j1 hr) = halfF := by
      unfold advS; rw [if_pos hpair, if_neg (j0_ne_j1 hr).symm]
    have hc0 := complete_of_deepZ hpair.1
    have hc1 := complete_of_deepZ hpair.2.1
    have hv := view_half hr (advS p hr cfg) (cpos p cfg) ha0 ha1 hc0 hc1
    have hact : actS p hr cfg (j1 hr) = actS p hr cfg (j0 hr) := by
      unfold actS
      show ((Alg p grid20 2).compute (cfg (j1 hr)).2
        (egoView 20 20 2 (advS p hr cfg) (cpos p cfg) (j1 hr))).2.2 =
        ((Alg p grid20 2).compute (cfg (j0 hr)).2
        (egoView 20 20 2 (advS p hr cfg) (cpos p cfg) (j0 hr))).2.2
      rw [← hv, Subsingleton.elim (cfg (j1 hr)).2 (cfg (j0 hr)).2]
    refine Or.inl ⟨hpair.1, hpair.2.1, hpair.2.2, ?_⟩
    rw [pos_nxt, pos_nxt, hact]
    cases hA : actS p hr cfg (j0 hr) with
    | stay => exact ⟨0, by simp [mNorm], by rw [add_zero]; rfl, by rw [sub_zero]; rfl⟩
    | step δ =>
      by_cases hδ : mNorm δ = 1
      · refine ⟨δ, hδ.le, ?_, ?_⟩
        · rw [move_by _ _ _ δ hδ hc0, ha0, idF_bwd]; rfl
        · rw [move_by _ _ _ δ hδ hc1, ha1, halfF_bwd, ← sub_eq_add_neg]; rfl
      · refine ⟨0, by simp [mNorm], ?_, ?_⟩ <;> rw [move_nonunit _ _ _ δ hδ] <;>
          first | (rw [add_zero]; rfl) | (rw [sub_zero]; rfl)
  · by_cases hboth : deepZ (posI p cfg (j0 hr)) ∧ deepZ (posI p cfg (j1 hr))
    · -- both alone and deep: both trapped, with the same action
      have hfar0 : ¬ near (posI p cfg (j0 hr)) (posI p cfg (other p hr (j0 hr))) := by
        rw [other_j0]; exact fun h => hpair ⟨hboth.1, hboth.2, h⟩
      have hfar1 : ¬ near (posI p cfg (j1 hr)) (posI p cfg (other p hr (j1 hr))) := by
        rw [other_j1, near_comm]; exact fun h => hpair ⟨hboth.1, hboth.2, h⟩
      have hadv : ∀ i, deepZ (posI p cfg i) →
          ¬ near (posI p cfg i) (posI p cfg (other p hr i)) →
          advS p hr cfg i = trapFrame p cfg i := by
        intro i hd hf; unfold advS; rw [if_neg hpair, if_pos ⟨hd, hf⟩]
      obtain ⟨a1, a2⟩ := trap_result p hr cfg (j0 hr) (hadv _ hboth.1 hfar0) hboth.1 hfar0
      obtain ⟨b1, b2⟩ := trap_result p hr cfg (j1 hr) (hadv _ hboth.2 hfar1) hboth.2 hfar1
      have hidE : idAct p grid20 2 cfg (j1 hr) = idAct p grid20 2 cfg (j0 hr) := by
        unfold idAct
        have hfar : ¬ mNorm (gAx (cpos p cfg (j1 hr)).1 - gAx (cpos p cfg (j0 hr)).1) ≤ 2 := by
          have := hfar0; rw [other_j0] at this; exact this
        have hE := view_E hr (cpos p cfg) (complete_of_deepZ hboth.1)
          (complete_of_deepZ hboth.2) hfar
        show ((Alg p grid20 2).compute (cfg (j1 hr)).2
          (egoView 20 20 2 (fun _ => idF) (cpos p cfg) (j1 hr))).2.2 =
          ((Alg p grid20 2).compute (cfg (j0 hr)).2
          (egoView 20 20 2 (fun _ => idF) (cpos p cfg) (j0 hr))).2.2
        rw [← hE, Subsingleton.elim (cfg (j1 hr)).2 (cfg (j0 hr)).2]
      refine Or.inr (Or.inl ⟨hboth.1, hboth.2, fun h => hpair ⟨hboth.1, hboth.2, h⟩, ?_⟩)
      by_cases hu : ∃ δ, idAct p grid20 2 cfg (j0 hr) = .step δ ∧ mNorm δ = 1
      · obtain ⟨δ, hδ, hu⟩ := hu
        exact Or.inr ⟨a1 δ hδ hu, b1 δ (hidE.trans hδ) hu⟩
      · push_neg at hu
        exact Or.inl ⟨a2 hu, b2 (fun δ hδ => hu δ (hidE.symm.trans hδ))⟩
    · -- some robot sees a wall
      refine Or.inr (Or.inr ⟨hboth, ?_, ?_⟩)
      · have := mv_sound p hr cfg hpair (j0 hr); rwa [other_j0] at this
      · have := mv_sound p hr cfg hpair (j1 hr); rwa [other_j1] at this

end sound


/-! ## C. Two robots with one colour cannot explore the grid `20 × 20` -/

section final

variable {c K : ℕ} (p : EgoProgram c K) [Subsingleton (Fin c)] [Subsingleton (Fin K)]
  (hr : p.robots = 2)

theorem advS_oriented (cfg : Configuration (Sys p grid20 2) (Fin K)) (i : Fin p.robots) :
    (advS p hr cfg i).mirror = false := by
  unfold advS
  split_ifs
  · rfl
  · rfl
  · unfold trapFrame; split
    · rfl
    · exact frameFor_oriented _ _
  · rfl

/-- **The run of the adversary leaves a corner of the core unvisited.** -/
theorem runC_avoids : ∃ X, corner X ∧ ∀ t i, posI p (runC p hr t) i ≠ X := by
  obtain ⟨X, hX, hall⟩ := avoids
    (fun t => (posI p (runC p hr t) (j0 hr), posI p (runC p hr t) (j1 hr)))
    (fun t => step_sound p hr (runC p hr t))
  refine ⟨X, hX, fun t i => ?_⟩
  rcases fin_two' hr i with rfl | rfl
  exacts [(hall t).1, (hall t).2]

end final

/-- **No algorithm of two robots, one colour and one state explores the grid `20 × 20` and
stops** in the variant `grid-fsync-stop-chirality-phi2` (FSYNC, `φ = 2`, common chirality,
designated start). -/
theorem not_task_two (alg : EgoAlgorithm) (hk : alg.team = 2) (hc : alg.colours = 1)
    (hs : alg.states = 1) :
    ¬ Assumptions.Model.Topology.GridEgo.task Models.parts_grid_fsync_stop_chirality_phi2 alg grid20 := by
  intro hT
  have : Subsingleton (Fin alg.colours) := by rw [hc]; infer_instance
  have : Subsingleton (Fin alg.states) := by rw [hs]; infer_instance
  have hr : alg.program.robots = 2 := hk
  let e : EgoProgram.Run alg.program grid20.a grid20.b 2 :=
    { conf := runC alg.program hr
      sched := fun _ => Set.univ
      adv := fun t => advS alg.program hr (runC alg.program hr t) }
  have hfol : ∀ t i, e.FollowsStep t i := fun _ _ => rfl
  have henv : Assumptions.Model.Topology.GridEgo.env Models.parts_grid_fsync_stop_chirality_phi2 e :=
    ⟨fun t i _ => advS_oriented alg.program hr _ i, trivial, hfol, trivial, trivial, trivial⟩
  obtain ⟨X, hX, hav⟩ := runC_avoids alg.program hr
  have hin : InG 20 20 X := by
    rcases hX with rfl | rfl | rfl | rfl <;> simp [InG]
  obtain ⟨t, r, hv⟩ := (hT e rfl henv (fun _ => rfl)).1 (nodeAt X hin)
  apply hav t r
  show gAx (runC alg.program hr t r).1.1 = X
  rw [show (runC alg.program hr t r).1.1 = nodeAt X hin from hv]
  exact gAx_nodeAt X hin

/-! ## D. The rows -/

open MobilityMatters.Formalization in
/-- **Two robots with one colour cannot explore and stop** (FSYNC, common chirality, `φ = 2`):
no algorithm of exactly two robots and at most one colour explores every grid and stops.  The
source cited, [Bramas2023Chirality] Theorem 2, is for perpetual exploration
(`proof/grid-terminating-two-one-colour.md`); this is the terminating case.  Non-vacuity:
`GridNagahama.n_solves`, two robots and two colours in the same model. -/
theorem lb_Bramas2023Chirality_grid_fsync_stop_chirality_phi2_1 :
    Claims.exploration_luminous.obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_phi2_1
      Models.model_grid_fsync_stop_chirality_phi2
      Models.model_grid_fsync_stop_chirality_phi2_assumptions := by
  rintro ⟨alg, ha, hcol, -, -, -, hall⟩
  have hk : alg.1.team = 2 := ha grid20
  have hc1 : alg.1.colours ≤ 1 := hcol grid20
  have hadm := alg.2
  have hc : alg.1.colours = 1 := by have := hadm.1.1; omega
  exact not_task_two alg.1 hk hc hadm.1.2 (hall grid20 (And.intro trivial trivial) trivial)

open MobilityMatters.Formalization in
/-- **The colours of two robots, FSYNC, chirality, `φ = 2`, terminating: two are needed and
suffice**: Algorithm 1 of [Nagahama2022Grid] (two robots, two colours, `GridNagahama.n_solves`),
and no algorithm of two robots and one colour (the previous row). -/
theorem optimal_colours_grid_fsync_stop_chirality_phi2 :
    Claims.exploration_luminous.obligation_optimal_colours_grid_fsync_stop_chirality_phi2
      Models.model_grid_fsync_stop_chirality_phi2
      Models.model_grid_fsync_stop_chirality_phi2_assumptions :=
  ⟨⟨⟨nAlg, nAlg_admissible⟩, fun _ => rfl, fun _ => le_rfl, trivial, trivial, ⟨grid1, And.intro trivial trivial⟩,
    fun w _ => n_solves w⟩, lb_Bramas2023Chirality_grid_fsync_stop_chirality_phi2_1⟩

end MobilityMatters.Survey.ExplorationLuminous.GridTwoOneColour
#print axioms MobilityMatters.Survey.ExplorationLuminous.GridTwoOneColour.lb_Bramas2023Chirality_grid_fsync_stop_chirality_phi2_1
#print axioms MobilityMatters.Survey.ExplorationLuminous.GridTwoOneColour.optimal_colours_grid_fsync_stop_chirality_phi2
