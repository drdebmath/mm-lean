module

public import MobilityMatters.Survey.ExplorationLuminous.GridNagahamaRun

@[expose] public section

/-!
# A singleton robot can be kept from exploring the grid
The adversarial bouncing run from Bramas2023Chirality, Theorem 1, at visibility 1 or 2.
Extracted without statement change from `GridOneRobot.lean` (hub task 442, scope ruling of
21 Nov 2026), so that rows of other variants can use `not_explores_one` without importing
that file's rows. Every declaration here is PROVED.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridOneRobot

open MobilityMatters.Graphs MobilityMatters.Common
open MobilityMatters.Assemble.GraphRobots MobilityMatters.Assemble.GridEgo
open MobilityMatters.Survey.ExplorationLuminous.GridNagahama

/-! ## A. Frames, nodes, views -/

/-- The identity frame. -/
def idF : GFrame := ⟨0, false⟩

theorem idF_fwd (v : ℤ × ℤ) : idF.fwd v = v := by simp [idF, GFrame.fwd]

/-- Two nodes are neighbours. -/
def GAdj {a b : ℕ} (p q : Fin a × Fin b) : Prop := mNorm (gAx q - gAx p) = 1

theorem mNorm_neg (v : ℤ × ℤ) : mNorm (-v) = mNorm v := by
  obtain ⟨x, y⟩ := v; simp [mNorm]

theorem GAdj.symm {a b : ℕ} {p q : Fin a × Fin b} (h : GAdj p q) : GAdj q p := by
  unfold GAdj at *; rw [← neg_sub, mNorm_neg]; exact h

theorem GAdj.ne {a b : ℕ} {p q : Fin a × Fin b} (h : GAdj p q) : q ≠ p := by
  rintro rfl; unfold GAdj at h; simp [mNorm] at h

/-- A node is **complete** for the range `φ`: every point within distance `φ` is a node. -/
def Complete (a b φ : ℕ) (p : Fin a × Fin b) : Prop :=
  ∀ d : ℤ × ℤ, mNorm d ≤ φ → InG a b (gAx p + d)

/-- A node is **deep**: it and its neighbours are complete. -/
def Deep (a b φ : ℕ) (p : Fin a × Fin b) : Prop :=
  Complete a b φ p ∧ ∀ q, GAdj p q → Complete a b φ q

theorem HopView.ext' {V C : Type*} {v w : HopView V C} (h1 : v.visible = w.visible)
    (h2 : v.colours = w.colours) (h3 : v.origin = w.origin) : v = w := by
  cases v; cases w; simp_all

section view

variable {a b φ : ℕ} {C : Type*} {k : ℕ}

theorem visible_complete (adv : Fin k → GFrame) (c : Fin k → (Fin a × Fin b) × C) (i : Fin k)
    (hc : Complete a b φ (c i).1) :
    (egoView a b φ adv c i).visible = {δ | mNorm δ ≤ φ} := by
  ext δ
  simp only [egoView, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩; rwa [GFrame.mNorm_fwd]
  · intro h
    have hin := hc ((adv i).bwd δ) (by rwa [GFrame.mNorm_bwd])
    refine ⟨nodeAt _ hin, ?_, ?_⟩ <;> rw [gAx_nodeAt, add_sub_cancel_left]
    · rwa [GFrame.mNorm_bwd]
    · exact GFrame.fwd_bwd _ _

/-- **The view of a lone robot on a complete node does not depend on its frame.** -/
theorem look_frozen (hk : k ≤ 1) (adv : Fin k → GFrame) (c : Fin k → (Fin a × Fin b) × C)
    (i : Fin k) (hc : Complete a b φ (c i).1) :
    egoView a b φ adv c i = egoView a b φ (fun _ => idF) c i := by
  have hj : ∀ j : Fin k, j = i := fun j => Fin.ext (by have := j.isLt; have := i.isLt; omega)
  refine HopView.ext' ((visible_complete adv c i hc).trans
    (visible_complete (fun _ => idF) c i hc).symm) ?_ rfl
  funext δ
  simp only [egoView]
  congr 2
  ext j
  rw [hj j]
  simp [GFrame.fwd_zero]

/-- A robot stays or moves to a neighbour. -/
theorem move_cases (adv : Fin k → GFrame) (c : Fin k → (Fin a × Fin b) × C) (i : Fin k)
    (act : RobotAct (ℤ × ℤ)) :
    (egoSystem a b φ C k).move adv c i act = (c i).1 ∨
      GAdj (c i).1 ((egoSystem a b φ C k).move adv c i act) := by
  cases act with
  | stay => left; rfl
  | step δ =>
    show (if h : _ then Classical.choose h else (c i).1) = _ ∨ GAdj _ (if h : _ then _ else _)
    split_ifs with h
    · right; exact (Classical.choose_spec h).1
    · left; rfl

/-- A robot that moves named a unit vector. -/
theorem move_unit (adv : Fin k → GFrame) (c : Fin k → (Fin a × Fin b) × C) (i : Fin k)
    (act : RobotAct (ℤ × ℤ)) (h : (egoSystem a b φ C k).move adv c i act ≠ (c i).1) :
    ∃ δ, act = .step δ ∧ mNorm δ = 1 := by
  cases act with
  | stay => exact absurd rfl h
  | step δ =>
    refine ⟨δ, rfl, ?_⟩
    by_contra hδ
    apply h
    show (if h : _ then Classical.choose h else (c i).1) = _
    rw [dite_eq_right]
    rintro ⟨w, hw1, hw2⟩
    rw [← hw2, GFrame.mNorm_fwd] at hδ
    exact hδ hw1

/-- A robot whose frame names the displacement to a neighbour `q` by `δ`, and which steps to
`δ`, moves to `q`. -/
theorem move_target (adv : Fin k → GFrame) (c : Fin k → (Fin a × Fin b) × C) (i : Fin k)
    (δ : ℤ × ℤ) (q : Fin a × Fin b) (hq : GAdj (c i).1 q)
    (hδ : (adv i).fwd (gAx q - gAx (c i).1) = δ) :
    (egoSystem a b φ C k).move adv c i (.step δ) = q := by
  have h : ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (c i).1) = 1 ∧
      (adv i).fwd (gAx w - gAx (c i).1) = δ := ⟨q, hq, hδ⟩
  show (if h : _ then Classical.choose h else (c i).1) = _
  rw [dite_eq_left h]
  have h2 := (Classical.choose_spec h).2.trans hδ.symm
  have := GFrame.fwd_injective _ h2
  exact gAx_injective a b (sub_left_injective this)

end view

/-! ## B. The adversary's frames -/

theorem unit_cases (v : ℤ × ℤ) (hu : mNorm v = 1) :
    v = (1, 0) ∨ v = (-1, 0) ∨ v = (0, 1) ∨ v = (0, -1) := by
  obtain ⟨y, z⟩ := v
  simp only [mNorm] at hu
  have hy := Int.natAbs_eq y
  have hz := Int.natAbs_eq z
  simp only [Prod.mk.injEq]; omega

/-- The rotations act transitively on the unit vectors. -/
theorem exists_rot (v δ : ℤ × ℤ) (hv : mNorm v = 1) (hδ : mNorm δ = 1) :
    ∃ t : Fin 4, qRot^[t.val] v = δ := by
  rcases unit_cases v hv with rfl | rfl | rfl | rfl <;>
    rcases unit_cases δ hδ with rfl | rfl | rfl | rfl <;> decide

open Classical in
/-- The frame that names the displacement `v` by `δ` with a rotation, when there is one. -/
noncomputable def frameFor (v δ : ℤ × ℤ) : GFrame :=
  if h : ∃ t : Fin 4, qRot^[t.val] v = δ then ⟨Classical.choose h, false⟩ else idF

theorem frameFor_oriented (v δ : ℤ × ℤ) : (frameFor v δ).mirror = false := by
  unfold frameFor; split_ifs <;> rfl

theorem frameFor_fwd (v δ : ℤ × ℤ) (hv : mNorm v = 1) (hδ : mNorm δ = 1) :
    (frameFor v δ).fwd v = δ := by
  have h := exists_rot v δ hv hδ
  unfold frameFor
  rw [dite_eq_left h]
  simpa [GFrame.fwd] using Classical.choose_spec h

open Classical in
/-- The neighbour of a node in the direction `(0, 1)`, when it exists. -/
noncomputable def east {a b : ℕ} (q : Fin a × Fin b) : Fin a × Fin b :=
  if h : InG a b (gAx q + (0, 1)) then nodeAt _ h else q

theorem east_adj {a b φ : ℕ} (hφ : 1 ≤ φ) {q : Fin a × Fin b} (hq : Complete a b φ q) :
    GAdj q (east q) := by
  have h := hq (0, 1) (by simp [mNorm]; omega)
  unfold east GAdj
  rw [dite_eq_left h, gAx_nodeAt, add_sub_cancel_left]
  rfl

/-! ## C. The bouncing run -/

section bounce

variable {c K : ℕ} (p : EgoProgram c K) (w : GridRobotInstance) (φ : ℕ)

/-- The system of the program on the grid of the instance. -/
noncomputable abbrev Sys := egoSystem w.a w.b φ (Fin c) p.robots
/-- The algorithm of the program on that grid. -/
noncomputable abbrev Alg := p.toAlgorithm w.a w.b φ

/-- The action the program takes in the identity frame. -/
noncomputable def idAct (cfg : Configuration (Sys p w φ) (Fin K)) (i : Fin p.robots) :
    RobotAct (ℤ × ℤ) :=
  ((Alg p w φ).compute (cfg i).2
    ((Sys p w φ).look (fun _ => idF) (fun j => (cfg j).1) i)).2.2

/-- Where the adversary sends a robot that steps from a complete node: back to the node it
came from, or, at the start, to its eastern neighbour. -/
noncomputable def target (pos : Fin w.a × Fin w.b) (prev : Option (Fin w.a × Fin w.b)) :
    Fin w.a × Fin w.b :=
  match prev with
  | some q => q
  | none => east pos

/-- **The adversary's frames**: a rotation naming the displacement to the target by the
robot's step, when it steps. -/
noncomputable def chosen (cfg : Configuration (Sys p w φ) (Fin K))
    (prev : Option (Fin w.a × Fin w.b)) (i : Fin p.robots) : GFrame :=
  match idAct p w φ cfg i with
  | .stay => idF
  | .step δ => frameFor (gAx (target w (cfg i).1.1 prev) - gAx (cfg i).1.1) δ

variable (hk : p.robots = 1)

/-- The robot. -/
def i0 : Fin p.robots := ⟨0, by omega⟩

open Classical in
/-- **The bouncing run**, with the node the robot came from. -/
noncomputable def bounce : ℕ → Configuration (Sys p w φ) (Fin K) × Option (Fin w.a × Fin w.b)
  | 0 => (Assumptions.Model.Topology.GridEgo.startConfig
      Assumptions.Engine.Start.Designated.meaning p w φ, none)
  | t + 1 =>
    let st := bounce t
    let cfg' := step (Sys p w φ) (Alg p w φ) Set.univ (chosen p w φ st.1 st.2) st.1
    (cfg', if (cfg' (i0 p hk)).1.1 = (st.1 (i0 p hk)).1.1 then st.2 else some (st.1 (i0 p hk)).1.1)

/-- The start node of the robot. -/
noncomputable def p0 : Fin w.a × Fin w.b := ((bounce p w φ hk 0).1 (i0 p hk)).1.1

open Classical in
/-- **The invariant of the bouncing run**: the node the robot came from is a neighbour; a
deep node it stands on, or came from, is its start or the start's eastern neighbour. -/
theorem bounce_inv (hφ1 : 1 ≤ φ) (t : ℕ) :
    (∀ q, (bounce p w φ hk t).2 = some q → GAdj ((bounce p w φ hk t).1 (i0 p hk)).1.1 q) ∧
      ((bounce p w φ hk t).2 = none → ((bounce p w φ hk t).1 (i0 p hk)).1.1 = p0 p w φ hk) ∧
      (Deep w.a w.b φ ((bounce p w φ hk t).1 (i0 p hk)).1.1 →
        ((bounce p w φ hk t).1 (i0 p hk)).1.1 = p0 p w φ hk ∨
          ((bounce p w φ hk t).1 (i0 p hk)).1.1 = east (p0 p w φ hk)) ∧
      (∀ q, (bounce p w φ hk t).2 = some q → Deep w.a w.b φ q →
        q = p0 p w φ hk ∨ q = east (p0 p w φ hk)) := by
  have hk1 : p.robots ≤ 1 := hk.le
  induction t with
  | zero =>
    refine ⟨fun q h => absurd h (by simp [bounce]), fun _ => rfl, fun _ => Or.inl rfl,
      fun q h => absurd h (by simp [bounce])⟩
  | succ t ih =>
    obtain ⟨I1, I2, I3, I4⟩ := ih
    obtain ⟨st, hst⟩ : ∃ st, st = bounce p w φ hk t := ⟨_, rfl⟩
    rw [← hst] at I1 I2 I3 I4
    set i := i0 p hk with hi
    set cfg := st.1 with hcfg
    set prev := st.2 with hprev
    set pos := (cfg i).1.1 with hpos
    set adv := chosen p w φ cfg prev with hadv
    set cfg' := step (Sys p w φ) (Alg p w φ) Set.univ adv cfg with hcfg'
    have hb1 : (bounce p w φ hk (t + 1)).1 = cfg' := by
      show (step (Sys p w φ) (Alg p w φ) Set.univ
        (chosen p w φ (bounce p w φ hk t).1 (bounce p w φ hk t).2) (bounce p w φ hk t).1) = _
      rw [← hst]
    have hb2 : (bounce p w φ hk (t + 1)).2 =
        if (cfg' i).1.1 = pos then prev else some pos := by
      show (if _ = _ then (bounce p w φ hk t).2 else some _) = _
      rw [← hst]
    have hnew : (cfg' i).1.1 = (Sys p w φ).move adv (fun j => (cfg j).1) i
        ((Alg p w φ).compute (cfg i).2 ((Sys p w φ).look adv (fun j => (cfg j).1) i)).2.2 :=
      step_active_position _ _ _ _ _ (Set.mem_univ i)
    have hfroz : Complete w.a w.b φ pos →
        ((Alg p w φ).compute (cfg i).2 ((Sys p w φ).look adv (fun j => (cfg j).1) i)).2.2 =
          idAct p w φ cfg i := by
      intro hc
      have hl : (Sys p w φ).look adv (fun j => (cfg j).1) i =
          (Sys p w φ).look (fun _ => idF) (fun j => (cfg j).1) i := by
        show egoView w.a w.b φ adv (fun j => (cfg j).1) i =
          egoView w.a w.b φ (fun _ => idF) (fun j => (cfg j).1) i
        exact look_frozen hk1 adv _ i hc
      unfold idAct
      rw [hl]
    rw [hb1, hb2]
    by_cases hA : Complete w.a w.b φ pos ∧ ∃ δ, idAct p w φ cfg i = .step δ ∧ mNorm δ = 1
    · obtain ⟨hc, δ, hact, hδ⟩ := hA
      have htadj : GAdj pos (target w pos prev) := by
        cases hpv : prev with
        | some q => exact I1 q hpv
        | none => exact east_adj hφ1 hc
      have hframe : adv i = frameFor (gAx (target w pos prev) - gAx pos) δ := by
        show chosen p w φ cfg prev i = _
        unfold chosen
        rw [hact]
      have hmove : (cfg' i).1.1 = target w pos prev := by
        rw [hnew, hfroz hc, hact]
        apply move_target
        · exact htadj
        · rw [hframe]
          exact frameFor_fwd _ _ htadj hδ
      have hne : (cfg' i).1.1 ≠ pos := by
        rw [hmove]; exact htadj.ne
      simp only [hne, ↓reduceIte]
      refine ⟨?_, fun h => absurd h (by simp), ?_, ?_⟩
      · intro q hq
        cases hq
        exact hmove ▸ htadj.symm
      · intro hd
        rw [hmove] at hd ⊢
        cases hpv : prev with
        | some q =>
          simp only [hpv] at hd
          exact I4 q hpv hd
        | none =>
          have : target w pos none = east pos := rfl
          rw [this, I2 hpv]
          exact Or.inr rfl
      · intro q hq hd
        cases hq
        exact I3 hd
    · by_cases hstay : (cfg' i).1.1 = pos
      · simp only [hstay, ↓reduceIte]
        exact ⟨I1, I2, I3, I4⟩
      · simp only [hstay, ↓reduceIte]
        have hadj : GAdj pos (cfg' i).1.1 := by
          rcases move_cases (φ := φ) (C := Fin c) adv (fun j => (cfg j).1) i
            ((Alg p w φ).compute (cfg i).2 ((Sys p w φ).look adv (fun j => (cfg j).1) i)).2.2
            with h | h
          · exact absurd (hnew.trans h) hstay
          · exact hnew ▸ h
        refine ⟨?_, fun h => absurd h (by simp), ?_, ?_⟩
        · intro q hq
          cases hq
          exact hadj.symm
        · intro hd
          exfalso
          have hc : Complete w.a w.b φ pos := hd.2 pos hadj.symm
          obtain ⟨δ, hδact, hδ⟩ := move_unit (φ := φ) (C := Fin c) adv (fun j => (cfg j).1) i
            ((Alg p w φ).compute (cfg i).2 ((Sys p w φ).look adv (fun j => (cfg j).1) i)).2.2
            (fun h => hstay (hnew.trans h))
          exact hA ⟨hc, δ, (hfroz hc).symm.trans hδact, hδ⟩
        · intro q hq hd
          cases hq
          exact I3 hd

/-- **The robot never stands on a deep node other than its start and the start's eastern
neighbour.** -/
theorem bounce_avoids (hφ1 : 1 ≤ φ) (t : ℕ) (D : Fin w.a × Fin w.b)
    (hD : Deep w.a w.b φ D) (h0 : D ≠ p0 p w φ hk) (h1 : D ≠ east (p0 p w φ hk)) :
    ((bounce p w φ hk t).1 (i0 p hk)).1.1 ≠ D := by
  intro h
  rcases (bounce_inv p w φ hk hφ1 t).2.2.1 (h ▸ hD) with h' | h'
  · exact h0 (h ▸ h')
  · exact h1 (h ▸ h')

end bounce

/-! ## D. The grid `9 × 9` and its deep nodes -/

theorem complete_of_bounds {a b φ : ℕ} (hφ : φ ≤ 2) (p : Fin a × Fin b)
    (h1 : 2 ≤ p.1.val) (h2 : p.1.val + 3 ≤ a) (h3 : 2 ≤ p.2.val) (h4 : p.2.val + 3 ≤ b) :
    Complete a b φ p := by
  intro d hd
  obtain ⟨x, y⟩ := d
  simp only [mNorm] at hd
  have hx := Int.natAbs_eq x
  have hy := Int.natAbs_eq y
  simp only [InG, gAx, Prod.fst_add, Prod.snd_add]
  omega

/-- A node at least three rows and columns from every side is deep for `φ ≤ 2`. -/
theorem deep_of_bounds {a b φ : ℕ} (hφ : φ ≤ 2) (p : Fin a × Fin b)
    (h1 : 3 ≤ p.1.val) (h2 : p.1.val + 4 ≤ a) (h3 : 3 ≤ p.2.val) (h4 : p.2.val + 4 ≤ b) :
    Deep a b φ p := by
  refine ⟨complete_of_bounds hφ p (by omega) (by omega) (by omega) (by omega), fun q hq => ?_⟩
  unfold GAdj at hq
  have hu := unit_cases _ hq
  obtain ⟨⟨r, hr⟩, ⟨c, hc⟩⟩ := p
  obtain ⟨⟨r', hr'⟩, ⟨c', hc'⟩⟩ := q
  simp only [gAx, Prod.mk_sub_mk, Prod.mk.injEq] at hu
  simp only at h1 h2 h3 h4
  apply complete_of_bounds hφ <;> simp only <;> omega

/-- The **grid of `9` rows of `9` nodes** (the adversary's placement is not read: the start is
designated). -/
def grid9 : GridRobotInstance := ⟨9, 9, by norm_num, by norm_num, fun _ _ => (0, 0)⟩

/-- Three deep nodes of the grid `9 × 9`. -/
def deepA : Fin 9 × Fin 9 := (3, 3)
def deepB : Fin 9 × Fin 9 := (3, 4)
def deepC : Fin 9 × Fin 9 := (3, 5)

/-- **Among three deep nodes one avoids any two nodes.** -/
theorem exists_deep_avoiding {φ : ℕ} (hφ : φ ≤ 2) (x y : Fin 9 × Fin 9) :
    ∃ D : Fin 9 × Fin 9, Deep 9 9 φ D ∧ D ≠ x ∧ D ≠ y := by
  have hA : Deep 9 9 φ deepA := deep_of_bounds hφ _ (by decide) (by decide) (by decide) (by decide)
  have hB : Deep 9 9 φ deepB := deep_of_bounds hφ _ (by decide) (by decide) (by decide) (by decide)
  have hC : Deep 9 9 φ deepC := deep_of_bounds hφ _ (by decide) (by decide) (by decide) (by decide)
  have hAB : deepA ≠ deepB := by decide
  have hAC : deepA ≠ deepC := by decide
  have hBC : deepB ≠ deepC := by decide
  by_cases h1 : deepA ≠ x ∧ deepA ≠ y
  · exact ⟨deepA, hA, h1⟩
  by_cases h2 : deepB ≠ x ∧ deepB ≠ y
  · exact ⟨deepB, hB, h2⟩
  push Not at h1 h2
  refine ⟨deepC, hC, ?_, ?_⟩
  · rintro rfl
    exact hAB ((h1 hAC).trans (h2 hBC).symm)
  · rintro rfl
    have hx1 : deepA = x := by
      by_contra h; exact hAC (h1 h)
    have hx2 : deepB = x := by
      by_contra h; exact hBC (h2 h)
    exact hAB (hx1.trans hx2.symm)

/-! ## E. One robot cannot explore -/

/-- **No program of at most one robot explores the grid `9 × 9`**, terminating or not, in any
grid variant with a designated start, FSYNC, no faults and a range `1 ≤ φ ≤ 2` (the adversary
uses rotations only, so the chirality does not matter), and an exclusivity that allows the runs
of a single robot (`AdmitsSolo`: towers and exclusivity both do).  Stated over the meanings of the
assumptions (`Topology.GridEgo.Parts`, stage 3 of the split, 13 Nov 2026); the old statement over
the old engine's axes is derived in `Assemble/GraphRobots/SplitCheckProofs.lean`. -/
theorem not_explores_one (P : Assumptions.Model.Topology.GridEgo.Parts)
    (hst : P.start = Assumptions.Engine.Start.Designated.meaning)
    (hf : P.faults = Assumptions.Model.Faults.None.meaning)
    (hs : P.scheduler = Assumptions.Family.Scheduler.FSync.meaning)
    (hex : P.exclusivity.AdmitsSolo)
    (hφ1 : 1 ≤ P.visibility.range) (hφ : P.visibility.range ≤ 2)
    (alg : EgoAlgorithm) (hk : alg.team ≤ 1) :
    ∃ e : EgoProgram.Run alg.program grid9.a grid9.b P.visibility.range,
      e.conf 0 = Assumptions.Model.Topology.GridEgo.startConfig P.start alg.program grid9 P.visibility.range ∧
      Assumptions.Model.Topology.GridEgo.env P e ∧ P.scheduler.run e ∧ NoFaults e ∧
      ∃ D : Fin 9 × Fin 9, ∀ t r, (e.conf t r).1.1 ≠ D := by
  set φ := P.visibility.range with hφdef
  set p := alg.program with hp
  have hk' : p.robots ≤ 1 := hk
  rcases Nat.lt_or_ge p.robots 1 with h0 | h1
  · have hz : p.robots = 0 := by omega
    let e : EgoProgram.Run p grid9.a grid9.b φ :=
      { conf := fun _ => Assumptions.Model.Topology.GridEgo.startConfig P.start p grid9 φ
        sched := fun _ => Set.univ
        adv := fun _ _ => idF }
    have hfol : ∀ t i, e.FollowsStep t i := fun _ i => absurd i.isLt (by omega)
    have : Subsingleton (Fin p.robots) := Fin.subsingleton_iff_le_one.mpr hk'
    refine ⟨e, rfl, ⟨fun _ i => absurd i.isLt (by omega), hex e,
        by rw [hf]; exact hfol, by rw [hf]; trivial, by rw [hf]; trivial, by rw [hf]; trivial⟩,
      by rw [hs]; exact fun _ => rfl, hfol, deepA, fun t r => absurd r.isLt (by omega)⟩
  · have hk1 : p.robots = 1 := by omega
    let e : EgoProgram.Run p grid9.a grid9.b φ :=
      { conf := fun t => (bounce p grid9 φ hk1 t).1
        sched := fun _ => Set.univ
        adv := fun t => chosen p grid9 φ (bounce p grid9 φ hk1 t).1 (bounce p grid9 φ hk1 t).2 }
    have hfol : ∀ t i, e.FollowsStep t i := fun _ _ => rfl
    have hji : ∀ j : Fin p.robots, j = i0 p hk1 :=
      fun j => Fin.ext (by
        have h1 := j.isLt
        have h2 : alg.program.robots = 1 := hk1
        show j.val = 0
        omega)
    have hor : ∀ t i, (e.adv t i).mirror = false := by
      intro t i
      show (chosen p grid9 φ _ _ i).mirror = false
      unfold chosen
      split
      · rfl
      · exact frameFor_oriented _ _
    obtain ⟨D, hD, hD0, hD1⟩ := exists_deep_avoiding hφ (p0 p grid9 φ hk1) (east (p0 p grid9 φ hk1))
    have : Subsingleton (Fin p.robots) := Fin.subsingleton_iff_le_one.mpr hk'
    refine ⟨e, ?_, ⟨fun t i _ => hor t i, hex e,
        by rw [hf]; exact hfol, by rw [hf]; trivial, by rw [hf]; trivial, by rw [hf]; trivial⟩,
      by rw [hs]; exact fun _ => rfl, hfol, D, fun t r => ?_⟩
    · show Assumptions.Model.Topology.GridEgo.startConfig
        Assumptions.Engine.Start.Designated.meaning p grid9 φ = _
      rw [hst]
    · rw [hji r]
      exact bounce_avoids p grid9 φ hk1 hφ1 t D hD hD0 hD1

end MobilityMatters.Survey.ExplorationLuminous.GridOneRobot

