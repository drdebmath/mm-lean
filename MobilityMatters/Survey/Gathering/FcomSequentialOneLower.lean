module

public import MobilityMatters.Survey.Gathering.FcomSequentialTwo

@[expose] public section

/-!
# One colour does not suffice for gathering under the sequential scheduler (rows 70–71)

Rows `Claims.gathering.obligation_lb_Terai2023Gathering_fcom_sequential_0` (one colour does not
suffice) and `Claims.gathering.obligation_optimal_colours_fcom_sequential` (exactly two colours)
for `model_fcom_sequential` (tracker rows 70–71 of `verify/survey/gathering.md`; design in
`proof/gathering-fcom-sequential-one-lower.md`, port of 10 November 2026 at its end).

## What must be proved (the two statements, unfolded one level)

`model_fcom_sequential = PlaneArbitraryLights.assembleT axes_fcom_sequential goal_fcom_sequential`.
Its algorithms are the **uniform programs** `u : PlaneUniformProgram axes_fcom_sequential` (one
`compute` for every team, reading a team-free view and the instance's pattern); its worlds are
`LightWorld`s `⟨⟨k, ⟨start, pattern⟩⟩, initial⟩` with `k ≥ 3`, any start (towers allowed), any
pattern and any initial colour codes; every world is admitted (`admits` is `True`);
`coloursAt u w = u.c` (the memory is `fcom`, not oblivious); `Solves u w` says that every
admitted run gathers for ever: initial configuration of the instance, sequential schedule
(`IsSequential`: one robot per round, every robot infinitely often), any frames (no agreement:
any similarity, chosen per robot and per round), no faults.

* Row 70 is `QuestionOnT M (fun _ => True) .finite (Bound.atMost (fun _ => 1)) .finite .finite`:
  `¬ ∃ u C, MeetsOn M (fun w => Covers M .finite C u w ∧ True) (atMost 1) .finite .finite u`.
  With the class `.finite` every world is covered, so it says: **no uniform program with at most
  one colour solves every admitted instance** (one failing instance per program suffices; the
  statement does not ask for a failure at every team).  The shape itself carries no witness;
  the generator's comment asks for a witness that the class is inhabited and that the model is
  not degenerate: `row70_met` (`QuestionOnT.Met`: Algorithm 7 of row 69 meets the goal on a
  covered instance) and `row70_small` (a one-colour program covers an instance).
* Row 71 is `ColourComplexityIsT M 2 .finite`:
  `ClaimT M .finite (atMost 2) .finite .finite` (row 69, `FcomSequentialTwo`) and every program
  that covers some world and solves every covered world has `2 ≤ coloursAt` on a covered world.

## The model, checked against the design's points

* Frames: `PlaneAdv.frames : Fin k → Frame`, chosen by the adversary **per round and per robot**
  (self-inconsistent); the axis `frames := .none` allows every similarity, with reflection and
  any unit (`frames_ok`).
* Non-rigid moves: `PlaneAdv.travel` is the adversary's; travel `1` reaches the destination
  (`stopPoint_one`, `step_active_reach`).
* The view (`multiplicity := .none`, light access `.others`): the robot's own local position,
  the **set** of local positions (its own included), no own colour, and the **set** of local
  `(position, colour)` pairs of the other robots, *including those at its own position*.  So
  the generated view is **local-aware**: even with one colour a robot sees whether another robot
  shares its point.  This breaks step A2 of the design as stated (the lone robot `x` and a robot
  `y` of the tower at `q` do not have the same view); see the adversary below.

## The adversary actually used (A1–A4 adapted to the local-aware view)

* A1 (`safe_of_two`, `others_eq_of_not_safe`): an activation of `r` can gather only if all the
  other robots are at one point.
* A2 (`actualView_tower`, `towerView_halfTurn`, `frozen_swap`): the view of a robot that
  shares its point `q` with another robot, `p` being the only other occupied point, is
  `towerView G p q`, for every team; and with the half-turn frame the robots of the two points
  of a two-point configuration *in which both points are towers* have equal views.
* Case split on the program (`FrozenAt`): either (A) in some two-point configuration `(p, q)` the
  tower robots compute their own point in every frame; then the four-robot instance with two
  robots on each point never moves (`confA_pos`, `not_solves_A`); or (B) tower robots can always
  be made to leave; then A3 (`pre_of_not_safe`): with three robots, an unsafe activation of `r`
  (the two others at one point `q`) is pre-empted by making one of them leave `q`; and A4
  (`confB`, `confB_not_gathered`, `confB_fair`): the robot due in rounds `2m, 2m + 1` is
  `m mod 3`; it is activated in round `2m` if that is safe, else in round `2m + 1` after a
  pre-emption.  No configuration of the run is gathered (`not_solves_B`).
-/

namespace MobilityMatters.Survey.Gathering.FcomSequentialOneLower

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Schedule MobilityMatters.Assemble.Plane MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Assemble (PlaneArbitraryLights.initialConf)

/-! ## The half-turn of a frame -/

/-- The frame `G` composed with the half-turn of the plane about the midpoint of `p` and `q`
(a direct isometry: the rotation matrix is `-R`, the unit is kept). -/
noncomputable def halfTurn (G : Frame) (p q : P) : Frame where
  origin := p + q - G.origin
  scale := G.scale
  scale_pos := G.scale_pos
  R := -G.R
  orthogonal := by simp [Matrix.transpose_neg, G.orthogonal]

theorem halfTurn_toLocal (G : Frame) (p q x : P) :
    (halfTurn G p q).toLocal x = G.toLocal (p + q - x) := by
  simp only [Frame.toLocal, halfTurn]
  congr 2
  rw [Matrix.neg_mulVec, ← Matrix.mulVec_neg]
  congr 1
  rw [← WithLp.ofLp_neg]
  congr 1
  abel

theorem halfTurn_toGlobal (G : Frame) (p q y : P) :
    (halfTurn G p q).toGlobal y = p + q - G.toGlobal y := by
  have h : (halfTurn G p q).toLocal (p + q - G.toGlobal y) = y := by
    rw [halfTurn_toLocal, show p + q - (p + q - G.toGlobal y) = G.toGlobal y by abel,
      Frame.toLocal_toGlobal]
  have h' := congrArg (halfTurn G p q).toGlobal h
  rw [Frame.toGlobal_toLocal] at h'
  exact h'.symm

/-- With travel `1` a robot reaches its destination. -/
theorem stopPoint_one (p D : P) (δ : ℝ) : stopPoint p D 1 δ = D := by
  simp [stopPoint]

/-! ## The engine, for any program of the model -/

section Engine

variable (u : PlaneUniformProgram axes_fcom_sequential) (F : Multiset P)

/-- The system of the program `u` on the team `k`, with the pattern `F`. -/
noncomputable abbrev Sys (k : ℕ) := PlaneAlgo.system axes_fcom_sequential ((u.run k).at F)

/-- The engine's algorithm of the program `u` on the team `k`, with the pattern `F`. -/
noncomputable abbrev Alg (k : ℕ) := PlaneAlgo.algorithm axes_fcom_sequential ((u.run k).at F)

/-- The configurations of the engine. -/
abbrev Cfg (k : ℕ) := Configuration (Sys u F k) (planeState axes_fcom_sequential.memory)

/-- The positions and the lights of a configuration. -/
def pc {k : ℕ} (c : Cfg u F k) : Fin k → P × Fin u.c := fun j => (c j).1

/-- The position of a robot in a configuration. -/
def pos {k : ℕ} (c : Cfg u F k) (j : Fin k) : P := (c j).1.1

theorem pc_fst {k : ℕ} (c : Cfg u F k) (j : Fin k) : (pc u F c j).1 = pos u F c j := rfl

/-- The view the engine hands to the program of the activated robot `r` (team index `0`). -/
noncomputable def actualView {k : ℕ} (c : ℕ) (adv : PlaneAdv k) (cfg : Fin k → P × Fin c)
    (r : Fin k) : planeView .none .others c 0 :=
  reindexPlaneView (planeSnapshot.view .others
    ((planeLightSystem k .none .unlimited (.nonRigid 1) .others c).look adv cfg r))

/-- **The engine's step for the activated robot**: it moves (non-rigidly, `δ = 1`) towards the
global image of the destination its program computes on its view. -/
theorem step_active_pos {k : ℕ} (r : Fin k) (adv : PlaneAdv k) (c : Cfg u F k) :
    pos u F (Common.step (Sys u F k) (Alg u F k) {r} adv c) r =
      stopPoint (pos u F c r) ((adv.frames r).toGlobal
        (u.compute F (actualView u.c adv (pc u F c) r)).2.2) (adv.travel r) 1 := by
  simp only [pos, Common.step, Set.mem_singleton_iff, ite_true]
  rfl

/-- With travel `1`, the activated robot reaches the global image of its destination. -/
theorem step_active_reach {k : ℕ} (r : Fin k) (adv : PlaneAdv k) (htr : adv.travel r = 1)
    (c : Cfg u F k) :
    pos u F (Common.step (Sys u F k) (Alg u F k) {r} adv c) r =
      (adv.frames r).toGlobal (u.compute F (actualView u.c adv (pc u F c) r)).2.2 := by
  rw [step_active_pos, htr]
  exact stopPoint_one _ _ _

/-- A robot that is not activated does not move. -/
theorem step_inactive_pos {k : ℕ} {r j : Fin k} (h : j ≠ r) (adv : PlaneAdv k) (c : Cfg u F k) :
    pos u F (Common.step (Sys u F k) (Alg u F k) {r} adv c) j = pos u F c j := by
  simp only [pos, Common.step, Set.mem_singleton_iff, h, ite_false]
  rfl

end Engine

/-! ## The view of a robot that shares its point, in a configuration with two points -/

/-- **The tower view**: the view of a robot at `q`, in the frame `G`, when another robot shares
`q`, the only other occupied point is `p`, and every light shows `c0`.  It is the view of the
engine (`actualView_tower`) for every team size. -/
noncomputable def towerView {c : ℕ} (c0 : Fin c) (G : Frame) (p q : P) :
    planeView .none .others c 0 :=
  (⟨G.toLocal q, {G.toLocal q, G.toLocal p}, none, {(G.toLocal q, c0), (G.toLocal p, c0)}⟩ :
    LightView .none (Fin c) 0)

theorem actualView_tower {k c : ℕ} (c0 : Fin c) (adv : PlaneAdv k) (cfg : Fin k → P × Fin c)
    (y : Fin k) {p q : P} (hpq : p ≠ q) (hcol : ∀ j, (cfg j).2 = c0)
    (h2 : ∀ j, (cfg j).1 = p ∨ (cfg j).1 = q) (hy : (cfg y).1 = q)
    (hz : ∃ z, z ≠ y ∧ (cfg z).1 = q) (hx : ∃ x, (cfg x).1 = p) :
    actualView c adv cfg y = towerView c0 (adv.frames y) p q := by
  obtain ⟨z, hzy, hzq⟩ := hz
  obtain ⟨x, hxp⟩ := hx
  have hxy : x ≠ y := by rintro rfl; exact hpq (hxp.symm.trans hy)
  set G := adv.frames y
  have hseen : (Multiplicity.observe .none
      (visiblePositions .unlimited G (fun j => (cfg j).1) y) : Finset P) =
      {G.toLocal q, G.toLocal p} := by
    ext v
    simp only [Multiplicity.observe, visiblePositions, Multiset.mem_toFinset, Multiset.mem_cons,
      Multiset.mem_map, Finset.mem_val, visibleRobots, Finset.mem_filter, Finset.mem_univ,
      true_and, Visibility.Sees, SeesUnlimited, and_true, Finset.mem_insert,
      Finset.mem_singleton, hy]
    constructor
    · rintro (h | ⟨j, -, rfl⟩)
      · exact Or.inl h
      · rcases h2 j with h | h <;> rw [h] <;> simp
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨x, hxy, by rw [hxp, h]⟩
  have hlights : (Multiplicity.observe .none
      (visibleColoredRobots .unlimited G (fun j => (cfg j).1) (fun j => (cfg j).2) y) :
        Finset (P × Fin c)) = {(G.toLocal q, c0), (G.toLocal p, c0)} := by
    ext ⟨v, l⟩
    simp only [Multiplicity.observe, visibleColoredRobots, Multiset.mem_toFinset,
      Multiset.mem_map, Finset.mem_val, visibleRobots, Finset.mem_filter, Finset.mem_univ,
      true_and, Visibility.Sees, SeesUnlimited, and_true, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, hcol]
    constructor
    · rintro ⟨j, -, rfl, rfl⟩
      rcases h2 j with h | h <;> rw [h] <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨z, hzy, by rw [hzq], rfl⟩
      · exact ⟨x, hxy, by rw [hxp], rfl⟩
  simp only [actualView, towerView, planeLightSystem, planeSnapshot.view, reindexPlaneView]
  rw [← hseen, ← hlights, hy]

/-! ## The case split: are the tower robots of a two-point configuration frozen? -/

section Cases

variable (u : PlaneUniformProgram axes_fcom_sequential) (F : Multiset P)

/-- The initial colour of the program, as an element of its palette. -/
def col0 : Fin u.c := u.initLight

/-- **The tower robots are frozen at `(p, q)`**: in every frame, a robot at `q` that shares `q`
with another robot, `p` being the only other occupied point, computes the destination `q`. -/
def FrozenAt (p q : P) : Prop :=
  ∀ G : Frame, G.toGlobal (u.compute F (towerView (col0 u) G p q)).2.2 = q

theorem towerView_halfTurn {c : ℕ} (c0 : Fin c) (G : Frame) (p q : P) :
    towerView c0 (halfTurn G p q) p q = towerView c0 G q p := by
  unfold towerView
  rw [halfTurn_toLocal, halfTurn_toLocal, add_sub_cancel_right, add_sub_cancel_left]

/-- **A2, in the local-aware model**: the robots at the two points of a two-point configuration in
which both points hold at least two robots have the same view (the half-turn frame); so if the
tower robots are frozen at `(p, q)`, they are frozen at `(q, p)`. -/
theorem frozen_swap {p q : P} (h : FrozenAt u F p q) : FrozenAt u F q p := by
  intro G
  have h' := h (halfTurn G p q)
  rw [towerView_halfTurn, halfTurn_toGlobal] at h'
  set x := G.toGlobal (u.compute F (towerView (col0 u) G q p)).2.2
  calc x = p + q - (p + q - x) := by abel
    _ = p + q - q := by rw [h']
    _ = p := by abel

end Cases

/-- With one colour, every light is the initial one. -/
theorem light_eq {u : PlaneUniformProgram axes_fcom_sequential} (hc : u.c = 1) (a : Fin u.c) :
    a = col0 u := by
  apply Fin.ext
  have h1 := a.isLt
  have h2 := (col0 u).isLt
  omega

/-- The adversary's default choice: the global frame for every robot, travel `1`. -/
noncomputable def advDefault (k : ℕ) : PlaneAdv k := ⟨fun _ => compassFrame, fun _ => 1⟩

/-! ## Case A: frozen tower robots; four robots, two on each point, never move -/

section FrozenRun

variable {u : PlaneUniformProgram axes_fcom_sequential} {F : Multiset P}

/-- The start of the frozen run: robots `0, 1` at `q`, robots `2, 3` at `p`. -/
noncomputable def startA (p q : P) : Config 4 := fun i => if (i : ℕ) < 2 then q else p

/-- The robot activated in round `t` of the frozen run (round robin). -/
def actA (t : ℕ) : Fin 4 := ⟨t % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The frozen run's configurations. -/
noncomputable def confA (c₀ : Cfg u F 4) : ℕ → Cfg u F 4
  | 0 => c₀
  | t + 1 => Common.step (Sys u F 4) (Alg u F 4) {actA t} (advDefault 4) (confA c₀ t)

theorem frozen_step (hc : u.c = 1) {p q : P} (hpq : p ≠ q) (hfz : FrozenAt u F p q)
    (c : Cfg u F 4) (hpos : ∀ i, pos u F c i = startA p q i) (r : Fin 4) (i : Fin 4) :
    pos u F (Common.step (Sys u F 4) (Alg u F 4) {r} (advDefault 4) c) i = startA p q i := by
  by_cases hir : i = r
  · subst hir
    rw [step_active_reach u F i _ rfl]
    have hcol : ∀ j, (pc u F c j).2 = col0 u := fun j => light_eq hc _
    have h2 : ∀ j, (pc u F c j).1 = p ∨ (pc u F c j).1 = q := by
      intro j; rw [pc_fst, hpos j]; unfold startA; split_ifs <;> simp
    by_cases hi : (i : ℕ) < 2
    · obtain ⟨z, hz1, hz2⟩ : ∃ z : Fin 4, z ≠ i ∧ (z : ℕ) < 2 := by revert i hi; decide
      have hq : startA p q i = q := by simp [startA, hi]
      rw [hq, actualView_tower _ _ _ i hpq hcol h2 (by rw [pc_fst, hpos i, hq])
        ⟨z, hz1, by rw [pc_fst, hpos z]; simp [startA, hz2]⟩
        ⟨2, by rw [pc_fst, hpos 2]; simp [startA]⟩]
      exact hfz _
    · obtain ⟨z, hz1, hz2⟩ : ∃ z : Fin 4, z ≠ i ∧ ¬ (z : ℕ) < 2 := by revert i hi; decide
      have hp : startA p q i = p := by simp [startA, hi]
      rw [hp, actualView_tower _ _ _ i hpq.symm hcol (fun j => (h2 j).symm)
        (by rw [pc_fst, hpos i, hp])
        ⟨z, hz1, by rw [pc_fst, hpos z]; simp [startA, hz2]⟩
        ⟨0, by rw [pc_fst, hpos 0]; simp [startA]⟩]
      exact frozen_swap u F hfz _
  · rw [step_inactive_pos u F hir, hpos i]

theorem confA_pos (hc : u.c = 1) {p q : P} (hpq : p ≠ q) (hfz : FrozenAt u F p q)
    (c₀ : Cfg u F 4) (h0 : ∀ i, pos u F c₀ i = startA p q i) (t : ℕ) (i : Fin 4) :
    pos u F (confA c₀ t) i = startA p q i := by
  induction t generalizing i with
  | zero => exact h0 i
  | succ t ih => exact frozen_step hc hpq hfz _ ih _ i

end FrozenRun

/-! ## Case B: tower robots that can be made to move; three robots, pre-emption -/

section EscapeRun

variable {u : PlaneUniformProgram axes_fcom_sequential} {F : Multiset P}

/-- A configuration is **gathered** when all robots are at one point. -/
def Gathered {k : ℕ} (c : Cfg u F k) : Prop := ∀ i j, pos u F c i = pos u F c j

/-- **A safe activation** of `r` in `c`: some choice of the adversary (frames and travel) leaves
the configuration not gathered after the activation of `r` alone. -/
def Safe {k : ℕ} (c : Cfg u F k) (r : Fin k) : Prop :=
  ∃ A : PlaneAdv k, ¬ Gathered (Common.step (Sys u F k) (Alg u F k) {r} A c)

/-- **A pre-emption** for `r` in `c`: one activation (of some robot `y`) that leaves the
configuration not gathered and after which the activation of `r` is safe. -/
def Pre {k : ℕ} (c : Cfg u F k) (r : Fin k) : Prop :=
  ∃ y : Fin k, ∃ A : PlaneAdv k, ¬ Gathered (Common.step (Sys u F k) (Alg u F k) {y} A c) ∧
    Safe (Common.step (Sys u F k) (Alg u F k) {y} A c) r

/-- **The adversary's choice** for the robot `r` that is due: activate `r` if that is safe;
otherwise pre-empt. -/
noncomputable def choice {k : ℕ} (c : Cfg u F k) (r : Fin k) : Fin k × PlaneAdv k :=
  if h : Safe c r then (r, Classical.choose h)
  else if h' : Pre c r then (Classical.choose h', Classical.choose (Classical.choose_spec h'))
  else (r, advDefault k)

theorem choice_safe {k : ℕ} {c : Cfg u F k} {r : Fin k} (h : Safe c r) :
    (choice c r).1 = r ∧
      ¬ Gathered (Common.step (Sys u F k) (Alg u F k) {(choice c r).1} (choice c r).2 c) := by
  have he : choice c r = (r, Classical.choose h) := by unfold choice; simp [h]
  rw [he]
  exact ⟨rfl, Classical.choose_spec h⟩

theorem choice_pre {k : ℕ} {c : Cfg u F k} {r : Fin k} (h : ¬ Safe c r) (h' : Pre c r) :
    ¬ Gathered (Common.step (Sys u F k) (Alg u F k) {(choice c r).1} (choice c r).2 c) ∧
      Safe (Common.step (Sys u F k) (Alg u F k) {(choice c r).1} (choice c r).2 c) r := by
  have he : choice c r =
      (Classical.choose h', Classical.choose (Classical.choose_spec h')) := by
    unfold choice; simp [h, h']
  rw [he]
  exact Classical.choose_spec (Classical.choose_spec h')

/-- **A1 (contrapositive)**: an activation of `r` is safe as soon as two other robots are at
two different points (they do not move). -/
theorem safe_of_two {k : ℕ} (c : Cfg u F k) {r i j : Fin k} (hi : i ≠ r) (hj : j ≠ r)
    (hne : pos u F c i ≠ pos u F c j) : Safe c r :=
  ⟨advDefault k, fun hg => hne (by
    have h := hg i j
    rwa [step_inactive_pos u F hi, step_inactive_pos u F hj] at h)⟩

/-- **A1**: an unsafe activation of `r` is one in which all the other robots are at one point. -/
theorem others_eq_of_not_safe {k : ℕ} {c : Cfg u F k} {r : Fin k} (h : ¬ Safe c r)
    {i j : Fin k} (hi : i ≠ r) (hj : j ≠ r) : pos u F c i = pos u F c j := by
  by_contra hne
  exact h (safe_of_two c hi hj hne)

/-- **A3 (pre-emption), in the local-aware model**: with three robots, if the tower robots of
every two-point configuration can be made to move, every unsafe activation can be pre-empted. -/
theorem pre_of_not_safe (hc : u.c = 1)
    (hB : ∀ p q : P, p ≠ q → ¬ FrozenAt u F p q)
    {c : Cfg u F 3} (hng : ¬ Gathered c) {r : Fin 3} (hns : ¬ Safe c r) : Pre c r := by
  have key : ∀ r : Fin 3, ∃ y z : Fin 3, y ≠ r ∧ z ≠ r ∧ y ≠ z ∧
      ∀ j, j = r ∨ j = y ∨ j = z := by decide
  obtain ⟨y, z, hyr, hzr, hyz, hall⟩ := key r
  have hyzq : pos u F c z = pos u F c y := others_eq_of_not_safe hns hzr hyr
  set q := pos u F c y with hq
  set p := pos u F c r with hp
  have hpq : p ≠ q := by
    intro h
    apply hng
    have hj : ∀ j, pos u F c j = q := by
      intro j
      rcases hall j with rfl | rfl | rfl
      · exact h
      · rfl
      · exact hyzq
    intro i j
    rw [hj i, hj j]
  -- the tower robot `y` can be made to leave `q`
  have hnf := hB p q hpq
  simp only [FrozenAt, not_forall] at hnf
  obtain ⟨G, hG⟩ := hnf
  let A : PlaneAdv 3 := ⟨fun _ => G, fun _ => 1⟩
  have hcol : ∀ j, (pc u F c j).2 = col0 u := fun j => light_eq hc _
  have h2 : ∀ j, (pc u F c j).1 = p ∨ (pc u F c j).1 = q := by
    intro j
    rw [pc_fst]
    rcases hall j with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr hyzq
  have hy' : pos u F (Common.step (Sys u F 3) (Alg u F 3) {y} A c) y ≠ q := by
    rw [step_active_reach u F y A rfl,
      actualView_tower _ _ _ y hpq hcol h2 rfl ⟨z, hyz.symm, hyzq⟩ ⟨r, rfl⟩]
    exact hG
  have hz' : pos u F (Common.step (Sys u F 3) (Alg u F 3) {y} A c) z = q := by
    rw [step_inactive_pos u F hyz.symm, hyzq]
  have hne : pos u F (Common.step (Sys u F 3) (Alg u F 3) {y} A c) y ≠
      pos u F (Common.step (Sys u F 3) (Alg u F 3) {y} A c) z := by
    rw [hz']; exact hy'
  exact ⟨y, A, fun hg => hne (hg y z), safe_of_two _ hyr hzr hne⟩

/-- The robot that is due in round `t`: robot `⌊t/2⌋ mod 3`. -/
def due3 (t : ℕ) : Fin 3 := ⟨(t / 2) % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The configurations of the run of the adversary (A4). -/
noncomputable def confB (c₀ : Cfg u F 3) : ℕ → Cfg u F 3
  | 0 => c₀
  | t + 1 => Common.step (Sys u F 3) (Alg u F 3) {(choice (confB c₀ t) (due3 t)).1}
      (choice (confB c₀ t) (due3 t)).2 (confB c₀ t)

/-- **A4 (no configuration of the run is gathered).** -/
theorem confB_not_gathered (hc : u.c = 1) (hB : ∀ p q : P, p ≠ q → ¬ FrozenAt u F p q)
    (c₀ : Cfg u F 3) (h0 : ¬ Gathered c₀) (t : ℕ) : ¬ Gathered (confB c₀ t) := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    show ¬ Gathered (Common.step (Sys u F 3) (Alg u F 3) {(choice (confB c₀ t) (due3 t)).1}
      (choice (confB c₀ t) (due3 t)).2 (confB c₀ t))
    by_cases hs : Safe (confB c₀ t) (due3 t)
    · exact (choice_safe hs).2
    · exact (choice_pre hs (pre_of_not_safe hc hB ih hs)).1

/-- **A4 (fairness)**: the robot `i` is activated in round `2m` or `2m + 1`, where
`m = 3T + i`. -/
theorem confB_fair (hc : u.c = 1) (hB : ∀ p q : P, p ≠ q → ¬ FrozenAt u F p q)
    (c₀ : Cfg u F 3) (h0 : ¬ Gathered c₀) (i : Fin 3) (T : ℕ) :
    ∃ t ≥ T, (choice (confB c₀ t) (due3 t)).1 = i := by
  set m := 3 * T + i.val
  have hd0 : due3 (2 * m) = i := by
    apply Fin.ext; simp only [due3]; have := i.isLt; omega
  have hd1 : due3 (2 * m + 1) = i := by
    apply Fin.ext; simp only [due3]; have := i.isLt; omega
  by_cases hs : Safe (confB c₀ (2 * m)) i
  · refine ⟨2 * m, by omega, ?_⟩
    rw [hd0]
    exact (choice_safe hs).1
  · have hpre := choice_pre hs (pre_of_not_safe hc hB (confB_not_gathered hc hB c₀ h0 _) hs)
    refine ⟨2 * m + 1, by omega, ?_⟩
    rw [hd1]
    have hs' : Safe (confB c₀ (2 * m + 1)) i := by
      show Safe (Common.step (Sys u F 3) (Alg u F 3) {(choice (confB c₀ (2 * m)) (due3 (2 * m))).1}
        (choice (confB c₀ (2 * m)) (due3 (2 * m))).2 (confB c₀ (2 * m))) i
      rw [hd0]
      exact hpre.2
    exact (choice_safe hs').1

end EscapeRun

/-! ## The two counterexample worlds and their runs -/

section Worlds

/-- The start of the escape run: robot `0` at `p`, robots `1, 2` at `q`. -/
noncomputable def startB (p q : P) : Config 3 := fun i => if (i : ℕ) = 0 then p else q

/-- A world of the model with the start `s`, the empty pattern, and colour code `0`. -/
noncomputable def worldOf {k : ℕ} (hk : 3 ≤ k) (s : Config k) : model_fcom_sequential.World :=
  ⟨⟨⟨k, ⟨s, 0⟩⟩, fun _ => 0⟩, ⟨hk, trivial, trivial⟩⟩

variable (u : model_fcom_sequential.Algo)

/-- The run's frames are allowed: the variant has no agreement on frames. -/
theorem frames_ok {k : ℕ} (e : PlaneRun axes_fcom_sequential ((u.1.run k).at 0)) :
    (parts_fcom_sequential.readings axes_fcom_sequential goal_fcom_sequential).frames _ _ e := by
  intro t i
  simp [axes_fcom_sequential, parts_fcom_sequential,
    MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning, Common.Plane.noAgreement]

/-- **Case A**: if the tower robots are frozen at some `(p, q)`, the four-robot instance with two
robots on each point is not solved: nobody ever moves. -/
theorem not_solves_A (hc : u.1.c = 1) {p q : P} (hpq : p ≠ q) (hfz : FrozenAt u.1 0 p q) :
    ¬ model_fcom_sequential.Solves u (worldOf (by norm_num) (startA p q)) := by
  intro hs
  let w := worldOf (k := 4) (by norm_num) (startA p q)
  let c₀ : Cfg u.1 0 4 :=
    PlaneArbitraryLights.initialConf axes_fcom_sequential ((u.1.run 4).at 0) w.1 rfl
  let e : PlaneRun axes_fcom_sequential ((u.1.run 4).at 0) :=
    ⟨confA c₀, fun t => {actA t}, fun _ => advDefault 4⟩
  have hseq : IsSequential e.sched := by
    refine ⟨fun t => ⟨actA t, rfl⟩, fun i t => ⟨4 * t + i.val, by omega, ?_⟩⟩
    show i ∈ ({actA (4 * t + i.val)} : Set (Fin 4))
    rw [Set.mem_singleton_iff]
    apply Fin.ext
    simp only [actA]
    have := i.isLt
    omega
  have hnf : NoFaults e := fun t i => rfl
  have hadm : MobilityMatters.Assemble.PlaneArbitraryLights.Compose.Admitted axes_fcom_sequential
      (parts_fcom_sequential.readings axes_fcom_sequential goal_fcom_sequential) (u.1.run 4) w.1 rfl e :=
    ⟨rfl, hseq, frames_ok u e, (Compose.Parts.none_holdsRun parts_fcom_sequential e rfl).2 hnf⟩
  have hgoal : (parts_fcom_sequential.readings axes_fcom_sequential goal_fcom_sequential).goalRun
      _ _ e 0 := hs e hadm
  rw [Compose.Parts.holdsRun_all (X := parts_fcom_sequential) e _ rfl rfl (fun _ => Iff.rfl)] at hgoal
  obtain ⟨T, x, hx⟩ := hgoal
  have h0 : ∀ i, pos u.1 0 c₀ i = startA p q i := fun i => rfl
  have hq := confA_pos hc hpq hfz c₀ h0 T 0
  have hp := confA_pos hc hpq hfz c₀ h0 T 2
  have e0 : pos u.1 0 (confA c₀ T) 0 = x := hx T le_rfl 0
  have e2 : pos u.1 0 (confA c₀ T) 2 = x := hx T le_rfl 2
  simp only [startA] at hq hp
  norm_num at hq hp
  exact hpq (hp.symm.trans (e2.trans (e0.symm.trans hq)))

/-- **Case B**: if no tower robot is frozen, the three-robot instance with one robot at `p` and
two at `q` is not solved: the adversary's fair sequential run is never gathered. -/
theorem not_solves_B (hc : u.1.c = 1) (hB : ∀ p q : P, p ≠ q → ¬ FrozenAt u.1 0 p q)
    {p q : P} (hpq : p ≠ q) :
    ¬ model_fcom_sequential.Solves u (worldOf (le_refl 3) (startB p q)) := by
  intro hs
  let w := worldOf (k := 3) (le_refl 3) (startB p q)
  let c₀ : Cfg u.1 0 3 :=
    PlaneArbitraryLights.initialConf axes_fcom_sequential ((u.1.run 3).at 0) w.1 rfl
  have h0 : ¬ Gathered c₀ := by
    intro hg
    have h := hg 0 1
    simp only [pos, c₀, PlaneArbitraryLights.initialConf] at h
    exact hpq h
  let e : PlaneRun axes_fcom_sequential ((u.1.run 3).at 0) :=
    ⟨confB c₀, fun t => {(choice (confB c₀ t) (due3 t)).1},
      fun t => (choice (confB c₀ t) (due3 t)).2⟩
  have hseq : IsSequential e.sched := by
    refine ⟨fun t => ⟨_, rfl⟩, fun i T => ?_⟩
    obtain ⟨t, ht, hi⟩ := confB_fair hc hB c₀ h0 i T
    exact ⟨t, ht, by show i ∈ ({(choice (confB c₀ t) (due3 t)).1} : Set (Fin 3)); rw [hi]; rfl⟩
  have hnf : NoFaults e := fun t i => rfl
  have hadm : MobilityMatters.Assemble.PlaneArbitraryLights.Compose.Admitted axes_fcom_sequential
      (parts_fcom_sequential.readings axes_fcom_sequential goal_fcom_sequential) (u.1.run 3) w.1 rfl e :=
    ⟨rfl, hseq, frames_ok u e, (Compose.Parts.none_holdsRun parts_fcom_sequential e rfl).2 hnf⟩
  have hgoal : (parts_fcom_sequential.readings axes_fcom_sequential goal_fcom_sequential).goalRun
      _ _ e 0 := hs e hadm
  rw [Compose.Parts.holdsRun_all (X := parts_fcom_sequential) e _ rfl rfl (fun _ => Iff.rfl)] at hgoal
  obtain ⟨T, x, hx⟩ := hgoal
  exact confB_not_gathered hc hB c₀ h0 T
    (fun i j => (hx T le_rfl i).trans (hx T le_rfl j).symm)

/-- **One colour does not suffice**: every program of the model with at most one colour fails on
some admitted instance (a team of three or of four robots, depending on the program). -/
theorem exists_not_solves (hc : u.1.c ≤ 1) :
    ∃ w, ¬ model_fcom_sequential.Solves u w := by
  have hpos : 0 < u.1.c := Nat.zero_lt_of_lt (col0 u.1).isLt
  have hc1 : u.1.c = 1 := by omega
  by_cases hA : ∃ p q : P, p ≠ q ∧ FrozenAt u.1 0 p q
  · obtain ⟨p, q, hpq, hfz⟩ := hA
    exact ⟨_, not_solves_A u hc1 hpq hfz⟩
  · have hB : ∀ p q : P, p ≠ q → ¬ FrozenAt u.1 0 p q :=
      fun p q hpq hfz => hA ⟨p, q, hpq, hfz⟩
    obtain ⟨p, q, hpq⟩ := exists_pair_ne P
    exact ⟨_, not_solves_B u hc1 hB hpq⟩

end Worlds

/-! ## The rows -/

/-- The colours of a program of the model are its palette. -/
theorem coloursAt_eq (u : model_fcom_sequential.Algo) (w : model_fcom_sequential.World) :
    model_fcom_sequential.coloursAt u w = u.1.c := by
  show (if axes_fcom_sequential.memory = .oblivious then 0 else u.1.c) = u.1.c
  exact ite_eq_right_of_eq_false _ _ (eq_false (by decide))

/-- Every world of the model is covered by every program (class `finite`, no precondition). -/
theorem covers (u : model_fcom_sequential.Algo) (C : ℕ) (w : model_fcom_sequential.World) :
    Covers model_fcom_sequential .finite C u w ∧ True :=
  ⟨⟨trivial, trivial⟩, trivial⟩

/-- **Row 70: [Terai2023Gathering], one colour does not suffice** under the sequential scheduler,
in the generated (local-aware) model: no uniform one-colour program solves every admitted
instance. -/
theorem obligation_lb_Terai2023Gathering_fcom_sequential_0_discharged :
    Claims.gathering.obligation_lb_Terai2023Gathering_fcom_sequential_0 model_fcom_sequential
      model_fcom_sequential_assumptions := by
  rintro ⟨u, C, ⟨w₀, hw₀⟩, hcol, -, -, hall⟩
  have hc : u.1.c ≤ 1 := by
    have h : model_fcom_sequential.coloursAt u w₀ ≤ 1 := hcol w₀ hw₀
    rwa [coloursAt_eq] at h
  obtain ⟨w, hw⟩ := exists_not_solves u hc
  exact hw (hall w (covers u C w))

/-- **Non-vacuity of row 70** (the strong witness): a program of the model meets the goal on a
covered instance of the class (Algorithm 7 of [Terai2023Gathering], two colours). -/
theorem row70_met : QuestionOnT.Met model_fcom_sequential (fun _ => True) .finite :=
  ⟨FcomSequentialTwo.algorithmU, 0, FcomSequentialTwo.w₀, (covers _ 0 _).1, trivial,
    FcomSequentialTwo.algorithmU_solves _⟩

/-- A one-colour program of the model (it never moves). -/
noncomputable def idleU : model_fcom_sequential.Algo :=
  ⟨{ c := 1
     init := fun _ => false
     initLight := (0 : Fin 1)
     compute := fun _ _ => ((fun _ => false : ℕ → Bool), (0 : Fin 1), (0 : P)) },
    Compose.Parts.uniform_admissible parts_fcom_sequential axes_fcom_sequential goal_fcom_sequential
      rfl _⟩

/-- **The smaller values exist**: a one-colour program covers an instance of the class, so row 70
is not vacuous on the colour side either. -/
theorem row70_small :
    ∃ (u : model_fcom_sequential.Algo) (w : model_fcom_sequential.World),
      Covers model_fcom_sequential .finite 0 u w ∧ model_fcom_sequential.coloursAt u w = 1 :=
  ⟨idleU, FcomSequentialTwo.w₀, (covers _ 0 _).1, by rw [coloursAt_eq]; rfl⟩

/-- **Row 71: exactly two colours** for gathering under the sequential scheduler: Algorithm 7
(row 69, `FcomSequentialTwo`) and row 70. -/
theorem obligation_optimal_colours_fcom_sequential_discharged :
    Claims.gathering.obligation_optimal_colours_fcom_sequential model_fcom_sequential
      model_fcom_sequential_assumptions := by
  refine ⟨FcomSequentialTwo.obligation_Terai2023Gathering_fcom_sequential_0_discharged,
    fun u C ⟨w₀, hw₀⟩ hall => ⟨w₀, hw₀, ?_⟩⟩
  rw [coloursAt_eq]
  by_contra hlt
  obtain ⟨w, hw⟩ := exists_not_solves u (by omega)
  exact hw (hall w (covers u C w).1)

end MobilityMatters.Survey.Gathering.FcomSequentialOneLower
