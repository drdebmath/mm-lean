module

public import MobilityMatters.Survey.ExplorationLuminous.Models.GridAsyncStop

@[expose] public section

/-!
# Two robots cannot explore a grid with `φ = 1` under SSYNC ([Nagahama2022Grid] Theorem 1)

[Nagahama2022Grid] Theorem 1 (journal p. 79-80): "In case of φ = 1 and k = 2, no algorithm solves
the terminating exploration of grids in the SSYNC model.  This holds regardless of the number of
colors and a common chirality."  Stated over the parts of the generated model
`model_grid_async_stop` (scheduler `Async.meaning` = fair SSYNC rounds, chirality none,
`φ = 1`, towers, no faults, designated start).  Used by `Rows/GridAsyncStop.lean` (hub task 767)
for the row `obligation_lb_Nagahama2022Grid_grid_async_stop_0`.

| Source | Lean name | Status |
|---|---|---|
| [Nagahama2022Grid] Theorem 1, p. 79-80 (two robots, `φ = 1`, SSYNC, any colours) | `not_task_two` | PROVED (hub task 1017) |

**The proof (hub task 1017).**  The grid is `11 × 25` (`gridT`); the paper's `m, n ≥ 9` is
the paper's choice, any grid on which the adversary wins proves the existential statement.
The schedule activates one robot per round, alternately (`mover`): a fair SSYNC schedule, hence
an `Async.meaning` run (`AsyncRun.of_fair`).  The adversary keeps for every robot a *partner*
node (`run`, `upd`) and chooses the frames (`frm`):

* a robot on a complete node (all four neighbours exist, `Cpl`) that is alone in its view or
  shares its node with the other robot has the same view in every frame (`view_inv`); when it
  steps, the adversary turns its frame so that it lands on its partner (`engine_step`);
* in every other case the frame is the identity, and the robot does what it does.

Partners: the node the robot came from (bounce), except when the robots meet (both partners
become the pair of nodes they occupy) and when an adjacent pair separates (both partners point
away from each other, `away`).  The invariant `Inv` says that every robot and partner is *good*
(within 4 of a side, or within 3 of a start node), and that whenever a node of one robot's
pair is within distance 1 of a node of the other's, both are *low* (within 2 of a side, or
within 1 of a start node).  So the robots meet only near a side or near the start, and no robot
ever stands on a node at distance `≥ 5` from every side and `≥ 4` from both start nodes; the grid
`11 × 25` has such a node (`exists_far`).  This is the source's argument (free robots bounce,
a close pair stays on its two nodes until one leaves, and then both bounce), with the source's
end-node case (Case 1-2) made precise by the "low" clause.  Teams of `0` and `1` robot are
covered by the same run (the other robot of a single robot is itself, `oth`).  The
admissibility hypothesis `hadm` of the stub is not used: the bound holds for any number of
colours and states (the source: "regardless of the number of colors").

The helpers below repeat a few small lemmas of `GridOneRobotCore.lean` (frames, moves) in this
namespace, because importing that file would put this file's import closure above 60.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridTwoRobotsAsync

open MobilityMatters.Assemble.GraphRobots MobilityMatters.Assemble.GridEgo

/-! ## A. Nodes, distances, sides -/

/-- The identity frame. -/
def idF : GFrame := ⟨0, false⟩

theorem idF_fwd (v : ℤ × ℤ) : idF.fwd v = v := by simp [idF, GFrame.fwd]

theorem mNorm_bwd (f : GFrame) (v : ℤ × ℤ) : mNorm (f.bwd v) = mNorm v := by
  rw [← GFrame.mNorm_fwd f (f.bwd v), GFrame.fwd_bwd]

/-- The distance of two nodes. -/
def dst {a b : ℕ} (x y : Fin a × Fin b) : ℕ := mNorm (gAx y - gAx x)

theorem dst_eq {a b : ℕ} (x y : Fin a × Fin b) :
    dst x y = (((y.1.val : ℤ) - x.1.val).natAbs + ((y.2.val : ℤ) - x.2.val).natAbs) := rfl

theorem dst_comm {a b : ℕ} (x y : Fin a × Fin b) : dst x y = dst y x := by
  rw [dst_eq, dst_eq]; omega

theorem dst_tri {a b : ℕ} (x y z : Fin a × Fin b) : dst x z ≤ dst x y + dst y z := by
  rw [dst_eq, dst_eq, dst_eq]; omega

theorem dst_self {a b : ℕ} (x : Fin a × Fin b) : dst x x = 0 := by
  rw [dst_eq]; omega

theorem eq_of_dst {a b : ℕ} {x y : Fin a × Fin b} (h : dst x y = 0) : x = y := by
  rw [dst_eq] at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Three nodes are never pairwise adjacent (the grid is bipartite). -/
theorem no_triangle {a b : ℕ} (x y z : Fin a × Fin b) (h1 : dst x y = 1) (h2 : dst x z = 1) :
    dst y z ≠ 1 := by
  rw [dst_eq] at h1 h2 ⊢; omega

/-- The node lies within `n` of a side of the grid. -/
def Near {a b : ℕ} (n : ℕ) (x : Fin a × Fin b) : Prop :=
  x.1.val ≤ n ∨ x.2.val ≤ n ∨ a ≤ x.1.val + n + 1 ∨ b ≤ x.2.val + n + 1

/-- A node is **complete**: its four neighbours are nodes. -/
def Cpl {a b : ℕ} (x : Fin a × Fin b) : Prop := ¬ Near 0 x

theorem near_mono {a b : ℕ} {n d : ℕ} {x y : Fin a × Fin b} (h : Near n x) (hd : dst x y ≤ d) :
    Near (n + d) y := by
  have := x.1.isLt; have := x.2.isLt; have := y.1.isLt; have := y.2.isLt
  unfold Near at *; rw [dst_eq] at hd; omega

/-! ## B. Neighbours -/

/-- The node at the displacement `d`, when it is a node (else the node itself). -/
def nb {a b : ℕ} (x : Fin a × Fin b) (d : ℤ × ℤ) : Fin a × Fin b :=
  if h : 0 ≤ (x.1.val : ℤ) + d.1 ∧ (x.1.val : ℤ) + d.1 < a ∧ 0 ≤ (x.2.val : ℤ) + d.2 ∧
      (x.2.val : ℤ) + d.2 < b then
    (⟨((x.1.val : ℤ) + d.1).toNat, by omega⟩, ⟨((x.2.val : ℤ) + d.2).toNat, by omega⟩)
  else x

theorem nb_cases {a b : ℕ} (x : Fin a × Fin b) (d : ℤ × ℤ) :
    (((nb x d).1.val : ℤ) = x.1.val + d.1 ∧ ((nb x d).2.val : ℤ) = x.2.val + d.2) ∨
      ((nb x d).1.val = x.1.val ∧ (nb x d).2.val = x.2.val) := by
  unfold nb
  split_ifs with h
  · left; dsimp only; omega
  · right; exact ⟨rfl, rfl⟩

theorem nb_cpl {a b : ℕ} (x : Fin a × Fin b) (d : ℤ × ℤ) (hc : Cpl x) (hd : mNorm d ≤ 1) :
    ((nb x d).1.val : ℤ) = x.1.val + d.1 ∧ ((nb x d).2.val : ℤ) = x.2.val + d.2 := by
  have := x.1.isLt; have := x.2.isLt
  unfold Cpl Near at hc
  unfold mNorm at hd
  unfold nb
  rw [dite_eq_left (by omega)]
  dsimp only; omega

theorem gAx_nb_sub {a b : ℕ} (x : Fin a × Fin b) (d : ℤ × ℤ) (hc : Cpl x) (hd : mNorm d ≤ 1) :
    gAx (nb x d) - gAx x = d := by
  obtain ⟨h1, h2⟩ := nb_cpl x d hc hd
  refine Prod.ext ?_ ?_
  · show ((nb x d).1.val : ℤ) - x.1.val = d.1; omega
  · show ((nb x d).2.val : ℤ) - x.2.val = d.2; omega

theorem nb_near {a b : ℕ} (x : Fin a × Fin b) (d : ℤ × ℤ) (hd : mNorm d = 1) :
    dst x (nb x d) ≤ 1 := by
  unfold mNorm at hd
  rcases nb_cases x d with h | h <;> rw [dst_eq] <;> omega

theorem nb_spec {a b : ℕ} (x : Fin a × Fin b) (d : ℤ × ℤ) (hd : mNorm d = 1) :
    dst x (nb x d) = 1 ∨ (nb x d = x ∧ ¬ Cpl x) := by
  by_cases hc : Cpl x
  · left
    have h := nb_cpl x d hc hd.le
    unfold mNorm at hd
    rw [dst_eq]; omega
  · rcases nb_cases x d with h | h
    · left; unfold mNorm at hd; rw [dst_eq]; omega
    · right; exact ⟨Prod.ext (Fin.ext h.1) (Fin.ext h.2), hc⟩

/-- The unit step away from `y`, seen from `u`. -/
def awayD {a b : ℕ} (u y : Fin a × Fin b) : ℤ × ℤ :=
  if u.1.val < y.1.val then (-1, 0) else if y.1.val < u.1.val then (1, 0)
  else if u.2.val < y.2.val then (0, -1) else (0, 1)

theorem awayD_spec {a b : ℕ} (u y : Fin a × Fin b) :
    ((awayD u y).1 = -1 ∧ (awayD u y).2 = 0 ∧ u.1.val < y.1.val) ∨
      ((awayD u y).1 = 1 ∧ (awayD u y).2 = 0 ∧ y.1.val < u.1.val) ∨
      ((awayD u y).1 = 0 ∧ (awayD u y).2 = -1 ∧ u.1.val = y.1.val ∧ u.2.val < y.2.val) ∨
      ((awayD u y).1 = 0 ∧ (awayD u y).2 = 1 ∧ u.1.val = y.1.val ∧ y.2.val ≤ u.2.val) := by
  unfold awayD
  split_ifs <;> dsimp only <;> omega

theorem awayD_unit {a b : ℕ} (u y : Fin a × Fin b) : mNorm (awayD u y) = 1 := by
  unfold awayD
  split_ifs <;> decide

/-- The neighbour of `u` away from `y`. -/
def away {a b : ℕ} (u y : Fin a × Fin b) : Fin a × Fin b := nb u (awayD u y)

/-- **Partners pointing away**: at distance `2`, the pairs `{u, away u y}` and
`{y, away y u}` are at distance at least `2`. -/
theorem away_far {a b : ℕ} (u y : Fin a × Fin b) (h : dst u y = 2) (u' v' : Fin a × Fin b)
    (hu : u' = u ∨ u' = away u y) (hv : v' = y ∨ v' = away y u) : 2 ≤ dst u' v' := by
  have hd := awayD_spec u y
  have he := awayD_spec y u
  have n1 := nb_cases u (awayD u y)
  have n2 := nb_cases y (awayD y u)
  rw [dst_eq] at h
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rw [dst_eq] <;>
    (try simp only [away]) <;> omega

/-! ## C. Frames, views, moves -/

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

theorem frameFor_fwd (v δ : ℤ × ℤ) (hv : mNorm v = 1) (hδ : mNorm δ = 1) :
    (frameFor v δ).fwd v = δ := by
  have h := exists_rot v δ hv hδ
  unfold frameFor
  rw [dite_eq_left h]
  simpa [GFrame.fwd] using Classical.choose_spec h

theorem HopView.ext' {V C : Type*} {v w : MobilityMatters.Graphs.HopView V C}
    (h1 : v.visible = w.visible) (h2 : v.colours = w.colours) (h3 : v.origin = w.origin) :
    v = w := by
  cases v; cases w; simp_all

theorem visible_cpl {a b k : ℕ} {C : Type*} (adv : Fin k → GFrame)
    (c : Fin k → (Fin a × Fin b) × C) (i : Fin k) (hc : Cpl (c i).1) :
    (egoView a b 1 adv c i).visible = {δ | mNorm δ ≤ 1} := by
  ext δ
  simp only [egoView, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩; rwa [GFrame.mNorm_fwd]
  · intro h
    have hb : mNorm ((adv i).bwd δ) ≤ 1 := by rwa [mNorm_bwd]
    refine ⟨nb (c i).1 ((adv i).bwd δ), ?_, ?_⟩ <;> rw [gAx_nb_sub _ _ hc hb]
    · exact hb
    · exact GFrame.fwd_bwd _ _

/-- **The view of a robot on a complete node that sees no other robot except on its own node
does not depend on its frame.** -/
theorem view_inv {a b k : ℕ} {C : Type*} (adv : Fin k → GFrame)
    (c : Fin k → (Fin a × Fin b) × C) (i : Fin k) (hc : Cpl (c i).1)
    (hj : ∀ j, (c j).1 = (c i).1 ∨ 2 ≤ dst (c i).1 (c j).1) :
    egoView a b 1 adv c i = egoView a b 1 (fun _ => idF) c i := by
  refine HopView.ext' ((visible_cpl adv c i hc).trans (visible_cpl _ c i hc).symm) ?_ rfl
  funext δ
  simp only [egoView]
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hj j with h | h
  · rw [h, sub_self, GFrame.fwd_zero, idF_fwd]
  · have : ¬ mNorm (gAx (c j).1 - gAx (c i).1) ≤ 1 := by
      have : 2 ≤ mNorm (gAx (c j).1 - gAx (c i).1) := h
      omega
    simp [this]

theorem move_cases {a b k : ℕ} {C : Type*} (adv : Fin k → GFrame)
    (c : Fin k → (Fin a × Fin b) × C) (i : Fin k) (act : MobilityMatters.Graphs.RobotAct (ℤ × ℤ)) :
    (egoSystem a b 1 C k).move adv c i act = (c i).1 ∨
      dst (c i).1 ((egoSystem a b 1 C k).move adv c i act) = 1 := by
  cases act with
  | stay => left; rfl
  | step δ =>
    show (if h : _ then Classical.choose h else (c i).1) = _ ∨ dst _ (if h : _ then _ else _) = 1
    split_ifs with h
    · right; exact (Classical.choose_spec h).1
    · left; rfl

theorem move_unit {a b k : ℕ} {C : Type*} (adv : Fin k → GFrame)
    (c : Fin k → (Fin a × Fin b) × C) (i : Fin k) (act : MobilityMatters.Graphs.RobotAct (ℤ × ℤ))
    (h : (egoSystem a b 1 C k).move adv c i act ≠ (c i).1) :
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

theorem move_target {a b k : ℕ} {C : Type*} (adv : Fin k → GFrame)
    (c : Fin k → (Fin a × Fin b) × C) (i : Fin k)
    (δ : ℤ × ℤ) (q : Fin a × Fin b) (hq : dst (c i).1 q = 1)
    (hδ : (adv i).fwd (gAx q - gAx (c i).1) = δ) :
    (egoSystem a b 1 C k).move adv c i (.step δ) = q := by
  have h : ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (c i).1) = 1 ∧
      (adv i).fwd (gAx w - gAx (c i).1) = δ := ⟨q, hq, hδ⟩
  show (if h : _ then Classical.choose h else (c i).1) = _
  rw [dite_eq_left h]
  have h2 := (Classical.choose_spec h).2.trans hδ.symm
  have := GFrame.fwd_injective _ h2
  exact gAx_injective a b (sub_left_injective this)

/-! ## D. The team, the schedule -/

/-- The other robot (the robot itself in a team of one). -/
def oth {k : ℕ} (i : Fin k) : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by have := i.isLt; omega)⟩

theorem two_cases {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (i j : Fin k) : j = i ∨ j = oth i := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  have : k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl <;> simp only [oth, Fin.mk.injEq] <;> omega

theorem oth_oth {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (i : Fin k) : oth (oth i) = i := by
  obtain ⟨i, hi⟩ := i
  have : k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl <;> simp only [oth, Fin.mk.injEq] <;> omega

/-- The robot activated in round `t`: one robot per round, in turn. -/
def mover {k : ℕ} (hk : 1 ≤ k) (t : ℕ) : Fin k := ⟨t % k, Nat.mod_lt _ (by omega)⟩

/-! ## E. The invariant -/

/-- A robot may stand on `x` without harm: near a side or near a start node. -/
def Good {a b k : ℕ} (s : Fin k → Fin a × Fin b) (x : Fin a × Fin b) : Prop :=
  Near 4 x ∨ ∃ j, dst (s j) x ≤ 3

/-- The robots may meet at `x`: closer to a side or to a start node. -/
def Low {a b k : ℕ} (s : Fin k → Fin a × Fin b) (x : Fin a × Fin b) : Prop :=
  Near 2 x ∨ ∃ j, dst (s j) x ≤ 1

theorem good_of_low {a b k : ℕ} {s : Fin k → Fin a × Fin b} {x y : Fin a × Fin b}
    (h : Low s x) (hd : dst x y ≤ 2) : Good s y := by
  rcases h with h | ⟨j, hj⟩
  · exact Or.inl (near_mono h hd)
  · exact Or.inr ⟨j, by have := dst_tri (s j) x y; omega⟩

theorem low_of_near {a b k : ℕ} {s : Fin k → Fin a × Fin b} {x : Fin a × Fin b}
    (h : Near 2 x) : Low s x := Or.inl h

/-- **The invariant of the adversary's run**: positions `x`, partners `π`, start nodes `s`. -/
structure Inv {a b k : ℕ} (s x π : Fin k → Fin a × Fin b) : Prop where
  good : ∀ i, Good s (x i) ∧ Good s (π i)
  pair : ∀ i, dst (x i) (π i) = 1 ∨ (π i = x i ∧ ¬ Cpl (x i))
  low : ∀ i u v, (u = x i ∨ u = π i) → (v = x (oth i) ∨ v = π (oth i)) → dst u v ≤ 1 →
    Low s u ∧ Low s v

/-- The robot can be steered: on a complete node, and alone or on the other robot's node. -/
def Ctrl {a b k : ℕ} (x : Fin k → Fin a × Fin b) (i : Fin k) : Prop :=
  Cpl (x i) ∧ (x (oth i) = x i ∨ 2 ≤ dst (x i) (x (oth i)))

/-- **The new partners** after the robot `m` moved from the positions `x` to `x'`. -/
def upd {a b k : ℕ} (x x' π : Fin k → Fin a × Fin b) (m : Fin k) : Fin k → Fin a × Fin b :=
  if x' m = x m then π
  else if x' m = x (oth m) then Function.update (Function.update π (oth m) (x m)) m (x m)
  else if dst (x' m) (x (oth m)) = 1 then
    Function.update (Function.update π (oth m) (x' m)) m (x (oth m))
  else if dst (x m) (x (oth m)) ≤ 1 then
    Function.update (Function.update π (oth m) (away (x (oth m)) (x' m))) m
      (away (x' m) (x (oth m)))
  else Function.update π m (x m)

theorem inv_of_two {a b k : ℕ} {s : Fin k → Fin a × Fin b} (A B : Fin a × Fin b)
    (hA : Low s A) (hB : Low s B) (hAB : dst A B = 1) (x π : Fin k → Fin a × Fin b)
    (hx : ∀ i, (x i = A ∧ π i = B) ∨ (x i = B ∧ π i = A)) : Inv s x π := by
  have hBA : dst B A = 1 := by rw [dst_comm]; exact hAB
  have hm : ∀ u, (u = A ∨ u = B) → Low s u := by
    rintro u (rfl | rfl) <;> assumption
  have hmem : ∀ i u, (u = x i ∨ u = π i) → (u = A ∨ u = B) := by
    intro i u hu
    rcases hx i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hu with rfl | rfl <;> simp [h1, h2]
  refine ⟨fun i => ⟨?_, ?_⟩, fun i => ?_, fun i u v hu hv _ => ⟨hm u (hmem i u hu),
    hm v (hmem _ v hv)⟩⟩
  · exact good_of_low (hm _ (hmem i _ (Or.inl rfl))) (by rw [dst_self]; omega)
  · exact good_of_low (hm _ (hmem i _ (Or.inr rfl))) (by rw [dst_self]; omega)
  · rcases hx i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> left <;> assumption

/-- **The invariant is kept by one round**, whatever the moving robot `m` does, provided the
robots that do not move stay, the robot `m` stays or moves to a neighbour, and a steerable robot
that moves goes to its partner. -/
theorem inv_step {a b k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (s x x' π : Fin k → Fin a × Fin b)
    (m : Fin k) (hI : Inv s x π) (hother : ∀ j, j ≠ m → x' j = x j)
    (hmove : x' m = x m ∨ dst (x m) (x' m) = 1)
    (hctrl : Ctrl x m → x' m ≠ x m → x' m = π m) :
    Inv s x' (upd x x' π m) := by
  obtain ⟨hG, hP, hL⟩ := hI
  have hcases : ∀ j, j = m ∨ j = oth m := fun j => two_cases hk1 hk2 m j
  have hoo : oth (oth m) = m := oth_oth hk1 hk2 m
  unfold upd
  by_cases h0 : x' m = x m
  · rw [ite_eq_left h0]
    have hx : x' = x := funext fun j => by
      rcases eq_or_ne j m with rfl | hj
      · exact h0
      · exact hother j hj
    rw [hx]; exact ⟨hG, hP, hL⟩
  rw [ite_eq_right h0]
  have hadj : dst (x m) (x' m) = 1 := hmove.resolve_left h0
  by_cases h1 : x' m = x (oth m)
  · -- the robots meet on a node
    rw [ite_eq_left h1]
    have hmo : oth m ≠ m := fun h => h0 (h1.trans (by rw [h]))
    have hd : dst (x m) (x (oth m)) = 1 := h1 ▸ hadj
    obtain ⟨hl1, hl2⟩ := hL m (x m) (x (oth m)) (Or.inl rfl) (Or.inl rfl) hd.le
    refine inv_of_two (x m) (x (oth m)) hl1 hl2 hd x' _ (fun i => ?_)
    right
    rcases hcases i with rfl | rfl
    · exact ⟨h1, Function.update_self _ _ _⟩
    · refine ⟨hother _ hmo, ?_⟩
      rw [Function.update_of_ne hmo, Function.update_self]
  rw [ite_eq_right h1]
  by_cases h2 : dst (x' m) (x (oth m)) = 1
  · -- the robots become adjacent
    rw [ite_eq_left h2]
    have hlow : Low s (x' m) ∧ Low s (x (oth m)) := by
      by_cases hC : Ctrl x m
      · have := hctrl hC h0
        rw [this] at h2 ⊢
        exact hL m (π m) (x (oth m)) (Or.inr rfl) (Or.inl rfl) h2.le
      · by_cases hc : Cpl (x m)
        · exfalso
          have hd : dst (x m) (x (oth m)) = 1 := by
            by_contra hne
            apply hC
            refine ⟨hc, ?_⟩
            by_cases he : x (oth m) = x m
            · exact Or.inl he
            · right
              have : dst (x m) (x (oth m)) ≠ 0 := fun h => he (eq_of_dst h).symm
              omega
          exact no_triangle (x m) (x' m) (x (oth m)) hadj hd h2
        · have hn0 : Near 0 (x m) := by unfold Cpl at hc; exact not_not.mp hc
          have hn1 : Near (0 + 1) (x' m) := near_mono hn0 hadj.le
          exact ⟨low_of_near (by unfold Near at hn1 ⊢; omega),
            low_of_near (near_mono hn1 h2.le)⟩
    refine inv_of_two (x' m) (x (oth m)) hlow.1 hlow.2 h2 x' _ (fun i => ?_)
    rcases hcases i with rfl | hi
    · left; exact ⟨rfl, Function.update_self _ _ _⟩
    · by_cases hmo : oth m = m
      · left
        have : i = m := hi.trans hmo
        subst this
        exact ⟨rfl, by rw [Function.update_self, hmo]⟩
      · right
        subst hi
        refine ⟨hother _ hmo, ?_⟩
        rw [Function.update_of_ne hmo, Function.update_self]
  rw [ite_eq_right h2]
  have hne : dst (x' m) (x (oth m)) ≠ 0 := fun h => h1 (eq_of_dst h)
  by_cases h3 : dst (x m) (x (oth m)) ≤ 1
  · -- an adjacent pair separates
    rw [ite_eq_left h3]
    have hmo : oth m ≠ m := by
      intro h
      rw [h, dst_comm] at h2
      exact h2 hadj
    have hd1 : dst (x m) (x (oth m)) = 1 := by
      have : dst (x m) (x (oth m)) ≠ 0 := by
        intro h
        apply h2
        rw [← eq_of_dst h, dst_comm]; exact hadj
      omega
    have hd2 : dst (x' m) (x (oth m)) = 2 := by
      have := dst_tri (x' m) (x m) (x (oth m))
      have h' : dst (x' m) (x m) = 1 := by rw [dst_comm]; exact hadj
      omega
    obtain ⟨hl1, hl2⟩ := hL m (x m) (x (oth m)) (Or.inl rfl) (Or.inl rfl) h3
    have hpm : Function.update (Function.update π (oth m) (away (x (oth m)) (x' m))) m (away (x' m) (x (oth m))) m = away (x' m) (x (oth m)) :=
      Function.update_self _ _ _
    have hpo : Function.update (Function.update π (oth m) (away (x (oth m)) (x' m))) m (away (x' m) (x (oth m))) (oth m) =
        away (x (oth m)) (x' m) := by rw [Function.update_of_ne hmo, Function.update_self]
    have hxo : x' (oth m) = (x (oth m)) := hother _ hmo
    have haU : dst (x' m) (away (x' m) (x (oth m))) ≤ 1 := nb_near _ _ (awayD_unit _ _)
    have haY : dst (x (oth m)) (away (x (oth m)) (x' m)) ≤ 1 := nb_near _ _ (awayD_unit _ _)
    refine ⟨fun i => ?_, fun i => ?_, fun i u v hu hv hd => ?_⟩
    · rcases hcases i with rfl | rfl
      · rw [hpm]
        exact ⟨good_of_low hl1 (by omega),
          good_of_low hl1 (by have := dst_tri (x i) (x' i) (away (x' i) (x (oth i))); omega)⟩
      · rw [hpo, hxo]
        exact ⟨good_of_low hl2 (by rw [dst_self]; omega), good_of_low hl2 (by omega)⟩
    · rcases hcases i with rfl | rfl
      · rw [hpm]; exact nb_spec _ _ (awayD_unit _ _)
      · rw [hpo, hxo]; exact nb_spec _ _ (awayD_unit _ _)
    · exfalso
      rcases hcases i with rfl | rfl
      · rw [hpm] at hu
        rw [hpo, hxo] at hv
        have := away_far (x' i) (x (oth i)) hd2 u v hu hv
        omega
      · rw [hpo, hxo] at hu
        rw [hoo, hpm] at hv
        have := away_far (x' m) (x (oth m)) hd2 v u hv hu
        rw [dst_comm] at this
        omega
  · -- a free robot moves
    rw [ite_eq_right h3]
    have hmo : oth m ≠ m := by
      intro h
      rw [h, dst_self] at h3
      exact h3 (by omega)
    have hxo : x' (oth m) = x (oth m) := hother _ hmo
    have hpm : Function.update π m (x m) m = x m := Function.update_self _ _ _
    have hpo : Function.update π m (x m) (oth m) = π (oth m) := Function.update_of_ne hmo _ _
    by_cases hc : Cpl (x m)
    · have hx' : x' m = π m := hctrl ⟨hc, Or.inr (by omega)⟩ h0
      have hpp : dst (x m) (π m) = 1 := (hP m).resolve_right (fun h => h.2 hc)
      have hmem : ∀ u, (u = x' m ∨ u = Function.update π m (x m) m) → (u = x m ∨ u = π m) := by
        rintro u (rfl | rfl)
        · exact Or.inr hx'
        · exact Or.inl hpm
      refine ⟨fun i => ?_, fun i => ?_, fun i u v hu hv hd => ?_⟩
      · rcases hcases i with rfl | rfl
        · rw [hpm, hx']; exact ⟨(hG i).2, (hG i).1⟩
        · rw [hpo, hxo]; exact hG _
      · rcases hcases i with rfl | rfl
        · rw [hpm, hx', dst_comm]; exact Or.inl hpp
        · rw [hpo, hxo]; exact hP _
      · rcases hcases i with rfl | rfl
        · rw [hpo, hxo] at hv
          exact hL i u v (hmem u hu) hv hd
        · rw [hpo, hxo] at hu
          rw [hoo] at hv
          have := hL (oth m) u v hu (by rw [hoo]; exact hmem v hv) hd
          exact this
    · have hn0 : Near 0 (x m) := by unfold Cpl at hc; exact not_not.mp hc
      have hn1 : Near (0 + 1) (x' m) := near_mono hn0 hadj.le
      have hmem : ∀ u, (u = x' m ∨ u = Function.update π m (x m) m) → Near 1 u := by
        rintro u (rfl | rfl)
        · exact hn1
        · rw [hpm]; unfold Near at hn0 ⊢; omega
      refine ⟨fun i => ?_, fun i => ?_, fun i u v hu hv hd => ?_⟩
      · rcases hcases i with rfl | rfl
        · have h1' := hmem _ (Or.inl rfl)
          have h2' := hmem _ (Or.inr rfl)
          exact ⟨Or.inl (by unfold Near at h1' ⊢; omega), Or.inl (by unfold Near at h2' ⊢; omega)⟩
        · rw [hpo, hxo]; exact hG _
      · rcases hcases i with rfl | rfl
        · rw [hpm]; left; rw [dst_comm]; exact hadj
        · rw [hpo, hxo]; exact hP _
      · rcases hcases i with rfl | rfl
        · have hu1 := hmem u hu
          exact ⟨low_of_near (by unfold Near at hu1 ⊢; omega), low_of_near (near_mono hu1 hd)⟩
        · rw [hoo] at hv
          have hv1 := hmem v hv
          rw [dst_comm] at hd
          exact ⟨low_of_near (near_mono hv1 hd), low_of_near (by unfold Near at hv1 ⊢; omega)⟩

/-! ## F. The adversary's run -/

/-- The system of the program on the grid of the instance, `φ = 1`. -/
noncomputable abbrev Sys {c K : ℕ} (p : EgoProgram c K) (w : GridRobotInstance) :=
  egoSystem w.a w.b 1 (Fin c) p.robots

/-- The algorithm of the program on that grid. -/
noncomputable abbrev Alg {c K : ℕ} (p : EgoProgram c K) (w : GridRobotInstance) :=
  p.toAlgorithm w.a w.b 1

open MobilityMatters.Common MobilityMatters.Graphs in
/-- The action the program takes in the identity frame. -/
noncomputable def idAct {c K : ℕ} (p : EgoProgram c K) (w : GridRobotInstance)
    (cfg : Configuration (Sys p w) (Fin K)) (i : Fin p.robots) : RobotAct (ℤ × ℤ) :=
  ((Alg p w).compute (cfg i).2 ((Sys p w).look (fun _ => idF) (fun j => (cfg j).1) i)).2.2

open MobilityMatters.Common Classical in
/-- **The adversary's frames**: a steerable robot that steps gets the rotation that sends it
to its partner; every other robot gets the identity frame. -/
noncomputable def frm {c K : ℕ} (p : EgoProgram c K) (w : GridRobotInstance)
    (cfg : Configuration (Sys p w) (Fin K)) (π : Fin p.robots → Fin w.a × Fin w.b)
    (j : Fin p.robots) : GFrame :=
  if Ctrl (fun i => (cfg i).1.1) j then
    match idAct p w cfg j with
    | .stay => idF
    | .step δ => frameFor (gAx (π j) - gAx (cfg j).1.1) δ
  else idF

open MobilityMatters.Common in
/-- One round: only the robot `m` is active. -/
noncomputable def nxt {c K : ℕ} (p : EgoProgram c K) (w : GridRobotInstance)
    (cfg : Configuration (Sys p w) (Fin K)) (π : Fin p.robots → Fin w.a × Fin w.b)
    (m : Fin p.robots) : Configuration (Sys p w) (Fin K) :=
  step (Sys p w) (Alg p w) {m} (frm p w cfg π) cfg

open MobilityMatters.Common in
/-- **The adversary's run**: the configuration and the partners. -/
noncomputable def run {c K : ℕ} (p : EgoProgram c K) (w : GridRobotInstance) (hk : 1 ≤ p.robots) :
    ℕ → Configuration (Sys p w) (Fin K) × (Fin p.robots → Fin w.a × Fin w.b)
  | 0 => (Assumptions.Model.Topology.GridEgo.startConfig
      Assumptions.Engine.Start.Designated.meaning p w 1,
      fun i => nb ((Assumptions.Model.Topology.GridEgo.startConfig
        Assumptions.Engine.Start.Designated.meaning p w 1) i).1.1 (0, 1))
  | t + 1 =>
    (nxt p w (run p w hk t).1 (run p w hk t).2 (mover hk t),
      upd (fun i => ((run p w hk t).1 i).1.1)
        (fun i => (nxt p w (run p w hk t).1 (run p w hk t).2 (mover hk t) i).1.1)
        (run p w hk t).2 (mover hk t))

open MobilityMatters.Common in
theorem engine_step {c K : ℕ} (p : EgoProgram c K) (w : GridRobotInstance)
    (hk1 : 1 ≤ p.robots) (hk2 : p.robots ≤ 2)
    (cfg : Configuration (Sys p w) (Fin K)) (π : Fin p.robots → Fin w.a × Fin w.b)
    (m : Fin p.robots) (hpair : Cpl (cfg m).1.1 → dst (cfg m).1.1 (π m) = 1) :
    (∀ j, j ≠ m → (nxt p w cfg π m j).1.1 = (cfg j).1.1) ∧
    ((nxt p w cfg π m m).1.1 = (cfg m).1.1 ∨ dst (cfg m).1.1 (nxt p w cfg π m m).1.1 = 1) ∧
    (Ctrl (fun i => (cfg i).1.1) m → (nxt p w cfg π m m).1.1 ≠ (cfg m).1.1 →
      (nxt p w cfg π m m).1.1 = π m) := by
  have hnew : (nxt p w cfg π m m).1.1 = (Sys p w).move (frm p w cfg π) (fun j => (cfg j).1) m
      ((Alg p w).compute (cfg m).2 ((Sys p w).look (frm p w cfg π) (fun j => (cfg j).1) m)).2.2 :=
    step_active_position _ _ _ _ _ (Set.mem_singleton m)
  refine ⟨fun j hj => ?_, ?_, fun hC hne => ?_⟩
  · have hj' : j ∉ ({m} : Set (Fin p.robots)) := by simpa using hj
    exact congrArg (fun q => q.1.1) (step_inactive (Sys p w) (Alg p w) {m} (frm p w cfg π) cfg hj')
  · rw [hnew]
    exact move_cases (frm p w cfg π) (fun j => (cfg j).1) m _
  · have hl : (Sys p w).look (frm p w cfg π) (fun j => (cfg j).1) m =
        (Sys p w).look (fun _ => idF) (fun j => (cfg j).1) m := by
      show egoView w.a w.b 1 (frm p w cfg π) (fun j => (cfg j).1) m =
        egoView w.a w.b 1 (fun _ => idF) (fun j => (cfg j).1) m
      refine view_inv _ _ m hC.1 (fun j => ?_)
      rcases two_cases hk1 hk2 m j with rfl | rfl
      · exact Or.inl rfl
      · rcases hC.2 with h | h
        · exact Or.inl h
        · exact Or.inr h
    obtain ⟨δ, hact, hδ⟩ := move_unit (frm p w cfg π) (fun j => (cfg j).1) m _
      (fun h => hne (hnew.trans h))
    have hid : idAct p w cfg m = .step δ := by
      unfold idAct; rw [← hl]; exact hact
    have hframe : frm p w cfg π m = frameFor (gAx (π m) - gAx (cfg m).1.1) δ := by
      simp only [frm, ite_eq_left hC, hid]
    rw [hnew, hact]
    exact move_target _ _ m δ (π m) (hpair hC.1)
      (by rw [hframe]; exact frameFor_fwd _ _ (hpair hC.1) hδ)

theorem run_inv {c K : ℕ} (p : EgoProgram c K) (w : GridRobotInstance)
    (hk1 : 1 ≤ p.robots) (hk2 : p.robots ≤ 2) (t : ℕ) :
    Inv (fun i => ((run p w hk1 0).1 i).1.1) (fun i => ((run p w hk1 t).1 i).1.1)
      (run p w hk1 t).2 := by
  induction t with
  | zero =>
    refine ⟨fun i => ⟨Or.inr ⟨i, by exact (dst_self _).trans_le (Nat.zero_le _)⟩, Or.inr ⟨i, ?_⟩⟩,
      fun i => nb_spec _ _ (by decide), fun i u v hu hv _ => ⟨?_, ?_⟩⟩
    · have := nb_near (((run p w hk1 0).1 i).1.1) (0, 1) (by decide)
      exact le_trans this (by omega)
    · refine Or.inr ⟨i, ?_⟩
      rcases hu with rfl | rfl
      · exact (dst_self _).trans_le (Nat.zero_le _)
      · exact nb_near _ _ (by decide)
    · refine Or.inr ⟨oth i, ?_⟩
      rcases hv with rfl | rfl
      · exact (dst_self _).trans_le (Nat.zero_le _)
      · exact nb_near _ _ (by decide)
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := engine_step p w hk1 hk2 (run p w hk1 t).1 (run p w hk1 t).2
      (mover hk1 t) (fun hc => (ih.pair _).resolve_right (fun h => h.2 hc))
    exact inv_step hk1 hk2 _ _ _ _ (mover hk1 t) ih h1 h2 h3

/-! ## G. The grid and the node no robot reaches -/

/-- The grid of `11` rows of `25` nodes (the adversary's placement is not read: the start is
designated). -/
def gridT : GridRobotInstance := ⟨11, 25, by norm_num, by norm_num, fun _ _ => (0, 0)⟩

/-- **Some node of the grid `11 × 25` is at distance `≥ 5` from every side and `≥ 4` from two
given nodes.** -/
theorem exists_far (x y : Fin 11 × Fin 25) :
    ∃ D : Fin 11 × Fin 25, ¬ Near 4 D ∧ 4 ≤ dst x D ∧ 4 ≤ dst y D := by
  have hx1 := x.1.isLt; have hx2 := x.2.isLt; have hy1 := y.1.isLt; have hy2 := y.2.isLt
  by_cases h1 : 4 ≤ dst x ((⟨5, by omega⟩ : Fin 11), (⟨5, by omega⟩ : Fin 25)) ∧
      4 ≤ dst y ((⟨5, by omega⟩ : Fin 11), (⟨5, by omega⟩ : Fin 25))
  · exact ⟨_, by unfold Near; dsimp only; omega, h1⟩
  by_cases h2 : 4 ≤ dst x ((⟨5, by omega⟩ : Fin 11), (⟨12, by omega⟩ : Fin 25)) ∧
      4 ≤ dst y ((⟨5, by omega⟩ : Fin 11), (⟨12, by omega⟩ : Fin 25))
  · exact ⟨_, by unfold Near; dsimp only; omega, h2⟩
  refine ⟨((⟨5, by omega⟩ : Fin 11), (⟨19, by omega⟩ : Fin 25)),
    by unfold Near; dsimp only; omega, ?_⟩
  rw [dst_eq, dst_eq] at h1 h2 ⊢
  dsimp only at h1 h2 ⊢
  omega

/-- The same run refutes the goal when only the chirality part changes, provided that the
adversary's frames meet that part's orientation condition. -/
theorem not_task_two_with_chirality (alg : EgoAlgorithm)
    (chirality : Assumptions.Family.Chirality.Meaning)
    (hor : ∀ (cfg : MobilityMatters.Common.Configuration (Sys alg.program gridT) (Fin alg.states))
      (π : Fin alg.program.robots → Fin gridT.a × Fin gridT.b) (i : Fin alg.program.robots),
      chirality.common → (frm alg.program gridT cfg π i).Oriented)
    (hk : alg.team ≤ 2) :
    ∃ w : GridRobotInstance,
      ¬ Assumptions.Model.Topology.GridEgo.task
        { Models.parts_grid_async_stop with chirality := chirality } alg w := by
  refine ⟨gridT, fun hT => ?_⟩
  rcases Nat.eq_zero_or_pos alg.program.robots with h0 | hk1
  · let e : EgoProgram.Run alg.program gridT.a gridT.b 1 :=
      { conf := fun _ => Assumptions.Model.Topology.GridEgo.startConfig
          Assumptions.Engine.Start.Designated.meaning alg.program gridT 1
        sched := fun _ => ∅
        adv := fun _ _ => idF }
    have hfol : ∀ t i, e.FollowsStep t i := fun _ i => absurd i.isLt (by omega)
    have hg := hT e rfl ⟨fun _ _ _ => rfl, trivial, hfol, trivial, trivial, trivial⟩
      ⟨fun a _ => absurd a.isLt (by omega), fun _ => ?_⟩
    · obtain ⟨t, r, -⟩ := hg.1 ((⟨0, by decide⟩ : Fin 11), (⟨0, by decide⟩ : Fin 25))
      exact absurd r.isLt (by omega)
    · refine ⟨⟨e.conf 0, fun _ => .idle, fun _ _ => idF⟩, fun i => absurd i.isLt (by omega),
        fun t => ?_⟩
      have : MobilityMatters.Common.Async.roundStart (ι := Fin alg.program.robots) t = 0 := by
        simp [MobilityMatters.Common.Async.roundStart, MobilityMatters.Common.Async.roundLength,
          MobilityMatters.Common.Async.N, h0]
      rw [this]
      rfl
  · have hk2 : alg.program.robots ≤ 2 := hk
    have : Nonempty (Fin alg.program.robots) := ⟨⟨0, hk1⟩⟩
    let e : EgoProgram.Run alg.program gridT.a gridT.b 1 :=
      { conf := fun t => (run alg.program gridT hk1 t).1
        sched := fun t => {mover hk1 t}
        adv := fun t => frm alg.program gridT (run alg.program gridT hk1 t).1
          (run alg.program gridT hk1 t).2 }
    have hfol : ∀ t i, e.FollowsStep t i := fun _ _ => rfl
    have hfair : e.sched.Fair := by
      intro a t
      refine ⟨alg.program.robots * t + a.val, by nlinarith [a.isLt], ?_⟩
      show a ∈ ({mover hk1 _} : Set _)
      rw [Set.mem_singleton_iff]
      apply Fin.ext
      show a.val = (alg.program.robots * t + a.val) % alg.program.robots
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
    have hg := hT e rfl ⟨fun _ i => hor _ _ i, trivial, hfol, trivial, trivial, trivial⟩
      ⟨hfair, fun hnf => AsyncRun.of_fair (e.toExecution hnf) hfair⟩
    obtain ⟨D, hD4, hDx, hDy⟩ := exists_far (((run alg.program gridT hk1 0).1 ⟨0, hk1⟩).1.1)
      (((run alg.program gridT hk1 0).1 (oth ⟨0, hk1⟩)).1.1)
    obtain ⟨t, r, hr⟩ := hg.1 D
    have hr' : ((run alg.program gridT hk1 t).1 r).1.1 = D := hr
    have hgood := ((run_inv alg.program gridT hk1 hk2 t).good r).1
    rw [hr'] at hgood
    rcases hgood with h | ⟨j, hj⟩
    · exact hD4 h
    · rcases two_cases hk1 hk2 ⟨0, hk1⟩ j with rfl | rfl <;> beta_reduce at hj
      · exact absurd hDx (not_le.mpr (Nat.lt_of_le_of_lt hj (by norm_num)))
      · exact absurd hDy (not_le.mpr (Nat.lt_of_le_of_lt hj (by norm_num)))

/-- **[Nagahama2022Grid], Theorem 1**: no admissible program of at most two robots meets the
terminating goal on every grid, in the model of the variant `grid_async_stop`. -/
theorem not_task_two (alg : EgoAlgorithm)
    (hadm : Assumptions.Model.Topology.GridEgo.Admissible Models.parts_grid_async_stop true alg)
    (hk : alg.team ≤ 2) :
    ∃ w : GridRobotInstance,
      ¬ Assumptions.Model.Topology.GridEgo.task Models.parts_grid_async_stop alg w := by
  exact not_task_two_with_chirality alg Models.parts_grid_async_stop.chirality
    (fun _ _ _ h => h.elim) hk

end MobilityMatters.Survey.ExplorationLuminous.GridTwoRobotsAsync
