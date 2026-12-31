module

public import MobilityMatters.Survey.ExplorationLuminous.Models.GridFsyncPerpetual

@[expose] public section

/-!
# Two robots on the egocentric grid: the adversary's tools (hub task 121)

The lemmas of the adversary of [Rauch2021Chirality] §3 (NETYS 2021, pp. 100-104) over the generated
model `model_grid_fsync_perpetual` (`Assemble/GraphRobots/Assumptions/Model/Topology/GridEgo.lean`):
FSYNC, visibility `φ = 1`, the frame of every robot in every round any of the 8 symmetries of the
square (no chirality, self-inconsistent robots, p. 98).

**What is here.**

1. *Runs driven by the adversary* (`polConf`, `polRun`): the adversary chooses the frames of every
   round as a function of the round and of the configuration (a policy `π`).  Every such run from
   the designated start is admitted by the model (fault-free, FSYNC, the environment of the
   variant: `polRun_admitted`); a run of this kind on which some node is empty from some round on
   refutes `Solves` (`not_solves_of_unvisited`).
2. *Reflections of a frame* (`flipFirst`, `flipSecond`): composing a frame with the reflection of
   one axis of the grid (`fwd_flipFirst`, `fwd_flipSecond`).
3. *An isolated robot cannot tell a reflection* (`egoView_flip`, `dest_flip`): if no other robot is
   within distance 1 and the reflection maps the robot's neighbourhood in the grid onto itself, the
   robot sees the same view through the reflected frame, so it computes the same action, and its
   destination is reflected.  This is the observation of [Rauch2021Chirality] p. 100 ("depending on
   the transformation f chosen by the adversary, the robot moves either left or right") made exact.
4. *Confinement* (`confine_mem`): the adversary keeps an isolated robot inside any `2 × 2` block of
   the grid that contains it: if its move would leave the block along one axis, the reflection of
   that axis sends it back into the block, and the other node on that axis exists since the block
   has two nodes on it.  At a wall or a corner the same holds (a move into a wall is no move).
5. *Freezing* (`frozen`, `frozen_unvisited`): two robots in two blocks at distance at least `2`
   stay isolated, hence each in its block, for ever; every node outside the two blocks is empty
   from then on.  This is the step "isolated robots are confined" behind [Rauch2021Chirality]
   Lemmas 3-5 (p. 101), which the paper states without proof.

| source | Lean name | status |
|---|---|---|
| [Rauch2021Chirality] p. 98 (8 transformations, self-inconsistent) | `flipFirst`, `flipSecond`, `fwd_flipFirst`, `fwd_flipSecond` | PROVED |
| p. 100, an ambiguous rule: the adversary picks the side | `egoView_flip`, `dest_flip` | PROVED |
| isolated robot confined to a `2 × 2` block (behind Lemmas 3-5, p. 101, no proof in the paper) | `confine_mem` | PROVED |
| two isolated robots in far blocks are frozen | `frozen`, `frozen_unvisited` | PROVED |
| runs of an adversary policy are admitted runs of `model_grid_fsync_perpetual` | `polRun_admitted` | PROVED |
| a run with an empty node from some round on refutes `Solves` | `not_solves_of_unvisited` | PROVED |
| good configurations: policy concatenation, reach, towers, an invariant of the adversary | `Good`, `concatPol`, `good_of_reach`, `good_of_tower`, `good_of_invariant` | PROVED |
| frozen blocks are good; robots at distance `≥ 6` are good | `good_of_blocks`, `good_far` | PROVED |
| two separated robots off the walls are good (Lemmas 3-5, p. 101, made exact) | `good_sep` | PROVED |
| Lemmas 1, 2, 6, 7 and Theorem 1 (pp. 101-104) | `pairCoreNear_proof` (subtask #157) | NOT FORMALISED here |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridRauchLower

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GridEgo

/-! ## 1. Small facts on the Manhattan norm -/

/-- A displacement of norm at most one: one coordinate is zero, the other in `[-1, 1]`. -/
theorem mNorm_le_one {v : ℤ × ℤ} (h : mNorm v ≤ 1) :
    (-1 ≤ v.1 ∧ v.1 ≤ 1) ∧ (-1 ≤ v.2 ∧ v.2 ≤ 1) ∧ (v.1 = 0 ∨ v.2 = 0) := by
  unfold mNorm at h
  rcases Int.natAbs_eq v.1 with h1 | h1 <;> rcases Int.natAbs_eq v.2 with h2 | h2 <;> omega

/-- A displacement of norm one: a unit step along one axis. -/
theorem mNorm_eq_one {v : ℤ × ℤ} (h : mNorm v = 1) :
    (v.1 = 0 ∧ (v.2 = 1 ∨ v.2 = -1)) ∨ (v.2 = 0 ∧ (v.1 = 1 ∨ v.1 = -1)) := by
  unfold mNorm at h
  rcases Int.natAbs_eq v.1 with h1 | h1 <;> rcases Int.natAbs_eq v.2 with h2 | h2 <;> omega

theorem mNorm_zero : mNorm (0 : ℤ × ℤ) = 0 := rfl

theorem gAx_sub_fst {a b : ℕ} (w u : Fin a × Fin b) :
    (gAx w - gAx u).1 = (w.1.val : ℤ) - u.1.val := rfl

theorem gAx_sub_snd {a b : ℕ} (w u : Fin a × Fin b) :
    (gAx w - gAx u).2 = (w.2.val : ℤ) - u.2.val := rfl

/-! ## 2. Reflections of a frame -/

/-- The reflection of the first coordinate. -/
def xMirror (v : ℤ × ℤ) : ℤ × ℤ := (-v.1, v.2)

theorem xMirror_xMirror (v : ℤ × ℤ) : xMirror (xMirror v) = v := by
  obtain ⟨x, y⟩ := v
  simp [xMirror]

theorem mNorm_xMirror (v : ℤ × ℤ) : mNorm (xMirror v) = mNorm v := by
  obtain ⟨x, y⟩ := v
  simp [xMirror, mNorm]

theorem mNorm_qMirror (v : ℤ × ℤ) : mNorm (qMirror v) = mNorm v := by
  obtain ⟨x, y⟩ := v
  simp [qMirror, mNorm]

theorem qRot_iter_four : qRot^[4] = id := by
  funext w
  obtain ⟨x, y⟩ := w
  show qRot (qRot (qRot (qRot (x, y)))) = (x, y)
  simp [qRot]

theorem qRot_iter_mod (n : ℕ) (w : ℤ × ℤ) : qRot^[n % 4] w = qRot^[n] w := by
  have h : qRot^[n] w = qRot^[n % 4] (qRot^[4 * (n / 4)] w) := by
    rw [← Function.iterate_add_apply, Nat.mod_add_div]
  rw [h, Function.iterate_mul, qRot_iter_four, Function.iterate_id]
  rfl

/-- The frame composed with the reflection of the first coordinate. -/
def flipFirst (f : GFrame) : GFrame := ⟨f.turns + 2, !f.mirror⟩

/-- The frame composed with the reflection of the second coordinate. -/
def flipSecond (f : GFrame) : GFrame := ⟨f.turns, !f.mirror⟩

theorem fwd_flipSecond (f : GFrame) (v : ℤ × ℤ) : (flipSecond f).fwd v = f.fwd (qMirror v) := by
  obtain ⟨t, m⟩ := f
  cases m
  · show qRot^[t.val] (qMirror v) = qRot^[t.val] (qMirror v)
    rfl
  · show qRot^[t.val] v = qRot^[t.val] (qMirror (qMirror v))
    rw [GFrame.qMirror_qMirror]

theorem fwd_flipFirst (f : GFrame) (v : ℤ × ℤ) : (flipFirst f).fwd v = f.fwd (xMirror v) := by
  obtain ⟨t, m⟩ := f
  have ht : (t + 2).val = (t.val + 2) % 4 := by
    rw [Fin.val_add]
    rfl
  cases m
  · show qRot^[(t + 2).val] (qMirror v) = qRot^[t.val] (xMirror v)
    rw [ht, qRot_iter_mod, Function.iterate_add_apply]
    congr 1
    obtain ⟨x, y⟩ := v
    simp [qRot, qMirror, xMirror]
  · show qRot^[(t + 2).val] v = qRot^[t.val] (qMirror (xMirror v))
    rw [ht, qRot_iter_mod, Function.iterate_add_apply]
    congr 1

/-! ## 3. The move of the egocentric system -/

section move

variable {C : Type*} {k a b : ℕ}

/-- The **move** of the egocentric system, read through one frame `g` (the system's `move` reads
only the frame of the robot that moves: `egoSystem_move`). -/
noncomputable def emove (g : GFrame) (cp : Fin k → (Fin a × Fin b) × C) (i : Fin k)
    (act : RobotAct (ℤ × ℤ)) : Fin a × Fin b :=
  match act with
  | .stay => (cp i).1
  | .step δ =>
    open Classical in
    if h : ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (cp i).1) = 1 ∧
        g.fwd (gAx w - gAx (cp i).1) = δ
    then Classical.choose h else (cp i).1

theorem egoSystem_move {φ : ℕ} (adv : Fin k → GFrame) (cp : Fin k → (Fin a × Fin b) × C)
    (i : Fin k) (act : RobotAct (ℤ × ℤ)) :
    (egoSystem a b φ C k).move adv cp i act = emove (adv i) cp i act := by
  cases act <;> rfl

/-- A step to a neighbour that the frame names `δ` lands on that neighbour. -/
theorem emove_step_eq (g : GFrame) (cp : Fin k → (Fin a × Fin b) × C) (i : Fin k)
    (δ : ℤ × ℤ) (w : Fin a × Fin b) (hw : mNorm (gAx w - gAx (cp i).1) = 1)
    (hδ : g.fwd (gAx w - gAx (cp i).1) = δ) :
    emove g cp i (.step δ) = w := by
  have hex : ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (cp i).1) = 1 ∧
      g.fwd (gAx w - gAx (cp i).1) = δ := ⟨w, hw, hδ⟩
  simp only [emove]
  split
  · rename_i h
    have hs := (Classical.choose_spec h).2
    apply gAx_injective
    exact sub_left_inj.mp (GFrame.fwd_injective g (hs.trans hδ.symm))
  · rename_i h
    exact absurd hex h

/-- A move stays, or is a unit step named by the action through the frame. -/
theorem emove_cases (g : GFrame) (cp : Fin k → (Fin a × Fin b) × C) (i : Fin k)
    (act : RobotAct (ℤ × ℤ)) :
    emove g cp i act = (cp i).1 ∨
      (mNorm (gAx (emove g cp i act) - gAx (cp i).1) = 1 ∧
        ∃ δ, act = .step δ ∧ g.fwd (gAx (emove g cp i act) - gAx (cp i).1) = δ) := by
  cases act with
  | stay => exact Or.inl rfl
  | step δ =>
    by_cases hex : ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (cp i).1) = 1 ∧
        g.fwd (gAx w - gAx (cp i).1) = δ
    · right
      have e : emove g cp i (.step δ) = Classical.choose hex :=
        emove_step_eq g cp i δ _ (Classical.choose_spec hex).1 (Classical.choose_spec hex).2
      rw [e]
      exact ⟨(Classical.choose_spec hex).1, δ, rfl, (Classical.choose_spec hex).2⟩
    · left
      simp only [emove]
      split
      · rename_i h
        exact absurd h hex
      · rfl

end move

/-! ## 4. An isolated robot cannot tell a reflection -/

section view

variable {C : Type*} {k a b : ℕ}

/-- **The view through a reflected frame.**  If no other robot is within distance `1` of robot `i`
and the reflection `r` maps the nodes of the grid around `i` onto nodes of the grid, the robot
sees the same view through `f` and through `f ∘ r`. -/
theorem egoView_flip (cp : Fin k → (Fin a × Fin b) × C) (i : Fin k)
    (f g : GFrame) (r : ℤ × ℤ → ℤ × ℤ) (hg : ∀ v, g.fwd v = f.fwd (r v))
    (hrn : ∀ v, mNorm (r v) = mNorm v) (hrr : ∀ v, r (r v) = v) (hr0 : r 0 = 0)
    (hclosed : ∀ w : Fin a × Fin b, mNorm (gAx w - gAx (cp i).1) ≤ 1 →
      ∃ w' : Fin a × Fin b, gAx w' - gAx (cp i).1 = r (gAx w - gAx (cp i).1))
    (hiso : ∀ j, j ≠ i → ¬ mNorm (gAx (cp j).1 - gAx (cp i).1) ≤ 1) :
    egoView a b 1 (fun _ => g) cp i = egoView a b 1 (fun _ => f) cp i := by
  unfold egoView
  dsimp only
  congr 1
  · ext δ
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, hδ⟩
      obtain ⟨w', hw'⟩ := hclosed w hw
      refine ⟨w', ?_, ?_⟩
      · rw [hw', hrn]
        exact hw
      · rw [hw', ← hδ, hg]
    · rintro ⟨w, hw, hδ⟩
      obtain ⟨w', hw'⟩ := hclosed w hw
      refine ⟨w', ?_, ?_⟩
      · rw [hw', hrn]
        exact hw
      · rw [hg, hw', hrr, hδ]
  · funext δ
    have hfil : Finset.univ.filter (fun j => mNorm (gAx (cp j).1 - gAx (cp i).1) ≤ 1 ∧
          g.fwd (gAx (cp j).1 - gAx (cp i).1) = δ) =
        Finset.univ.filter (fun j => mNorm (gAx (cp j).1 - gAx (cp i).1) ≤ 1 ∧
          f.fwd (gAx (cp j).1 - gAx (cp i).1) = δ) := by
      apply Finset.filter_congr
      intro j _
      by_cases hj : j = i
      · subst hj
        simp only [sub_self, hg, hr0]
      · constructor
        · rintro ⟨h1, _⟩
          exact absurd h1 (hiso j hj)
        · rintro ⟨h1, _⟩
          exact absurd h1 (hiso j hj)
    rw [hfil]

end view

/-! ## 5. Runs driven by the adversary -/

section runs

variable {col K : ℕ} (p : EgoProgram col K) (a b : ℕ)

/-- The configurations of the egocentric system with visibility `1`. -/
abbrev Cfg : Type := Configuration (egoSystem a b 1 (Fin col) p.robots) (Fin K)

/-- The positions and lights of a configuration, at their plain types. -/
def cpos (c : Cfg p a b) : Fin p.robots → (Fin a × Fin b) × Fin col := fun j => (c j).1

/-- The position of robot `i`. -/
abbrev pos (c : Cfg p a b) (i : Fin p.robots) : Fin a × Fin b := (cpos p a b c i).1

/-- **The destination** of robot `i` in the configuration `c` when the adversary gives it the frame
`g` (the frames of the other robots play no part). -/
noncomputable def dest (c : Cfg p a b) (i : Fin p.robots) (g : GFrame) : Fin a × Fin b :=
  emove g (cpos p a b c) i
    (p.compute (c i).2 (egoView a b 1 (fun _ => g) (cpos p a b c) i)).2.2

/-- The configurations of the fully synchronous run of `p` from `c0` under the adversary's policy
`π` (the frames of round `t` are `π t` of the configuration of round `t`). -/
noncomputable def polConf (π : ℕ → Cfg p a b → Fin p.robots → GFrame) (c0 : Cfg p a b) :
    ℕ → Cfg p a b
  | 0 => c0
  | t + 1 => Common.step (egoSystem a b 1 (Fin col) p.robots) (p.toAlgorithm a b 1) Set.univ
      (π t (polConf π c0 t)) (polConf π c0 t)

/-- **The run of the policy `π`**: every robot acts in every round, with the frames of `π`. -/
noncomputable def polRun (π : ℕ → Cfg p a b → Fin p.robots → GFrame) (c0 : Cfg p a b) :
    EgoProgram.Run p a b 1 where
  conf := polConf p a b π c0
  sched := fun _ => Set.univ
  adv := fun t => π t (polConf p a b π c0 t)

theorem polRun_noFaults (π : ℕ → Cfg p a b → Fin p.robots → GFrame) (c0 : Cfg p a b) :
    NoFaults (polRun p a b π c0) := fun _ _ => rfl

/-- The position of a robot after a round is its destination under the policy's frame. -/
theorem polConf_succ_pos (π : ℕ → Cfg p a b → Fin p.robots → GFrame) (c0 : Cfg p a b) (t : ℕ)
    (i : Fin p.robots) :
    pos p a b (polConf p a b π c0 (t + 1)) i =
      dest p a b (polConf p a b π c0 t) i (π t (polConf p a b π c0 t) i) := by
  have h := Common.step_active_position (egoSystem a b 1 (Fin col) p.robots)
    (p.toAlgorithm a b 1) Set.univ (π t (polConf p a b π c0 t)) (polConf p a b π c0 t)
    (Set.mem_univ i)
  exact h.trans (egoSystem_move _ _ _ _)

/-- The destination stays, or is a neighbour. -/
theorem dest_cases (c : Cfg p a b) (i : Fin p.robots) (g : GFrame) :
    dest p a b c i g = pos p a b c i ∨ mNorm (gAx (dest p a b c i g) - gAx (pos p a b c i)) = 1 :=
  (emove_cases g (cpos p a b c) i _).imp id (fun h => h.1)

/-- **The destination through a reflected frame is reflected**, for an isolated robot whose
neighbourhood the reflection preserves. -/
theorem dest_flip (c : Cfg p a b) (i : Fin p.robots) (f g : GFrame) (r : ℤ × ℤ → ℤ × ℤ)
    (hg : ∀ v, g.fwd v = f.fwd (r v)) (hrn : ∀ v, mNorm (r v) = mNorm v)
    (hrr : ∀ v, r (r v) = v) (hr0 : r 0 = 0)
    (hclosed : ∀ w : Fin a × Fin b, mNorm (gAx w - gAx (pos p a b c i)) ≤ 1 →
      ∃ w' : Fin a × Fin b, gAx w' - gAx (pos p a b c i) = r (gAx w - gAx (pos p a b c i)))
    (hiso : ∀ j, j ≠ i → ¬ mNorm (gAx (pos p a b c j) - gAx (pos p a b c i)) ≤ 1) :
    gAx (dest p a b c i g) - gAx (pos p a b c i) =
      r (gAx (dest p a b c i f) - gAx (pos p a b c i)) := by
  have hv : egoView a b 1 (fun _ => g) (cpos p a b c) i =
      egoView a b 1 (fun _ => f) (cpos p a b c) i :=
    egoView_flip (cpos p a b c) i f g r hg hrn hrr hr0 hclosed hiso
  unfold dest
  rw [hv]
  generalize (p.compute (c i).2 (egoView a b 1 (fun _ => f) (cpos p a b c) i)).2.2 = act
  rcases emove_cases f (cpos p a b c) i act with hf | ⟨hf1, δ, hact, hfδ⟩
  · -- the robot stays through `f`; then it stays through `g`
    rw [hf, sub_self, hr0]
    rcases emove_cases g (cpos p a b c) i act with hg' | ⟨hg1, δ', hact', hgδ⟩
    · rw [hg', sub_self]
    · exfalso
      obtain ⟨w', hw'⟩ := hclosed _ (le_of_eq hg1)
      have hw'1 : mNorm (gAx w' - gAx (pos p a b c i)) = 1 := by rw [hw', hrn]; exact hg1
      have hfδ' : f.fwd (gAx w' - gAx (pos p a b c i)) = δ' := by
        rw [hw', ← hgδ]
        exact (hg _).symm
      have h1 := emove_step_eq f (cpos p a b c) i δ' w' hw'1 hfδ'
      rw [← hact', hf] at h1
      rw [← h1, sub_self, mNorm_zero] at hw'1
      exact absurd hw'1 (by decide)
  · obtain ⟨w', hw'⟩ := hclosed _ (le_of_eq hf1)
    have hw'1 : mNorm (gAx w' - gAx (pos p a b c i)) = 1 := by rw [hw', hrn]; exact hf1
    have hgδ : g.fwd (gAx w' - gAx (pos p a b c i)) = δ := by
      rw [hg, hw', hrr]
      exact hfδ
    have h1 := emove_step_eq g (cpos p a b c) i δ w' hw'1 hgδ
    rw [← hact] at h1
    rw [h1, hw']

end runs

/-! ## 6. Confinement in a `2 × 2` block -/

/-- The node `v` lies in the `2 × 2` block with lower corner `(x0, y0)`. -/
def InBlock {a b : ℕ} (x0 y0 : ℕ) (v : Fin a × Fin b) : Prop :=
  x0 ≤ v.1.val ∧ v.1.val ≤ x0 + 1 ∧ y0 ≤ v.2.val ∧ v.2.val ≤ y0 + 1

section confine

variable {col K : ℕ} (p : EgoProgram col K) (a b : ℕ)

/-- The neighbourhood of a node with both neighbours along the first axis is closed under the
reflection of the first coordinate. -/
theorem closed_xMirror (u : Fin a × Fin b) (h1 : 1 ≤ u.1.val) (h2 : u.1.val + 1 < a) :
    ∀ w : Fin a × Fin b, mNorm (gAx w - gAx u) ≤ 1 →
      ∃ w' : Fin a × Fin b, gAx w' - gAx u = xMirror (gAx w - gAx u) := by
  intro w hw
  have hb := mNorm_le_one hw
  rw [gAx_sub_fst, gAx_sub_snd] at hb
  refine ⟨(⟨2 * u.1.val - w.1.val, by omega⟩, w.2), ?_⟩
  apply Prod.ext
  · rw [gAx_sub_fst]
    show ((2 * u.1.val - w.1.val : ℕ) : ℤ) - u.1.val = -((w.1.val : ℤ) - u.1.val)
    omega
  · rfl

/-- The same for the second coordinate. -/
theorem closed_qMirror (u : Fin a × Fin b) (h1 : 1 ≤ u.2.val) (h2 : u.2.val + 1 < b) :
    ∀ w : Fin a × Fin b, mNorm (gAx w - gAx u) ≤ 1 →
      ∃ w' : Fin a × Fin b, gAx w' - gAx u = qMirror (gAx w - gAx u) := by
  intro w hw
  have hb := mNorm_le_one hw
  rw [gAx_sub_fst, gAx_sub_snd] at hb
  refine ⟨(w.1, ⟨2 * u.2.val - w.2.val, by omega⟩), ?_⟩
  apply Prod.ext
  · rfl
  · rw [gAx_sub_snd]
    show ((2 * u.2.val - w.2.val : ℕ) : ℤ) - u.2.val = -((w.2.val : ℤ) - u.2.val)
    omega

/-- **The adversary's frame that keeps robot `i` in the block** `(x0, y0)`: the frame `f` if the
robot's destination through `f` is in the block, else `f` reflected along the axis of the move. -/
noncomputable def confineFrame (c : Cfg p a b) (i : Fin p.robots) (x0 y0 : ℕ) (f : GFrame) :
    GFrame :=
  open Classical in
  if InBlock x0 y0 (dest p a b c i f) then f
  else if (dest p a b c i f).1 = (pos p a b c i).1 then flipSecond f else flipFirst f

/-- **Confinement**: an isolated robot in a `2 × 2` block of the grid stays in it, through the
adversary's frame `confineFrame`. -/
theorem confine_mem (c : Cfg p a b) (i : Fin p.robots) (x0 y0 : ℕ) (f : GFrame)
    (hx : x0 + 1 < a) (hy : y0 + 1 < b) (hu : InBlock x0 y0 (pos p a b c i))
    (hiso : ∀ j, j ≠ i → ¬ mNorm (gAx (pos p a b c j) - gAx (pos p a b c i)) ≤ 1) :
    InBlock x0 y0 (dest p a b c i (confineFrame p a b c i x0 y0 f)) := by
  unfold confineFrame
  obtain ⟨hu1, hu2, hu3, hu4⟩ := hu
  split_ifs with h1 h2
  · exact h1
  · -- a move along the second axis leaves the block: reflect the second coordinate
    have hne : dest p a b c i f ≠ pos p a b c i := by
      intro he; rw [he] at h1; exact h1 ⟨hu1, hu2, hu3, hu4⟩
    have hd := (dest_cases p a b c i f).resolve_left hne
    have hd1 := mNorm_eq_one hd
    rw [gAx_sub_fst, gAx_sub_snd] at hd1
    have hfst : ((dest p a b c i f).1.val : ℤ) = (pos p a b c i).1.val := by rw [h2]
    have hout : ¬ ((dest p a b c i f).2.val ≥ y0 ∧ (dest p a b c i f).2.val ≤ y0 + 1) := by
      rintro ⟨h3, h4⟩
      exact h1 ⟨by rw [h2]; exact hu1, by rw [h2]; exact hu2, h3, h4⟩
    have hlt := (dest p a b c i f).2.isLt
    have hc1 : 1 ≤ (pos p a b c i).2.val := by omega
    have hc2 : (pos p a b c i).2.val + 1 < b := by omega
    have key := dest_flip p a b c i f (flipSecond f) qMirror (fwd_flipSecond f) mNorm_qMirror
      GFrame.qMirror_qMirror rfl (closed_qMirror a b (pos p a b c i) hc1 hc2) hiso
    have k1 := congrArg Prod.fst key
    have k2 := congrArg Prod.snd key
    simp only [gAx_sub_fst, gAx_sub_snd, qMirror] at k1 k2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · -- a move along the first axis leaves the block: reflect the first coordinate
    have hne : dest p a b c i f ≠ pos p a b c i := by
      intro he; rw [he] at h1; exact h1 ⟨hu1, hu2, hu3, hu4⟩
    have hd := (dest_cases p a b c i f).resolve_left hne
    have hd1 := mNorm_eq_one hd
    rw [gAx_sub_fst, gAx_sub_snd] at hd1
    have hfst : ((dest p a b c i f).1.val : ℤ) ≠ (pos p a b c i).1.val := by
      intro h; exact h2 (Fin.ext (by exact_mod_cast h))
    have hout : ¬ ((dest p a b c i f).1.val ≥ x0 ∧ (dest p a b c i f).1.val ≤ x0 + 1) := by
      rintro ⟨h3, h4⟩
      apply h1
      refine ⟨h3, h4, ?_, ?_⟩ <;> omega
    have hlt := (dest p a b c i f).1.isLt
    have hc1 : 1 ≤ (pos p a b c i).1.val := by omega
    have hc2 : (pos p a b c i).1.val + 1 < a := by omega
    have key := dest_flip p a b c i f (flipFirst f) xMirror (fwd_flipFirst f) mNorm_xMirror
      xMirror_xMirror rfl (closed_xMirror a b (pos p a b c i) hc1 hc2) hiso
    have k1 := congrArg Prod.fst key
    have k2 := congrArg Prod.snd key
    simp only [gAx_sub_fst, gAx_sub_snd, xMirror] at k1 k2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The policy that keeps every robot `i` in its block `blocks i`, from the base frame `f`. -/
noncomputable def confinePolicy (blocks : Fin p.robots → ℕ × ℕ) (f : GFrame) :
    Cfg p a b → Fin p.robots → GFrame :=
  fun c i => confineFrame p a b c i (blocks i).1 (blocks i).2 f

/-- **Freezing**: robots in blocks at pairwise distance at least `2` stay in their blocks for ever
once the adversary plays `confinePolicy`. -/
theorem frozen (π : ℕ → Cfg p a b → Fin p.robots → GFrame) (c0 : Cfg p a b) (T : ℕ)
    (blocks : Fin p.robots → ℕ × ℕ) (f : GFrame)
    (hvalid : ∀ i, (blocks i).1 + 1 < a ∧ (blocks i).2 + 1 < b)
    (hfar : ∀ i j, i ≠ j → ∀ v w : Fin a × Fin b, InBlock (blocks i).1 (blocks i).2 v →
      InBlock (blocks j).1 (blocks j).2 w → 2 ≤ mNorm (gAx w - gAx v))
    (hπ : ∀ t, T ≤ t → π t = confinePolicy p a b blocks f)
    (hT : ∀ i, InBlock (blocks i).1 (blocks i).2 (pos p a b (polConf p a b π c0 T) i)) :
    ∀ t, T ≤ t → ∀ i, InBlock (blocks i).1 (blocks i).2 (pos p a b (polConf p a b π c0 t) i) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact hT
  | succ t ht ih =>
    intro i
    rw [polConf_succ_pos, hπ t ht]
    refine confine_mem p a b _ i _ _ f (hvalid i).1 (hvalid i).2 (ih i) ?_
    intro j hj hle
    have := hfar i j (Ne.symm hj) _ _ (ih i) (ih j)
    omega

/-- **Every node outside the blocks is empty from the freezing round on.** -/
theorem frozen_unvisited (π : ℕ → Cfg p a b → Fin p.robots → GFrame) (c0 : Cfg p a b) (T : ℕ)
    (blocks : Fin p.robots → ℕ × ℕ) (f : GFrame)
    (hvalid : ∀ i, (blocks i).1 + 1 < a ∧ (blocks i).2 + 1 < b)
    (hfar : ∀ i j, i ≠ j → ∀ v w : Fin a × Fin b, InBlock (blocks i).1 (blocks i).2 v →
      InBlock (blocks j).1 (blocks j).2 w → 2 ≤ mNorm (gAx w - gAx v))
    (hπ : ∀ t, T ≤ t → π t = confinePolicy p a b blocks f)
    (hT : ∀ i, InBlock (blocks i).1 (blocks i).2 (pos p a b (polConf p a b π c0 T) i))
    (v : Fin a × Fin b) (hv : ∀ i, ¬ InBlock (blocks i).1 (blocks i).2 v) :
    ∀ t, T ≤ t → ∀ i, pos p a b (polConf p a b π c0 t) i ≠ v := by
  intro t ht i he
  have := frozen p a b π c0 T blocks f hvalid hfar hπ hT t ht i
  rw [he] at this
  exact hv i this

end confine

/-! ## 7. Good configurations: the adversary wins from them -/

section good

variable {col K : ℕ} (p : EgoProgram col K) (a b : ℕ)

/-- Two robots share a node (outside the model of [Rauch2021Chirality], p. 97). -/
def Tower (c : Cfg p a b) : Prop := ∃ i j, i ≠ j ∧ pos p a b c i = pos p a b c j

/-- **A good configuration**: the adversary has a policy from it under which two robots share a
node at some round, or some node is empty from some round on. -/
def Good (c : Cfg p a b) : Prop :=
  ∃ π : ℕ → Cfg p a b → Fin p.robots → GFrame,
    (∃ t, Tower p a b (polConf p a b π c t)) ∨
      ∃ v : Fin a × Fin b, ∃ T, ∀ t, T ≤ t → ∀ i, pos p a b (polConf p a b π c t) i ≠ v

/-- One fully synchronous round with the frames `F`. -/
noncomputable def stepF (c : Cfg p a b) (F : Fin p.robots → GFrame) : Cfg p a b :=
  Common.step (egoSystem a b 1 (Fin col) p.robots) (p.toAlgorithm a b 1) Set.univ F c

/-- The policy `π₁` for the first `t₀` rounds, then `π₂` (with its clock restarted). -/
def concatPol (π₁ π₂ : ℕ → Cfg p a b → Fin p.robots → GFrame) (t₀ : ℕ) :
    ℕ → Cfg p a b → Fin p.robots → GFrame :=
  fun s => if s < t₀ then π₁ s else π₂ (s - t₀)

theorem polConf_concat_le (π₁ π₂ : ℕ → Cfg p a b → Fin p.robots → GFrame) (t₀ : ℕ)
    (c : Cfg p a b) :
    ∀ s, s ≤ t₀ → polConf p a b (concatPol p a b π₁ π₂ t₀) c s = polConf p a b π₁ c s := by
  intro s
  induction s with
  | zero => intro _; rfl
  | succ s ih =>
    intro hs
    simp only [polConf]
    rw [ih (by omega)]
    simp [concatPol, show s < t₀ by omega]

theorem polConf_concat_add (π₁ π₂ : ℕ → Cfg p a b → Fin p.robots → GFrame) (t₀ : ℕ)
    (c : Cfg p a b) :
    ∀ s, polConf p a b (concatPol p a b π₁ π₂ t₀) c (t₀ + s) =
      polConf p a b π₂ (polConf p a b π₁ c t₀) s := by
  intro s
  induction s with
  | zero => exact polConf_concat_le p a b π₁ π₂ t₀ c t₀ le_rfl
  | succ s ih =>
    rw [show t₀ + (s + 1) = (t₀ + s) + 1 from rfl]
    simp only [polConf]
    rw [ih]
    simp [concatPol, show ¬ (t₀ + s < t₀) by omega]

/-- **A configuration from which the adversary can reach a good one is good.** -/
theorem good_of_reach (c : Cfg p a b) (π : ℕ → Cfg p a b → Fin p.robots → GFrame) (t₀ : ℕ)
    (h : Good p a b (polConf p a b π c t₀)) : Good p a b c := by
  obtain ⟨π₂, h⟩ := h
  refine ⟨concatPol p a b π π₂ t₀, ?_⟩
  rcases h with ⟨t, ht⟩ | ⟨v, T, hT⟩
  · exact Or.inl ⟨t₀ + t, by rw [polConf_concat_add]; exact ht⟩
  · refine Or.inr ⟨v, t₀ + T, fun t ht i => ?_⟩
    obtain ⟨s, rfl⟩ : ∃ s, t = t₀ + s := ⟨t - t₀, by omega⟩
    rw [polConf_concat_add]
    exact hT s (by omega) i

/-- A tower is good. -/
theorem good_of_tower (c : Cfg p a b) (h : Tower p a b c) : Good p a b c :=
  ⟨fun _ _ _ => ⟨0, false⟩, Or.inl ⟨0, h⟩⟩

/-- **An invariant of the adversary.**  If from every configuration of `W` (none of which has a
robot on `v`) the adversary has frames for one round that lead back into `W` or to a good
configuration, then every configuration of `W` is good. -/
theorem good_of_invariant (W : Set (Cfg p a b)) (v : Fin a × Fin b)
    (hW : ∀ c ∈ W, (∀ i, pos p a b c i ≠ v) ∧
      ∃ F : Fin p.robots → GFrame, stepF p a b c F ∈ W ∨ Good p a b (stepF p a b c F)) :
    ∀ c ∈ W, Good p a b c := by
  classical
  intro c hc
  let σ : Cfg p a b → Fin p.robots → GFrame := fun d =>
    if h : d ∈ W then Classical.choose (hW d h).2 else fun _ => ⟨0, false⟩
  let π : ℕ → Cfg p a b → Fin p.robots → GFrame := fun _ => σ
  by_cases hall : ∀ t, polConf p a b π c t ∈ W
  · exact ⟨π, Or.inr ⟨v, 0, fun t _ i => (hW _ (hall t)).1 i⟩⟩
  · push Not at hall
    obtain ⟨t1, ht1, hmin⟩ : ∃ t1, polConf p a b π c t1 ∉ W ∧
        ∀ s, s < t1 → polConf p a b π c s ∈ W :=
      ⟨Nat.find hall, Nat.find_spec hall, fun s hs => by
        have := Nat.find_min hall hs
        simpa using this⟩
    cases t1 with
    | zero => exact absurd hc ht1
    | succ s =>
      have hs := hmin s (Nat.lt_succ_self s)
      have hσ : σ (polConf p a b π c s) = Classical.choose (hW _ hs).2 := by
        simp only [σ, hs, dite_true]
      have heq : polConf p a b π c (s + 1) =
          stepF p a b (polConf p a b π c s) (Classical.choose (hW _ hs).2) := by
        rw [← hσ]
        rfl
      rcases Classical.choose_spec (hW _ hs).2 with hin | hg
      · exact absurd (heq ▸ hin) ht1
      · exact good_of_reach p a b c π (s + 1) (by rw [heq]; exact hg)

/-- The lower corner of a `2 × 2` block containing the coordinate `u` in a side of length `n`. -/
def bx (n u : ℕ) : ℕ := if u + 1 < n then u else u - 1

theorem bx_spec {n u : ℕ} (hn : 2 ≤ n) (hu : u < n) :
    bx n u ≤ u ∧ u ≤ bx n u + 1 ∧ bx n u + 1 < n := by
  unfold bx
  split_ifs <;> omega

/-- Two blocks around nodes at distance at least `6` are at distance at least `2`. -/
theorem far_aux (u1 u2 z1 z2 v1 v2 w1 w2 : ℤ)
    (h : 6 ≤ (z1 - u1).natAbs + (z2 - u2).natAbs)
    (hv1 : u1 - 1 ≤ v1 ∧ v1 ≤ u1 + 1) (hv2 : u2 - 1 ≤ v2 ∧ v2 ≤ u2 + 1)
    (hw1 : z1 - 1 ≤ w1 ∧ w1 ≤ z1 + 1) (hw2 : z2 - 1 ≤ w2 ∧ w2 ≤ z2 + 1) :
    2 ≤ (w1 - v1).natAbs + (w2 - v2).natAbs := by
  rcases Int.natAbs_eq (z1 - u1) with h1 | h1 <;> rcases Int.natAbs_eq (z2 - u2) with h2 | h2 <;>
    rcases Int.natAbs_eq (w1 - v1) with h3 | h3 <;> rcases Int.natAbs_eq (w2 - v2) with h4 | h4 <;>
    omega

/-- **Robots far apart are frozen**: if every two robots are at distance at least `6`, the
adversary confines each to a `2 × 2` block around it (`frozen`), and a node outside all the blocks
stays empty for ever. -/
theorem good_far (c : Cfg p a b) (ha2 : 2 ≤ a) (ha : 2 * p.robots < a) (hb : 2 ≤ b)
    (hfar : ∀ i j, i ≠ j → 6 ≤ mNorm (gAx (pos p a b c j) - gAx (pos p a b c i))) :
    Good p a b c := by
  classical
  let blocks : Fin p.robots → ℕ × ℕ := fun i =>
    (bx a (pos p a b c i).1.val, bx b (pos p a b c i).2.val)
  have hbx : ∀ i, bx a (pos p a b c i).1.val ≤ (pos p a b c i).1.val ∧
      (pos p a b c i).1.val ≤ bx a (pos p a b c i).1.val + 1 ∧
      bx a (pos p a b c i).1.val + 1 < a := fun i => bx_spec ha2 (pos p a b c i).1.isLt
  have hby : ∀ i, bx b (pos p a b c i).2.val ≤ (pos p a b c i).2.val ∧
      (pos p a b c i).2.val ≤ bx b (pos p a b c i).2.val + 1 ∧
      bx b (pos p a b c i).2.val + 1 < b := fun i => bx_spec hb (pos p a b c i).2.isLt
  have hvalid : ∀ i, (blocks i).1 + 1 < a ∧ (blocks i).2 + 1 < b :=
    fun i => ⟨(hbx i).2.2, (hby i).2.2⟩
  have hfar' : ∀ i j, i ≠ j → ∀ v w : Fin a × Fin b, InBlock (blocks i).1 (blocks i).2 v →
      InBlock (blocks j).1 (blocks j).2 w → 2 ≤ mNorm (gAx w - gAx v) := by
    intro i j hij v w hv hw
    have h6 := hfar i j hij
    unfold mNorm at h6 ⊢
    rw [gAx_sub_fst, gAx_sub_snd] at h6 ⊢
    obtain ⟨hv1, hv2, hv3, hv4⟩ := hv
    obtain ⟨hw1, hw2, hw3, hw4⟩ := hw
    have := hbx i; have := hby i; have := hbx j; have := hby j
    have e1 : (blocks i).1 = bx a (pos p a b c i).1.val := rfl
    have e2 : (blocks i).2 = bx b (pos p a b c i).2.val := rfl
    have e3 : (blocks j).1 = bx a (pos p a b c j).1.val := rfl
    have e4 : (blocks j).2 = bx b (pos p a b c j).2.val := rfl
    exact far_aux _ _ _ _ _ _ _ _ h6 (by omega) (by omega) (by omega) (by omega)
  have hT : ∀ i, InBlock (blocks i).1 (blocks i).2
      (pos p a b (polConf p a b (fun _ => confinePolicy p a b blocks ⟨0, false⟩) c 0) i) := by
    intro i
    exact ⟨(hbx i).1, (hbx i).2.1, (hby i).1, (hby i).2.1⟩
  let S : Finset ℕ := Finset.univ.biUnion
    (fun i : Fin p.robots => ({(blocks i).1, (blocks i).1 + 1} : Finset ℕ))
  have hS : S.card < (Finset.range a).card := by
    rw [Finset.card_range]
    calc S.card ≤ ∑ i : Fin p.robots, ({(blocks i).1, (blocks i).1 + 1} : Finset ℕ).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin p.robots, 2 := Finset.sum_le_sum (fun i _ => Finset.card_le_two)
      _ = 2 * p.robots := by simp [mul_comm]
      _ < a := ha
  obtain ⟨x, hxa, hxS⟩ := Finset.exists_mem_notMem_of_card_lt_card hS
  refine ⟨fun _ => confinePolicy p a b blocks ⟨0, false⟩,
    Or.inr ⟨(⟨x, Finset.mem_range.mp hxa⟩, ⟨0, by omega⟩), 0, ?_⟩⟩
  apply frozen_unvisited p a b _ c 0 blocks ⟨0, false⟩ hvalid hfar' (fun _ _ => rfl) hT
  intro i hin
  apply hxS
  rw [Finset.mem_biUnion]
  refine ⟨i, Finset.mem_univ _, ?_⟩
  obtain ⟨h1, h2, -, -⟩ := hin
  simp only [Finset.mem_insert, Finset.mem_singleton]
  dsimp only at h1 h2
  omega

/-- **Frozen in blocks is good**: robots in valid `2 × 2` blocks at pairwise distance `≥ 2` are
confined for ever (`frozen`), and a node outside all blocks stays empty. -/
theorem good_of_blocks (c : Cfg p a b) (blocks : Fin p.robots → ℕ × ℕ)
    (ha : 2 * p.robots < a) (hb : 1 ≤ b)
    (hvalid : ∀ i, (blocks i).1 + 1 < a ∧ (blocks i).2 + 1 < b)
    (hfar : ∀ i j, i ≠ j → ∀ v w : Fin a × Fin b, InBlock (blocks i).1 (blocks i).2 v →
      InBlock (blocks j).1 (blocks j).2 w → 2 ≤ mNorm (gAx w - gAx v))
    (hT : ∀ i, InBlock (blocks i).1 (blocks i).2 (pos p a b c i)) : Good p a b c := by
  classical
  let S : Finset ℕ := Finset.univ.biUnion
    (fun i : Fin p.robots => ({(blocks i).1, (blocks i).1 + 1} : Finset ℕ))
  have hS : S.card < (Finset.range a).card := by
    rw [Finset.card_range]
    calc S.card ≤ ∑ i : Fin p.robots, ({(blocks i).1, (blocks i).1 + 1} : Finset ℕ).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin p.robots, 2 := Finset.sum_le_sum (fun i _ => Finset.card_le_two)
      _ = 2 * p.robots := by simp [mul_comm]
      _ < a := ha
  obtain ⟨x, hxa, hxS⟩ := Finset.exists_mem_notMem_of_card_lt_card hS
  refine ⟨fun _ => confinePolicy p a b blocks ⟨0, false⟩,
    Or.inr ⟨(⟨x, Finset.mem_range.mp hxa⟩, ⟨0, by omega⟩), 0, ?_⟩⟩
  apply frozen_unvisited p a b _ c 0 blocks ⟨0, false⟩ hvalid hfar (fun _ _ => rfl) hT
  intro i hin
  apply hxS
  rw [Finset.mem_biUnion]
  refine ⟨i, Finset.mem_univ _, ?_⟩
  obtain ⟨h1, h2, -, -⟩ := hin
  simp only [Finset.mem_insert, Finset.mem_singleton]
  dsimp only at h1 h2
  omega

/-- The lower corner of the block of a coordinate `u` pointing away from `o` (ties: down). -/
def lo1 (u o : ℕ) : ℕ := if u ≤ o then u - 1 else u

/-- The lower corner of the block of a coordinate `u` pointing away from `o` (ties: up). -/
def lo2 (u o : ℕ) : ℕ := if o ≤ u then u else u - 1

theorem lo1_spec {u o n v : ℕ} (h1 : 1 ≤ u) (h2 : u + 2 ≤ n) :
    lo1 u o ≤ u ∧ u ≤ lo1 u o + 1 ∧ lo1 u o + 1 < n ∧
      (lo1 u o ≤ v → v ≤ lo1 u o + 1 →
        (u ≤ o ∧ u - 1 ≤ v ∧ v ≤ u) ∨ (o < u ∧ u ≤ v ∧ v ≤ u + 1)) := by
  unfold lo1
  split_ifs <;> omega

theorem lo2_spec {u o n v : ℕ} (h1 : 1 ≤ u) (h2 : u + 2 ≤ n) :
    lo2 u o ≤ u ∧ u ≤ lo2 u o + 1 ∧ lo2 u o + 1 < n ∧
      (lo2 u o ≤ v → v ≤ lo2 u o + 1 →
        (o ≤ u ∧ u ≤ v ∧ v ≤ u + 1) ∨ (u < o ∧ u - 1 ≤ v ∧ v ≤ u)) := by
  unfold lo2
  split_ifs <;> omega

theorem mNorm_sub_comm (u v : ℤ × ℤ) : mNorm (u - v) = mNorm (v - u) := by
  obtain ⟨x, y⟩ := u
  obtain ⟨x', y'⟩ := v
  simp only [mNorm, Prod.mk_sub_mk]
  rw [← Int.natAbs_neg (x - x'), ← Int.natAbs_neg (y - y'), neg_sub, neg_sub]

/-- Blocks pointing away from each other keep the distance of their robots. -/
theorem sep_aux (xi yi xj yj v1 v2 w1 w2 : ℕ)
    (h : 2 ≤ ((xj : ℤ) - xi).natAbs + ((yj : ℤ) - yi).natAbs)
    (hx : (xi ≤ xj ∧ xi - 1 ≤ v1 ∧ v1 ≤ xi ∧ xj ≤ w1 ∧ w1 ≤ xj + 1) ∨
      (xj < xi ∧ xi ≤ v1 ∧ v1 ≤ xi + 1 ∧ xj - 1 ≤ w1 ∧ w1 ≤ xj))
    (hy : (yi ≤ yj ∧ yi - 1 ≤ v2 ∧ v2 ≤ yi ∧ yj ≤ w2 ∧ w2 ≤ yj + 1) ∨
      (yj < yi ∧ yi ≤ v2 ∧ v2 ≤ yi + 1 ∧ yj - 1 ≤ w2 ∧ w2 ≤ yj))
    (_hxi : 1 ≤ xi) (hyi : 1 ≤ yi) (_hxj : 1 ≤ xj) (hyj : 1 ≤ yj) :
    2 ≤ ((w1 : ℤ) - v1).natAbs + ((w2 : ℤ) - v2).natAbs := by
  rcases Int.natAbs_eq ((xj : ℤ) - xi) with h1 | h1 <;>
    rcases Int.natAbs_eq ((yj : ℤ) - yi) with h2 | h2 <;>
    rcases Int.natAbs_eq ((w1 : ℤ) - v1) with h3 | h3 <;>
    rcases Int.natAbs_eq ((w2 : ℤ) - v2) with h4 | h4 <;>
    omega

/-- **Two separated robots off the walls are frozen** ([Rauch2021Chirality] Lemmas 3-5, p. 101,
made exact): two robots at distance at least `2`, both off the walls (every coordinate between `1`
and the side minus `2`), are confined to `2 × 2` blocks pointing away from each other, which stay
at distance `≥ 2`; a node outside the blocks stays empty. -/
theorem good_sep (c : Cfg p a b) (i0 j0 : Fin p.robots) (hij : i0 ≠ j0)
    (hall : ∀ k, k = i0 ∨ k = j0) (ha : 2 * p.robots < a)
    (hxi : 1 ≤ (pos p a b c i0).1.val ∧ (pos p a b c i0).1.val + 2 ≤ a)
    (hyi : 1 ≤ (pos p a b c i0).2.val ∧ (pos p a b c i0).2.val + 2 ≤ b)
    (hxj : 1 ≤ (pos p a b c j0).1.val ∧ (pos p a b c j0).1.val + 2 ≤ a)
    (hyj : 1 ≤ (pos p a b c j0).2.val ∧ (pos p a b c j0).2.val + 2 ≤ b)
    (hd : 2 ≤ mNorm (gAx (pos p a b c j0) - gAx (pos p a b c i0))) : Good p a b c := by
  classical
  set xi := (pos p a b c i0).1.val
  set yi := (pos p a b c i0).2.val
  set xj := (pos p a b c j0).1.val
  set yj := (pos p a b c j0).2.val
  let Bi : ℕ × ℕ := (lo1 xi xj, lo1 yi yj)
  let Bj : ℕ × ℕ := (lo2 xj xi, lo2 yj yi)
  let blocks : Fin p.robots → ℕ × ℕ := fun k => if k = i0 then Bi else Bj
  have bi : blocks i0 = Bi := by simp [blocks]
  have bj : blocks j0 = Bj := by simp [blocks, Ne.symm hij]
  have s1 := lo1_spec (o := xj) (v := 0) hxi.1 hxi.2
  have s2 := lo1_spec (o := yj) (v := 0) hyi.1 hyi.2
  have s3 := lo2_spec (o := xi) (v := 0) hxj.1 hxj.2
  have s4 := lo2_spec (o := yi) (v := 0) hyj.1 hyj.2
  have key : ∀ v w : Fin a × Fin b, InBlock Bi.1 Bi.2 v → InBlock Bj.1 Bj.2 w →
      2 ≤ mNorm (gAx w - gAx v) := by
    intro v w hv hw
    obtain ⟨hv1, hv2, hv3, hv4⟩ := hv
    obtain ⟨hw1, hw2, hw3, hw4⟩ := hw
    have tx := (lo1_spec (o := xj) hxi.1 hxi.2).2.2.2 hv1 hv2
    have ty := (lo1_spec (o := yj) hyi.1 hyi.2).2.2.2 hv3 hv4
    have ux := (lo2_spec (o := xi) hxj.1 hxj.2).2.2.2 hw1 hw2
    have uy := (lo2_spec (o := yi) hyj.1 hyj.2).2.2.2 hw3 hw4
    unfold mNorm at hd ⊢
    rw [gAx_sub_fst, gAx_sub_snd] at hd ⊢
    apply sep_aux xi yi xj yj _ _ _ _ hd _ _ hxi.1 hyi.1 hxj.1 hyj.1
    · rcases tx with tx | tx <;> rcases ux with ux | ux <;> omega
    · rcases ty with ty | ty <;> rcases uy with uy | uy <;> omega
  apply good_of_blocks p a b c blocks ha (by omega)
  · intro k
    rcases hall k with rfl | rfl
    · rw [bi]; exact ⟨s1.2.2.1, s2.2.2.1⟩
    · rw [bj]; exact ⟨s3.2.2.1, s4.2.2.1⟩
  · intro k l hkl v w hv hw
    rcases hall k with rfl | rfl <;> rcases hall l with rfl | rfl
    · exact absurd rfl hkl
    · rw [bi] at hv; rw [bj] at hw; exact key v w hv hw
    · rw [bj] at hv; rw [bi] at hw
      rw [mNorm_sub_comm]; exact key w v hw hv
    · exact absurd rfl hkl
  · intro k
    rcases hall k with rfl | rfl
    · rw [bi]; exact ⟨s1.1, s1.2.1, s2.1, s2.2.1⟩
    · rw [bj]; exact ⟨s3.1, s3.2.1, s4.1, s4.2.1⟩

end good

/-! ## 8. The runs of a policy are runs of the model -/

open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo

/-- **The runs of a policy from the designated start are admitted** by `model_grid_fsync_perpetual`:
they start from the start of the program, satisfy the environment (no fault; towers allowed; no
chirality) and are fully synchronous. -/
theorem polRun_admitted (alg : model_grid_fsync_perpetual.Algo) (w : GridRobotInstance)
    (π : ℕ → Cfg alg.1.program w.a w.b → Fin alg.1.program.robots → GFrame) :
    (polRun alg.1.program w.a w.b π
        (startConfig parts_grid_fsync_perpetual.start alg.1.program w 1)).conf 0 =
      startConfig parts_grid_fsync_perpetual.start alg.1.program w
        parts_grid_fsync_perpetual.visibility.range ∧
    env parts_grid_fsync_perpetual
      (polRun alg.1.program w.a w.b π
        (startConfig parts_grid_fsync_perpetual.start alg.1.program w 1)) ∧
    parts_grid_fsync_perpetual.scheduler.run
      (polRun alg.1.program w.a w.b π
        (startConfig parts_grid_fsync_perpetual.start alg.1.program w 1)) :=
  ⟨rfl, ⟨fun _ _ h => absurd h id, trivial, polRun_noFaults _ _ _ _ _, trivial, trivial, trivial⟩,
    fun _ => rfl⟩

/-- **A run of a policy with an empty node from some round on refutes `Solves`.** -/
theorem not_solves_of_unvisited (alg : model_grid_fsync_perpetual.Algo) (w : GridRobotInstance)
    (π : ℕ → Cfg alg.1.program w.a w.b → Fin alg.1.program.robots → GFrame)
    (v : Fin w.a × Fin w.b) (T : ℕ)
    (hv : ∀ t, T ≤ t → ∀ i,
      pos alg.1.program w.a w.b (polConf alg.1.program w.a w.b π
        (startConfig parts_grid_fsync_perpetual.start alg.1.program w 1) t) i ≠ v) :
    ¬ model_grid_fsync_perpetual.Solves alg w := by
  intro hsol
  obtain ⟨h0, henv, hsch⟩ := polRun_admitted alg w π
  have hg := hsol _ h0 henv hsch
  let d : CrashData (polRun alg.1.program w.a w.b π
      (startConfig parts_grid_fsync_perpetual.start alg.1.program w 1)) :=
    { crashed := ∅
      crashAt := fun _ => 0
      correct := fun t i _ => polRun_noFaults _ _ _ _ _ t i
      crashes := fun i h => absurd h (Set.notMem_empty i) }
  obtain ⟨t', ht', r, _, hr⟩ := hg.1 d (AtMostFaulty.empty 0) v T
  exact hv t' ht' r hr

end MobilityMatters.Survey.ExplorationLuminous.GridRauchLower
