module

public import MobilityMatters.Common.Schedule
public import MobilityMatters.Plane.Robots

@[expose] public section

/-!
# Two oblivious robots cannot gather under SSYNC

**Linkage to the survey (artifact audit, hub task 330).**  Class: a result in its own model (fixed
rotation frames, rigid moves; stronger than the survey's setting) with no bridge used by a row.
Record: `gathering/two-ssync/lower_bound/Flocchini2016Constant` ("impossible", first shown by
Suzuki–Yamashita Thm 3.1); its generated row is proved independently in the generated engine by
`Survey/Gathering/Bridge.lean` (`not_solves`), which does not import this file.  User:
`Variants/Gathering/TwoSsync.lean` (`no_gathering_ssync`), itself not reachable from the root.
This file is reachable (root import).

Suzuki and Yamashita (SIAM J. Comput. 1999, Theorem 3.1): there is no deterministic
algorithm by which two oblivious robots in the plane always gather (meet at one point)
under the semi-synchronous scheduler. Here the impossibility holds even with:

* rigid moves (every move reaches its destination),
* a common unit of distance and common chirality (both frames are rotations),
* frames that never change.

## The model

A configuration gives each robot `i : Fin 2` a point of the plane `P`. Robot `i` has a
local frame `L i`, a linear isometry. In a Look it sees the other robot at
`L i (other - self)`, in coordinates centred on itself. An algorithm `f` maps this
view to a destination in the same local coordinates. The robot then moves rigidly to
`self + (L i)⁻¹ (f view)`. An oblivious robot keeps no memory, so `f` is all there
is. In each SSYNC round the active robots look at the same configuration, then all
move.

## The adversary

Give robot `1` the frame of robot `0` turned by 180°: `L 1 = -L 0`. Write
`w = c 1 - c 0` for the vector between the robots and `g w = (L 0)⁻¹ (f (L 0 w))`.
Then
* robot `0`, if active, moves by `+ g w`,
* robot `1`, if active, moves by `- g w`,

because both see the same view. So `w` becomes `w - 2 • g w` when both move and
`w - g w` when one moves. If `w - 2 • g w ≠ 0` the adversary activates both. Otherwise
`g w = w - g w`, which is non-zero since `w ≠ 0`, and the adversary activates one robot,
alternating between them. The robots are never at the same point.
-/

namespace MobilityMatters.Theorems

open MobilityMatters.Schedule Classical

/-- The plane. -/
abbrev P := EuclideanSpace ℝ (Fin 2)

/-- The other robot. -/
def other (i : Fin 2) : Fin 2 := i.rev

/-- A deterministic oblivious algorithm: from the view (the other robot's position in
the robot's local coordinates, centred on itself) to a destination in the same local
coordinates. -/
abbrev Algorithm := P → P

/-- Fixed local frames: a linear isometry per robot (same unit of distance). -/
abbrev Frames := Fin 2 → (P ≃ₗᵢ[ℝ] P)

/-- One atomic SSYNC round: every robot in `act` looks at `c`, computes and moves
rigidly to its destination; the others stay. -/
noncomputable def step (f : Algorithm) (L : Frames) (act : Set (Fin 2)) (c : Fin 2 → P) :
    Fin 2 → P :=
  fun i => if i ∈ act then c i + (L i).symm (f (L i (c (other i) - c i))) else c i

/-- The execution of `f` from `c₀` under the round schedule `σ`. -/
noncomputable def run (f : Algorithm) (L : Frames) (σ : RoundSchedule (Fin 2))
    (c₀ : Fin 2 → P) : ℕ → Fin 2 → P
  | 0 => c₀
  | t + 1 => step f L (σ t) (run f L σ c₀ t)

/-- `f` **gathers** from `c₀` under `σ` if the two robots are at the same point at some
time. (Gathering also asks that they stay there; reaching one point is the weaker
requirement, so the impossibility below is stronger.) -/
def Gathers (f : Algorithm) (L : Frames) (σ : RoundSchedule (Fin 2)) (c₀ : Fin 2 → P) :
    Prop :=
  ∃ t, run f L σ c₀ t 0 = run f L σ c₀ t 1

/-! ## The adversary's frames -/

/-- Robot `0` keeps the frame `L₀`; robot `1` gets `L₀` turned by 180°. -/
noncomputable def mirrorFrames (L₀ : P ≃ₗᵢ[ℝ] P) : Frames :=
  ![L₀, L₀.trans (LinearIsometryEquiv.neg ℝ)]

/-- The move `g w` of robot `0` when the other robot is at `w` relative to it. -/
noncomputable def g (f : Algorithm) (L₀ : P ≃ₗᵢ[ℝ] P) (w : P) : P := L₀.symm (f (L₀ w))

/-- The vector from robot `0` to robot `1`. -/
def gap (c : Fin 2 → P) : P := c 1 - c 0

/-- Robot `0` moves by `g w`. -/
theorem step_zero (f : Algorithm) (L₀ : P ≃ₗᵢ[ℝ] P) (act : Set (Fin 2)) (c : Fin 2 → P) :
    step f (mirrorFrames L₀) act c 0 =
      if 0 ∈ act then c 0 + g f L₀ (gap c) else c 0 := by
  simp [step, mirrorFrames, other, g, gap]

/-- Robot `1` sees the same view as robot `0`, so it moves by `- g w`. -/
theorem step_one (f : Algorithm) (L₀ : P ≃ₗᵢ[ℝ] P) (act : Set (Fin 2)) (c : Fin 2 → P) :
    step f (mirrorFrames L₀) act c 1 =
      if 1 ∈ act then c 1 - g f L₀ (gap c) else c 1 := by
  simp only [step, mirrorFrames, other, g, gap]
  split_ifs
  · simp [LinearIsometryEquiv.trans_apply, sub_eq_add_neg]
  · rfl

/-- The new gap after a round, for each possible set of active robots. -/
theorem gap_step (f : Algorithm) (L₀ : P ≃ₗᵢ[ℝ] P) (act : Set (Fin 2)) (c : Fin 2 → P) :
    gap (step f (mirrorFrames L₀) act c) =
      gap c - ((if 0 ∈ act then g f L₀ (gap c) else 0) +
        (if 1 ∈ act then g f L₀ (gap c) else 0)) := by
  have h0 := step_zero f L₀ act c
  have h1 := step_one f L₀ act c
  unfold gap at *
  rw [h0, h1]
  split_ifs <;> abel

/-! ## The adversary's schedule -/

/-- The adversary: activate both robots unless that would make them meet; then activate
one, robot `0` in even rounds and robot `1` in odd rounds. -/
noncomputable def adversary (f : Algorithm) (L₀ : P ≃ₗᵢ[ℝ] P) (t : ℕ) (c : Fin 2 → P) :
    Set (Fin 2) :=
  if gap c - (2 : ℕ) • g f L₀ (gap c) ≠ 0 then Set.univ
    else {if Even t then 0 else 1}

/-- The run played against the adversary, and the schedule it produces. The schedule
in round `t` depends on the configuration at time `t` (an adaptive adversary). -/
noncomputable def advRun (f : Algorithm) (L₀ : P ≃ₗᵢ[ℝ] P) (c₀ : Fin 2 → P) :
    ℕ → Fin 2 → P
  | 0 => c₀
  | t + 1 => step f (mirrorFrames L₀) (adversary f L₀ t (advRun f L₀ c₀ t))
      (advRun f L₀ c₀ t)

noncomputable def advSchedule (f : Algorithm) (L₀ : P ≃ₗᵢ[ℝ] P) (c₀ : Fin 2 → P) :
    RoundSchedule (Fin 2) :=
  fun t => adversary f L₀ t (advRun f L₀ c₀ t)

/-- `advRun` is the execution of `f` under `advSchedule`. -/
theorem run_advSchedule (f : Algorithm) (L₀ : P ≃ₗᵢ[ℝ] P) (c₀ : Fin 2 → P) (t : ℕ) :
    run f (mirrorFrames L₀) (advSchedule f L₀ c₀) c₀ t = advRun f L₀ c₀ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run, advRun, ih, advSchedule]

/-- **The key step.** If the robots are apart, they are still apart after the
adversary's round. -/
theorem gap_ne_zero_step (f : Algorithm) (L₀ : P ≃ₗᵢ[ℝ] P) (t : ℕ) (c : Fin 2 → P)
    (hc : gap c ≠ 0) :
    gap (step f (mirrorFrames L₀) (adversary f L₀ t c) c) ≠ 0 := by
  rw [gap_step]
  by_cases h : gap c - (2 : ℕ) • g f L₀ (gap c) = 0
  · -- one robot moves: the gap becomes `w - v = v`, and `v ≠ 0` because `w ≠ 0`
    have hA : adversary f L₀ t c = {if Even t then 0 else 1} := by
      unfold adversary; simp [h]
    have hw : gap c = g f L₀ (gap c) + g f L₀ (gap c) := by
      rw [two_nsmul, sub_eq_zero] at h; exact h
    have hv : g f L₀ (gap c) ≠ 0 := by
      intro hv; apply hc; rw [hw, hv, add_zero]
    have e : gap c - g f L₀ (gap c) = g f L₀ (gap c) := by
      rw [sub_eq_iff_eq_add]; exact hw
    rw [hA]
    by_cases he : Even t
    · simp only [he, ↓reduceIte, Set.mem_singleton_iff, Fin.one_eq_zero_iff]
      simp only [OfNat.ofNat_ne_one, ↓reduceIte, add_zero]
      rw [e]; exact hv
    · simp only [he, ↓reduceIte, Set.mem_singleton_iff]
      simp only [zero_ne_one, ↓reduceIte, zero_add]
      rw [e]; exact hv
  · -- both robots move: the gap becomes `w - 2 • v`
    have hA : adversary f L₀ t c = Set.univ := by unfold adversary; simp [h]
    rw [hA]
    simp only [Set.mem_univ, ↓reduceIte]
    rwa [two_nsmul] at h

/-- The robots are never at the same point. -/
theorem advRun_apart (f : Algorithm) (L₀ : P ≃ₗᵢ[ℝ] P) (c₀ : Fin 2 → P) (h₀ : c₀ 0 ≠ c₀ 1)
    (t : ℕ) : advRun f L₀ c₀ t 0 ≠ advRun f L₀ c₀ t 1 := by
  have key : ∀ t, gap (advRun f L₀ c₀ t) ≠ 0 := by
    intro t
    induction t with
    | zero => simp only [advRun, gap]; exact sub_ne_zero.mpr (Ne.symm h₀)
    | succ t ih => exact gap_ne_zero_step f L₀ t _ ih
  intro h
  exact key t (by simp [gap, h])

/-- In every round at least one robot is active, and every robot is active in round
`t` or `t + 1`. -/
theorem mem_adversary_or_succ (f : Algorithm) (L₀ : P ≃ₗᵢ[ℝ] P) (c c' : Fin 2 → P)
    (t : ℕ) (a : Fin 2) : a ∈ adversary f L₀ t c ∨ a ∈ adversary f L₀ (t + 1) c' := by
  classical
  simp only [adversary]
  split_ifs <;> simp_all [Nat.even_add_one] <;> fin_cases a <;>
    by_cases he : Even t <;> simp_all

/-- The adversary's schedule is a legal SSYNC schedule: every round activates a
non-empty set, and every robot is activated infinitely often. -/
theorem advSchedule_isSSync (f : Algorithm) (L₀ : P ≃ₗᵢ[ℝ] P) (c₀ : Fin 2 → P) :
    IsSSync (advSchedule f L₀ c₀) := by
  classical
  refine ⟨fun t => ?_, fun a t => ?_⟩
  · simp only [advSchedule, adversary]
    split_ifs <;> first | exact Set.univ_nonempty | exact Set.singleton_nonempty _
  · rcases mem_adversary_or_succ f L₀ (advRun f L₀ c₀ t) (advRun f L₀ c₀ (t + 1)) t a with h | h
    · exact ⟨t, le_rfl, h⟩
    · exact ⟨t + 1, Nat.le_succ t, h⟩

/-! ## The adversary's frames are allowed under every assumption of the theorem -/

/-- Both frames have the same unit: they are isometries. -/
theorem mirrorFrames_isometry (L₀ : P ≃ₗᵢ[ℝ] P) (i : Fin 2) (v : P) :
    ‖mirrorFrames L₀ i v‖ = ‖v‖ := (mirrorFrames L₀ i).norm_map v

/-- Turning a frame by 180° keeps its handedness: in the plane, `-id` has determinant
`(-1)² = 1`. So if `L₀` is a rotation, both frames are, and the robots share chirality. -/
theorem det_mirror (L₀ : P ≃ₗᵢ[ℝ] P) :
    LinearMap.det ((mirrorFrames L₀ 1).toLinearEquiv : P →ₗ[ℝ] P) =
      LinearMap.det (L₀.toLinearEquiv : P →ₗ[ℝ] P) := by
  have : ((mirrorFrames L₀ 1).toLinearEquiv : P →ₗ[ℝ] P) =
      (-1 : ℝ) • (L₀.toLinearEquiv : P →ₗ[ℝ] P) := by
    ext v; simp [mirrorFrames]
  rw [this, LinearMap.det_smul, finrank_euclideanSpace_fin]
  norm_num

/-! ## The theorem -/

/-- **Two oblivious robots cannot gather under SSYNC** (Suzuki–Yamashita).

For every deterministic oblivious algorithm `f`, every frame `L₀` of robot `0` and every
start with the robots apart, there are a frame for robot `1` (the same frame turned by
180°: same unit, same chirality) and a fair SSYNC schedule under which the robots are
never at the same point, although every move is rigid. -/
theorem no_gathering_ssync (f : Algorithm) (L₀ : P ≃ₗᵢ[ℝ] P) (c₀ : Fin 2 → P)
    (h₀ : c₀ 0 ≠ c₀ 1) :
    ∃ (L : Frames) (σ : RoundSchedule (Fin 2)),
      L 0 = L₀ ∧
      (∀ i v, ‖L i v‖ = ‖v‖) ∧
      LinearMap.det ((L 1).toLinearEquiv : P →ₗ[ℝ] P) =
        LinearMap.det ((L 0).toLinearEquiv : P →ₗ[ℝ] P) ∧
      IsSSync σ ∧
      ¬ Gathers f L σ c₀ := by
  refine ⟨mirrorFrames L₀, advSchedule f L₀ c₀, rfl, mirrorFrames_isometry L₀,
    det_mirror L₀, advSchedule_isSSync f L₀ c₀, ?_⟩
  rintro ⟨t, ht⟩
  rw [run_advSchedule] at ht
  exact advRun_apart f L₀ c₀ h₀ t ht

end MobilityMatters.Theorems
