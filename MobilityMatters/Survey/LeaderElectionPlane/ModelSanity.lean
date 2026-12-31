module

public import MobilityMatters.Assemble.Plane.Decision

@[expose] public section

/-!
# Leader election in the plane: the model-level sanity pair

The sanity pair of the audit #277 (hub task 378, coordinator ruling of 8 Dec 2026, item 5)
over the static-decision model `Assemble.Plane.Decision.model` (`Assemble/Plane/Decision.lean`).
The statements are for **every** axes value with `opacity = transparent` and
`visibility = unlimited` -- the two variants `disoriented` and `fat-transparent` -- so they
hold for the generated `model_disoriented` once the generator emits it on this assembler
(and for `model_fat_transparent` after the survey-data decision G1).

* **failing**: the all-same decision on the symmetric two-robot instance (`toyOrigin`,
  `toyEast2` at distance 2, admitted for point and for fat robots); and, stronger, **every**
  program fails there when the frames are `none` or `chirality`: the adversary gives the two
  robots frames centred on themselves and turned by a half-turn from each other, so their
  snapshots are equal ([Dieudonne2013Geoleader], remark after Thm 3.13 p.10: "when n = 2, it
  is impossible to elect a unique leader in a deterministic way");
* **solving**: the rule "I am the leader when the side opposite me is the strictly longest"
  on the scalene triangle `(0,0), (4,0), (0,3)` (sides 4, 3, 5), for every admissible frame
  choice: a frame scales all distances by the same unit, so every robot reads the same order
  of the sides, whatever the frames axis.

| source | Lean name | status |
|---|---|---|
| the symmetric two-robot instance is admitted | `twoWorld_admitted`, `startOk_twoWorld` | PROVED |
| failing: all-same decision | `allSame_fails` | PROVED |
| failing: every program, two robots, frames none/chirality | `every_program_fails_two` | PROVED |
| the scalene triangle is admitted | `startOk_triWorld` | PROVED |
| the longest-side rule reads the triangle's sides | `longestSide_iff` | PROVED |
| solving: longest-side rule on the scalene triangle | `longestSide_solves` | PROVED |
-/

namespace MobilityMatters.Survey.LeaderElectionPlane.ModelSanity

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Decision

noncomputable section

/-- The program that gives every robot the same answer `b`. -/
def allSame (b : Bool) (k : ℕ) : DecisionProgram where
  k := k
  elect := fun _ _ => b

/-- The symmetric two-robot start: `toyOrigin` and `toyEast2`. -/
def twoStart : Config 2 := ![toyOrigin, toyEast2]

/-- The instance of the two-robot start. -/
abbrev twoWorld : PlaneWorld := ⟨2, { start := twoStart, pattern := 0 }⟩

/-- The two robots are at distance 2. -/
theorem dist_twoStart : dist toyOrigin toyEast2 = 2 := by
  rw [EuclideanSpace.dist_eq]
  simp [toyOrigin, toyEast2, Fin.sum_univ_two]

/-- The two-robot start is admitted, for point and for fat robots. -/
theorem startOk_twoWorld (axes : PlaneAxes) : StartOk axes twoWorld.2.start := by
  refine ⟨fun i j hij => ?_, ?_⟩
  · fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | (exfalso; exact toyOrigin_ne_toyEast2 hij)
      | (exfalso; exact toyOrigin_ne_toyEast2 hij.symm)
  · cases axes.body with
    | point => trivial
    | fat =>
        intro i j hij
        fin_cases i <;> fin_cases j
        all_goals first
          | (exfalso; exact hij rfl)
          | (show 2 ≤ dist toyOrigin toyEast2; rw [dist_twoStart])
          | (show 2 ≤ dist toyEast2 toyOrigin; rw [dist_comm, dist_twoStart])

/-- The all-same program admits the two-robot instance. -/
theorem twoWorld_admitted (axes : PlaneAxes) (b : Bool) :
    (model axes).admits (allSame b 2) twoWorld := ⟨rfl, startOk_twoWorld axes⟩

/-- **Failing program**: the all-same decision does not elect on the two-robot instance. -/
theorem allSame_fails (axes : PlaneAxes) (b : Bool) :
    ¬ (model axes).Solves (allSame b 2) twoWorld :=
  not_solves_of_agreeing axes _ twoWorld le_rfl _ (framesAdmissible_compassFrame axes 2)
    (fun _ _ => rfl)


/-- The frame of the robot at `toyOrigin`: centred on it, global axes. -/
def frameWest : Frame where
  origin := toyOrigin
  scale := 1
  scale_pos := one_pos
  R := 1
  orthogonal := by simp

/-- The frame of the robot at `toyEast2`: centred on it, turned by a half-turn. -/
def frameEast : Frame where
  origin := toyEast2
  scale := 1
  scale_pos := one_pos
  R := -1
  orthogonal := by simp

/-- The adversary's frames on the two-robot instance. -/
def mirrorFrames : Fin 2 → Frame := ![frameWest, frameEast]

/-- The half-turned frames are admissible without a common compass (frames none, chirality). -/
theorem mirrorFrames_admissible (axes : PlaneAxes)
    (hfr : axes.frames = .none ∨ axes.frames = .chirality) :
    FramesAdmissible axes mirrorFrames := by
  intro i
  rcases hfr with h | h
  · rw [h]; exact Subgroup.mem_top _
  · rw [h]
    refine mem_chiralityFrames_similarity.2 ?_
    fin_cases i
    · simp [mirrorFrames, frameWest]
    · simp [mirrorFrames, frameEast, Matrix.det_neg]

/-- With unlimited visibility each of two robots sees the other. -/
theorem visibleRobots_two (c : Config 2) (i : Fin 2) :
    visibleRobots .unlimited c i = {1 - i} := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [visibleRobots, Visibility.Sees, SeesUnlimited]

/-- Each robot sits at its own origin. -/
theorem mirror_own (i : Fin 2) : (mirrorFrames i).toLocal (twoStart i) = 0 := by
  fin_cases i <;>
    simp [mirrorFrames, frameWest, frameEast, twoStart, Frame.toLocal]

/-- Each robot sees the other at the same local point. -/
theorem mirror_other : frameWest.toLocal toyEast2 = frameEast.toLocal toyOrigin := by
  ext m
  fin_cases m <;>
    simp [frameWest, frameEast, Frame.toLocal, toyOrigin, toyEast2, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]

/-- The two robots have the same snapshot. -/
theorem mirror_view (axes : PlaneAxes) (hop : axes.opacity = .transparent)
    (hvis : axes.visibility = .unlimited) (i : Fin 2) :
    decisionView axes (mirrorFrames i) twoStart i =
      decisionView axes (mirrorFrames 0) twoStart 0 := by
  simp only [decisionView, hop, hvis, PlaneVisibility.visibility, visiblePositions,
    visibleRobots_two, mirror_own]
  fin_cases i
  · rfl
  · simp [mirrorFrames, twoStart, mirror_other]

/-- **Every decision program fails on the symmetric two-robot instance**. -/
theorem every_program_fails_two (axes : PlaneAxes) (hop : axes.opacity = .transparent)
    (hvis : axes.visibility = .unlimited)
    (hfr : axes.frames = .none ∨ axes.frames = .chirality) (prog : DecisionProgram) :
    ¬ (model axes).Solves prog twoWorld := by
  refine not_solves_of_agreeing axes prog twoWorld le_rfl mirrorFrames
    (mirrorFrames_admissible axes hfr) (fun i j => ?_)
  have key : ∀ m : Fin 2, decisionOf axes prog twoStart mirrorFrames m =
      decisionOf axes prog twoStart mirrorFrames 0 := by
    intro m
    simp only [decisionOf, mirror_own, mirror_view axes hop hvis]
  exact (key i).trans (key j).symm

/-- The **longest-side rule**: a robot declares itself the leader when, for every other robot
`x` it sees, some robot `y` it sees is farther from `x` than it is itself; on three robots this
is "the side opposite me is the strictly longest". -/
def longestSide : DecisionProgram where
  k := 3
  elect := fun o s => by
    classical
    exact decide (∀ x ∈ s.erase o, ∃ y ∈ s.erase o, dist o x < dist x y)

/-- What the longest-side rule decides, in global terms: the frames do not matter. -/
theorem longestSide_iff (axes : PlaneAxes) (hop : axes.opacity = .transparent)
    (hvis : axes.visibility = .unlimited) {k : ℕ} (c : Config k) (F : Fin k → Frame)
    (i : Fin k) :
    decisionOf axes longestSide c F i ↔
      ∀ j, j ≠ i → ∃ l, l ≠ i ∧ dist (c i) (c j) < dist (c j) (c l) := by
  simp only [decisionOf, longestSide, decisionView, hop, hvis, PlaneVisibility.visibility,
    visiblePositions, Multiset.erase_cons_head, decide_eq_true_eq, Multiset.mem_map,
    Finset.mem_val, visibleRobots, Finset.mem_filter, Finset.mem_univ, true_and,
    Visibility.Sees, SeesUnlimited, and_true]
  constructor
  · intro h j hj
    obtain ⟨y, ⟨l, hl, rfl⟩, hlt⟩ := h _ ⟨j, hj, rfl⟩
    simp only [decision_dist_toLocal] at hlt
    exact ⟨l, hl, (mul_lt_mul_iff_of_pos_left (F i).scale_pos).1 hlt⟩
  · rintro h x ⟨j, hj, rfl⟩
    obtain ⟨l, hl, hlt⟩ := h j hj
    refine ⟨_, ⟨l, hl, rfl⟩, ?_⟩
    rw [decision_dist_toLocal, decision_dist_toLocal]
    exact (mul_lt_mul_iff_of_pos_left (F i).scale_pos).2 hlt

/-- The vertices of the scalene triangle. -/
def p0 : P := !₂[0, 0]
/-- The second vertex of the scalene triangle, at $(4, 0)$. -/
def p1 : P := !₂[4, 0]
/-- The third vertex of the scalene triangle, at $(0, 3)$. -/
def p2 : P := !₂[0, 3]

/-- The sides of the triangle. -/
theorem d01 : dist p0 p1 = 4 := by
  rw [EuclideanSpace.dist_eq]; simp [p0, p1, Fin.sum_univ_two]

/-- The distance from `p0` to `p2` is `3`. -/
theorem d02 : dist p0 p2 = 3 := by
  rw [EuclideanSpace.dist_eq]; simp [p0, p2, Fin.sum_univ_two]

/-- The distance from `p1` to `p2` is `5`. -/
theorem d12 : dist p1 p2 = 5 := by
  rw [EuclideanSpace.dist_eq]; simp [p1, p2, Fin.sum_univ_two]
  rw [show (4 : ℝ) ^ 2 + 3 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The scalene start: sides 4, 3 and 5. -/
def triStart : Config 3 := ![p0, p1, p2]

/-- The instance of the scalene start. -/
abbrev triWorld : PlaneWorld := ⟨3, { start := triStart, pattern := 0 }⟩

/-- The table of the distances of the scalene start. -/
theorem triStart_dist (i j : Fin 3) :
    dist (triStart i) (triStart j) =
      ![![0, 4, 3], ![4, 0, 5], ![3, 5, 0]] i j := by
  fin_cases i <;> fin_cases j <;>
    simp [triStart, d01, d02, d12, dist_comm p1 p0, dist_comm p2 p0, dist_comm p2 p1]

/-- The scalene start is admitted, for point and for fat robots. -/
theorem startOk_triWorld (axes : PlaneAxes) : StartOk axes triWorld.2.start := by
  have hd : ∀ i j : Fin 3, i ≠ j → 3 ≤ dist (triStart i) (triStart j) := by
    intro i j hij
    rw [triStart_dist]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
  refine ⟨fun i j hij => ?_, ?_⟩
  · by_contra hne
    have := hd i j hne
    rw [show triWorld.2.start = triStart from rfl] at hij
    rw [hij, dist_self] at this
    norm_num at this
  · cases axes.body with
    | point => trivial
    | fat => exact fun i j hij => le_trans (by norm_num) (hd i j hij)

/-- **Solving program**: the longest-side rule elects robot 0 on the scalene triangle. -/
theorem longestSide_solves (axes : PlaneAxes) (hop : axes.opacity = .transparent)
    (hvis : axes.visibility = .unlimited) : (model axes).Solves longestSide triWorld := by
  refine ⟨rfl, startOk_triWorld axes, fun F _ => ⟨0, ?_, fun j hj => ?_⟩⟩
  · show decisionOf axes longestSide triStart F 0
    rw [longestSide_iff axes hop hvis]
    intro j hj
    refine ⟨if j = 1 then 2 else 1, by split_ifs <;> decide, ?_⟩
    show dist (triStart 0) (triStart j) < dist (triStart j) (triStart (if j = 1 then 2 else 1))
    fin_cases j
    · exact absurd rfl hj
    · simp [triStart_dist]; norm_num
    · simp [triStart_dist]; norm_num
  · have hj' : decisionOf axes longestSide triStart F j := hj
    rw [longestSide_iff axes hop hvis] at hj'
    fin_cases j
    · rfl
    · exfalso
      obtain ⟨l, hl, h⟩ := hj' 0 (by decide)
      fin_cases l <;> simp [triStart_dist] at hl h <;> norm_num at h
    · exfalso
      obtain ⟨l, hl, h⟩ := hj' 1 (by decide)
      fin_cases l <;> simp [triStart_dist] at hl h <;> norm_num at h

end

end MobilityMatters.Survey.LeaderElectionPlane.ModelSanity
