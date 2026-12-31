module

public import MobilityMatters.Basic

@[expose] public section

/-!
# Variant `gathering/crash`

Survey: `gathering/crash` — *with weak multiplicity detection and no common orientation, the
correct robots gather despite up to `n - 1` crashes*.

Source: D. Pattanayak, K. Mondal, H. Ramesh, P. S. Mandal, *Gathering of mobile robots with weak
multiplicity detection in presence of crash-faults*, J. Parallel Distrib. Comput. 123:145-155
(2019), ICDCN 2017 (`Pattanayak2019Crash`; the PDF in `MobilityMatters/papers` is the arXiv
version 1608.02432v1, whose page numbers are cited below).

## The model (own, defined in this module)

* Robots `Fin n` are points of the plane `ℂ`, unlimited visibility, transparent, anonymous,
  homogeneous, silent, **oblivious** and deterministic.
* **Weak multiplicity detection**: a robot's Look returns, for every relative position, only
  whether it holds exactly one robot or more than one — never the number (`WeakView`, the set
  form of `MobilityMatters.Common.Multiplicity.observe .weak`).  The view includes the robot's
  own position (`0`) with its flag, so a robot alone at its point sees `0` as `single` and a
  robot sharing its point sees `0` as `multi`; this is what makes a multiplicity point a
  landmark that cannot be hidden.
* **No agreement on the coordinate system**: each robot's local frame is an arbitrary similarity
  of the plane fixing the robot.  Since a view is written in the robot's own frame, an algorithm
  is the same function of the view in every frame; this is the field `Algo.hlin` (any nonzero
  complex multiplier, that is any rotation composed with any positive scaling, and no common
  unit length) together with `Algo.hconj` (**no chirality**: reflection is a frame too).  The
  translation part is normalised away because a view is a set of *relative* positions.
* **SSYNC**: a round selects a set of robots that are active; each active robot performs one
  full Look–Compute–Move cycle, the others do not move.  Moves are **non-rigid**: an active
  robot travels along the segment from its position to its destination and the schedule stops
  it at any fraction `t ∈ [0,1]` of it.  The scheduler is **fair** (`Fair`).
* **Behaviour 1 (p. 3)**: the moving robot has a progress guarantee — it either reaches its
  destination or covers at least `S`.  This is `StepMin S`; `Step` is its `S = 0` case, in
  which the scheduler may stop a robot just short of its destination.  The guarantee matters:
  with `S = 0` the scheduler can keep every robot off every occupied point, so gathering is
  impossible from *every* start, and the two-multiplicity obstruction would say nothing about
  the paper's model.  The theorem below is therefore proved for `StepMin S` with every
  `S ≥ 0`.
* **Crash faults**: at most `f` robots crash; a crashed robot never moves again but stays
  visible at its position (`StepC`, `GathersCorrect`).  Gathering is the gathering of the
  correct robots at one point, for good.
* "Legal configuration" is the paper's: at most one multiplicity point
  (`MultiplicityPoints`, `Legal`).

## Status

| paper statement (number, page) | Lean name | status |
|---|---|---|
| Thm 1 (p. 3): from a non-legal configuration no wait-free deterministic algorithm gathers all robots with weak multiplicity detection in SSYNC | `no_gathering_two_multiplicity_points_min` (with Behaviour 1, every `S ≥ 0`), `no_gathering_two_multiplicity_points_min_crash` (any crash budget `f`), and `no_gathering_two_multiplicity_points` (the `S = 0` model) | **PROVED** for the case the paper's proof reduces to: a configuration whose robots stand on exactly two multiplicity points, each holding at least two robots (`clPos`; `clPos_not_legal` says the start is not legal).  The wait-free restriction is not needed: the theorem quantifies over every algorithm of the model.  The passage from *three or more* multiplicity points to two is the paper's adversary step and is **STATED ONLY** (caveat 1) |
| the two-multiplicity configuration "is the same as having only two robots in SSYNC" (p. 3) | `viewOf_clPos` (both clusters see the same weak view, two multiplicity points), `dest_clPos_true`, `dest_clPos_false`, `dest_twoPoint` (the frame normal form: the destination is `c * w`), `sitesNe`/`sitesMin_ne` (the adversary's two sites stay apart), `clusterStepMin` | **PROVED** (this is the step that makes "the two multiplicity points behave the same as two robots" precise; the number of robots in a cluster is invisible to weak detection) |
| two robots cannot meet in SSYNC without agreement on the coordinate system (Suzuki–Yamashita 1999, cited as [17]) | `two_robots_no_gathering` (`S = 0`: `dest_twoSingles`, `view_two_zero`, `view_two_one`, `moveSite_ne`) and `two_robots_no_gathering_min` (Behaviour 1, every `S ≥ 0`: `twoStepMin`, `twoActMin_fair`, `twoRunMin_not_gathered`) | **PROVED** in both move models: the adversary stops a moving robot before it reaches the other one, and in the unique forced case (a single cluster value `c = 1` with the sites within `S`) it swaps the two robots in one round |
| Obs. 1 (p. 3): an `n-1` fault-tolerant algorithm must be wait-free | — | STATED ONLY (the paper's argument is informal: with one correct robot left, gathering is vacuous) |
| Thm 2 (p. 4): Algorithm 3 gathers the non-faulty robots from a legal initial configuration in finite time, `n ≥ 3` | — | STATED ONLY |
| Lemma 1–5 (p. 3–4): SEC lemmas, non-intersecting paths | — | STATED ONLY (not on the path of the impossibility) |
| Thm 3 (p. 6): Algorithm 5, ASYNC_IC, `⌊n/2⌋ - 2` crashes | — | STATED ONLY (other scheduler) |
| non-vacuity: a **legal** start from which some algorithm gathers in this model | `stay_gathers`, `exists_algorithm_gathers_legal` | PROVED but DEGENERATE: the `stay` algorithm gathers from a start whose robots are already at one point; a non-degenerate witness (Algorithm 3, from any legal start) is STATED ONLY |

The impossibility is a lower bound on capability only if the goal is reachable in the same model,
which is why the non-vacuity row is part of the table; it is degenerate here, and the honest
reading is that the module proves the paper's **obstruction**, not a separation with a positive
algorithm.

## Caveats

1. The paper's Theorem 1 is stated for a "non-legal configuration", that is for *three or more*
   multiplicity points as well as two.  The proof it gives (p. 3) is a two-step reduction: an
   execution that reaches one multiplicity point from three must merge them in one cycle and the
   adversary can leave one multiplicity point unactivated, and then "the configuration with only
   two multiplicity points is the same as having only two robots in SSYNC".  The module proves
   the second step and the two-multiplicity impossibility, and does not formalise the first step
   (the count of multiplicity points along an execution), where the paper's argument is informal.
2. Behaviour 1 is in the model (`StepMin S`, every `S ≥ 0`), so the impossibility is not an
   artefact of unbounded non-rigidity.  `Step` (`S = 0`) is the weaker model in which the
   scheduler can stop a robot short of any occupied point; `no_gathering_two_multiplicity_points`
   is the statement there, and `StepMin.toStep` relates the two.  The two-robot theorem is
   proved in both models: `two_robots_no_gathering` for `S = 0`, `two_robots_no_gathering_min`
   for Behaviour 1.
3. The adversary's strategy in the Behaviour-1 theorem is the paper's, made explicit: it moves
   one cluster at a time so that the moving cluster covers exactly `S` (or arrives) and lands
   off the other cluster, and in the one case where the move is forced onto the other cluster
   (`c = 1` and the sites within `S`) it lets both clusters move, which swaps them.  The paper's
   own sketch of the two-robot step does not discuss this forced case; the proof here shows it
   costs nothing.
4. Crashed robots are visible and indistinguishable from correct ones (`StepC`, `StepCmin`), as
   in the paper.  The transfer of the impossibility to the crash model is the observation that
   the crash budget `f = 0` is a legal instance, so the witness execution of the impossibility
   has no crashed robot and remains available.
5. Multiplicity detection is *weak* throughout: a view never counts.  In particular the
   impossibility does not use `Algo.hconj` (chirality would not help), and the docstring of
   `dest_twoPoint` records this.

## Survey linkage (artifact audit, hub task 334, 22 Nov 2026)

Classification: **(c) a result in its own model**, not used by any generated row. Catalogue
records `gathering/crash/lower_bound/Pattanayak2019Crash` (declaration
`Claims.gathering.obligation_lb_Pattanayak2019Crash_crash_0`), `gathering/crash/result/Pattanayak2019Crash`
(`obligation_Pattanayak2019Crash_crash_3`) and `gathering/crash-async-restricted/result/Pattanayak2019Crash`
(`obligation_Pattanayak2019Crash_crash_async_restricted_0`). The lower-bound row is discharged natively,
without this file, by `obligation_lb_Pattanayak2019Crash_crash_0_proved` in
`Survey/Gathering/CrashMultiplicityImpossible.lean`; the two result rows have no proof in the library.
What differs: this module's complex-plane SSYNC model with weak views, `Algo.hlin`/`Algo.hconj` frame
invariance and `StepMin S` versus the generated plane engine; a bridge would have to construct the
generated `RelaxedExecution` from this module's two-cluster adversary. Reachable only from the root.
-/

namespace MobilityMatters.Variants.Gathering.Crash

open ComplexConjugate
open Classical

/-- The plane.  Points are complex numbers, as in `Variants/Gathering/ByzantineSsync.lean`: a
nonzero complex multiplier is a rotation composed with a positive scaling. -/
abbrev Pt := ℂ

/-! ## What a robot sees -/

/-- The weak view of a robot: the relative positions holding exactly one robot, and those holding
more than one.  This is the set form of `MobilityMatters.Common.Multiplicity.observe .weak`; the
view is written in the robot's own frame, with the robot at the origin. -/
structure WeakView where
  /-- relative positions holding exactly one robot -/
  single : Set Pt
  /-- relative positions holding more than one robot -/
  multi : Set Pt

namespace WeakView

/-- The view `V` seen in the frame `f`. -/
def map (f : Pt → Pt) (V : WeakView) : WeakView := ⟨f '' V.single, f '' V.multi⟩

end WeakView

/-- An oblivious deterministic algorithm with weak multiplicity detection and no agreement on the
coordinate system.

`dest` maps a view written in the robot's own frame to a destination written in the same frame
(relative to the robot).  `hlin` and `hconj` say that this answer does not depend on the frame:
the adversary may give a robot any similarity of the plane fixing it (any nonzero complex
multiplier, and a reflection, since the robots have no common chirality), and the algorithm must
give the same physical destination in all of them. -/
structure Algo where
  dest : WeakView → Pt
  /-- no agreement on orientation or unit: any nonzero complex multiplier is a frame -/
  hlin : ∀ (u : Pt), u ≠ 0 → ∀ V : WeakView, dest (V.map (fun z => u * z)) = u * dest V
  /-- no chirality: a reflection is a frame -/
  hconj : ∀ V : WeakView, dest (V.map conj) = conj (dest V)

/-! ## The views of one and of two occupied positions -/

/-- The view of a robot standing on a multiplicity point, with one other multiplicity point at
relative position `w`.  Both marked positions hold several robots, as weak detection reports. -/
def twoPointView (w : Pt) : WeakView := ⟨∅, {0, w}⟩

/-- The view of a robot standing alone, with one other robot alone at relative position `w`.
Both occupied positions are single, and the view contains the robot's own position `0`: a robot
sees that nobody shares its point. -/
def twoSinglesView (w : Pt) : WeakView := ⟨{0, w}, ∅⟩

theorem map_twoPointView (u : Pt) (w : Pt) :
    (twoPointView w).map (fun z => u * z) = twoPointView (u * w) := by
  unfold WeakView.map twoPointView
  simp

theorem map_twoSinglesView (u : Pt) (w : Pt) :
    (twoSinglesView w).map (fun z => u * z) = twoSinglesView (u * w) := by
  unfold WeakView.map twoSinglesView
  simp

/-- **The frame normal form, multiplicity points.**  On a view with exactly two occupied
positions, both holding several robots, an algorithm without agreement on the coordinate system
moves the robot to a position determined by a single complex constant `c`: the destination is
`c * w`, where `w` is the other occupied relative position.

This is the step that makes the paper's sentence "the configuration with only two multiplicity
points is the same as having only two robots in SSYNC model" precise: the number of robots at the
two positions is invisible, so both clusters see the view `twoPointView`, and the symmetry of the
view forces the destination onto a similarity of the displacement.  Only `Algo.hlin` is used. -/
theorem dest_twoPoint (A : Algo) :
    ∃ c : Pt, ∀ w : Pt, w ≠ 0 → A.dest (twoPointView w) = c * w := by
  refine ⟨A.dest (twoPointView 1), fun w hw => ?_⟩
  have h := A.hlin w hw (twoPointView 1)
  rw [map_twoPointView] at h
  rw [mul_one] at h
  rw [h, mul_comm]

/-- The constant of `dest_twoPoint`: the algorithm moves a robot on a two-point multiplicity view
to `constOf A * w`, where `w` is the other occupied relative position. -/
noncomputable def constOf (A : Algo) : Pt := Classical.choose (dest_twoPoint A)

/-- The defining property of `constOf`. -/
theorem constOf_spec (A : Algo) {w : Pt} (hw : w ≠ 0) :
    A.dest (twoPointView w) = constOf A * w :=
  Classical.choose_spec (dest_twoPoint A) w hw

/-- **The frame normal form, two robots.**  The same statement for a view with exactly two
occupied positions each holding exactly one robot. -/
theorem dest_twoSingles (A : Algo) :
    ∃ c : Pt, ∀ w : Pt, w ≠ 0 → A.dest (twoSinglesView w) = c * w := by
  refine ⟨A.dest (twoSinglesView 1), fun w hw => ?_⟩
  have h := A.hlin w hw (twoSinglesView 1)
  rw [map_twoSinglesView] at h
  rw [mul_one] at h
  rw [h, mul_comm]

/-- The constant of `dest_twoSingles`: the value `c` such that two robots, each alone, are moved
to `c * w` when the other robot is at relative position `w`. -/
noncomputable def constOne (A : Algo) : Pt := Classical.choose (dest_twoSingles A)

/-- The defining property of `constOne`. -/
theorem constOne_spec (A : Algo) {w : Pt} (hw : w ≠ 0) :
    A.dest (twoSinglesView w) = constOne A * w :=
  Classical.choose_spec (dest_twoSingles A) w hw

/-! ## Configurations, multiplicity points, legal starts -/

/-- A configuration: the position of every robot. -/
abbrev Cfg (n : ℕ) := Fin n → Pt

/-- The **multiplicity points** of a configuration: the points holding at least two robots. -/
def MultiplicityPoints {n : ℕ} (pos : Cfg n) : Set Pt :=
  {p | ∃ i j, i ≠ j ∧ pos i = p ∧ pos j = p}

/-- A **legal configuration**: at most one multiplicity point. -/
def Legal {n : ℕ} (pos : Cfg n) : Prop := (MultiplicityPoints pos).Subsingleton

/-- All robots are at one point. -/
def Gathered {n : ℕ} (pos : Cfg n) : Prop := ∀ i j, pos i = pos j

/-- The **view** of robot `i`: the relative positions holding exactly one robot, and those
holding at least two (weak multiplicity detection).  The view is written in the robot's own
frame, with the robot at the origin. -/
def viewOf {n : ℕ} (pos : Cfg n) (i : Fin n) : WeakView :=
  ⟨{p | ∃! j, pos j - pos i = p},
   {p | ∃ j k, j ≠ k ∧ pos j - pos i = p ∧ pos k - pos i = p}⟩

/-! ## The executions -/

/-- One SSYNC round: the active robots move, the others do not; a move is non-rigid, so the
scheduler stops the robot at any fraction `t ∈ [0,1]` of the segment to its destination. -/
def Step {n : ℕ} (A : Algo) (act : Finset (Fin n)) (pos pos' : Cfg n) : Prop :=
  (∀ i, i ∉ act → pos' i = pos i) ∧
  (∀ i, i ∈ act →
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ pos' i = pos i + (t : Pt) * A.dest (viewOf pos i))

/-- The scheduler is **fair**: every robot is active in infinitely many rounds. -/
def Fair {n : ℕ} (act : ℕ → Finset (Fin n)) : Prop := ∀ i R, ∃ r, R ≤ r ∧ i ∈ act r

/-- The algorithm `A` gathers from the start `pos0`: in every fair SSYNC execution every robot
reaches one point, and stays there. -/
def GathersFrom {n : ℕ} (A : Algo) (pos0 : Cfg n) : Prop :=
  ∀ (pos : ℕ → Cfg n) (act : ℕ → Finset (Fin n)), pos 0 = pos0 →
    (∀ r, Step A (act r) (pos r) (pos (r + 1))) → Fair act →
    ∃ T, ∀ t, T ≤ t → Gathered (pos t)

/-- One SSYNC round with **crash faults**: the robots in `crash` never move, are still seen by
the others, and are indistinguishable from correct robots. -/
def StepC {n : ℕ} (A : Algo) (crash act : Finset (Fin n)) (pos pos' : Cfg n) : Prop :=
  (∀ i, i ∈ crash → pos' i = pos i) ∧
  (∀ i, i ∉ act → pos' i = pos i) ∧
  (∀ i, i ∈ act → i ∉ crash →
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ pos' i = pos i + (t : Pt) * A.dest (viewOf pos i))

/-- The algorithm `A` gathers the **correct** robots with at most `f` crashes from `pos0`:
whatever the crashed set (of size at most `f`), in every fair execution the correct robots
reach one point and stay there. -/
def GathersCorrect {n : ℕ} (A : Algo) (f : ℕ) (pos0 : Cfg n) : Prop :=
  ∀ crash : Finset (Fin n), crash.card ≤ f → ∀ (pos : ℕ → Cfg n) (act : ℕ → Finset (Fin n)),
    pos 0 = pos0 → (∀ r, StepC A crash (act r) (pos r) (pos (r + 1))) → Fair act →
    ∃ T, ∀ t, T ≤ t → ∀ i j, i ∉ crash → j ∉ crash → pos t i = pos t j

/-- A run without crashes is a run of the crash model with the empty crashed set. -/
theorem Step.toStepC {n : ℕ} {A : Algo} {act : Finset (Fin n)} {pos pos' : Cfg n}
    (h : Step A act pos pos') : StepC A ∅ act pos pos' :=
  ⟨fun _ hi => absurd hi (Finset.notMem_empty _), h.1, fun i hi _ => h.2 i hi⟩

/-! ## Robots in two clusters

A configuration in which every robot stands on one of two points, each holding at least two
robots: the paper's configuration with exactly two multiplicity points. -/

/-- The position of robot `i` in the configuration with the two clusters at `p.1` (`cl i = true`)
and `p.2`. -/
noncomputable def clPos {n : ℕ} (cl : Fin n → Bool) (p : Pt × Pt) : Cfg n :=
  fun i => if cl i then p.1 else p.2

/-- The active set of the round `r`: the `true` cluster when `r` is even, the `false` cluster
when `r` is odd. -/
noncomputable def clAct {n : ℕ} (cl : Fin n → Bool) (r : ℕ) : Finset (Fin n) :=
  if r % 2 = 0 then Finset.univ.filter (fun i => cl i = true)
  else Finset.univ.filter (fun i => cl i = false)

/-- Robots of the same cluster are at the same position. -/
theorem clPos_eq {n : ℕ} (cl : Fin n → Bool) (p : Pt × Pt) {i j : Fin n} (h : cl j = cl i) :
    clPos cl p j = clPos cl p i := by
  simp only [clPos, h]

/-- Robots of the `true` cluster stand at `p.1`. -/
theorem clPos_true {n : ℕ} (cl : Fin n → Bool) (p : Pt × Pt) {a : Fin n} (ha : cl a = true) :
    clPos cl p a = p.1 := by simp [clPos, ha]

/-- Robots of the `false` cluster stand at `p.2`. -/
theorem clPos_false {n : ℕ} (cl : Fin n → Bool) (p : Pt × Pt) {a : Fin n} (ha : cl a = false) :
    clPos cl p a = p.2 := by simp [clPos, ha]

/-- Each cluster holds at least two robots, so every robot has a partner in its own cluster. -/
theorem exists_cluster_partner {n : ℕ} (cl : Fin n → Bool)
    (h2 : ∀ d : Bool, ∃ i j, i ≠ j ∧ cl i = d ∧ cl j = d) (j : Fin n) :
    ∃ k, k ≠ j ∧ cl k = cl j := by
  obtain ⟨i₁, i₂, hne, hi₁, hi₂⟩ := h2 (cl j)
  by_cases h : j = i₁
  · exact ⟨i₂, by rw [h]; exact hne.symm, hi₂⟩
  · exact ⟨i₁, fun e => h e.symm, hi₁⟩

/-- In a two-cluster configuration no relative position holds exactly one robot: a robot's own
cluster looks like a multiplicity point at `0`, the other cluster like one multiplicity point. -/
theorem viewOf_clPos_single {n : ℕ} (cl : Fin n → Bool) (p : Pt × Pt)
    (h2 : ∀ d : Bool, ∃ i j, i ≠ j ∧ cl i = d ∧ cl j = d) (i : Fin n) :
    (viewOf (clPos cl p) i).single = ∅ := by
  ext q
  simp only [viewOf, Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq]
  rintro ⟨j, hj, huniq⟩
  obtain ⟨k, hk, hclk⟩ := exists_cluster_partner cl h2 j
  exact hk (huniq k (by simp only []; rw [clPos_eq cl p hclk]; exact hj))

/-- The relative positions holding several robots in a two-cluster configuration: `0` (the robot's
own cluster) and the relative position of the other cluster. -/
theorem viewOf_clPos_multi {n : ℕ} (cl : Fin n → Bool) (p : Pt × Pt)
    (h2 : ∀ d : Bool, ∃ i j, i ≠ j ∧ cl i = d ∧ cl j = d) (i : Fin n) :
    (viewOf (clPos cl p) i).multi = {0, (if cl i then p.2 - p.1 else p.1 - p.2)} := by
  ext q
  simp only [viewOf, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, _, hjk, hqj, _⟩
    rw [← hqj]
    by_cases hci : cl i = true
    · by_cases hcj : cl j = true
      · left
        rw [clPos_true cl p hci, clPos_true cl p hcj]
        exact sub_self _
      · right
        have hcj' : cl j = false := by simpa using hcj
        rw [clPos_true cl p hci, clPos_false cl p hcj']
        simp [hci]
    · have hci' : cl i = false := by simpa using hci
      by_cases hcj : cl j = true
      · right
        rw [clPos_false cl p hci', clPos_true cl p hcj]
        simp [hci]
      · left
        have hcj' : cl j = false := by simpa using hcj
        rw [clPos_false cl p hci', clPos_false cl p hcj']
        exact sub_self _
  · intro hq
    by_cases hci : cl i = true
    · have hw : (if cl i then p.2 - p.1 else p.1 - p.2) = p.2 - p.1 := by simp [hci]
      rw [hw] at hq
      rcases hq with hq | hq
      · obtain ⟨k, hk, hclk⟩ := exists_cluster_partner cl h2 i
        refine ⟨i, k, Ne.symm hk, ?_, ?_⟩
        · rw [hq, clPos_true cl p hci]
          exact sub_self _
        · rw [clPos_eq cl p hclk, hq, clPos_true cl p hci]
          exact sub_self _
      · obtain ⟨j, k, hjk, hj, hk⟩ := h2 false
        refine ⟨j, k, hjk, ?_, ?_⟩
        · rw [hq, clPos_true cl p hci, clPos_false cl p hj]
        · rw [hq, clPos_true cl p hci, clPos_false cl p hk]
    · have hci' : cl i = false := by simpa using hci
      have hw : (if cl i then p.2 - p.1 else p.1 - p.2) = p.1 - p.2 := by simp [hci]
      rw [hw] at hq
      rcases hq with hq | hq
      · obtain ⟨k, hk, hclk⟩ := exists_cluster_partner cl h2 i
        refine ⟨i, k, Ne.symm hk, ?_, ?_⟩
        · rw [hq, clPos_false cl p hci']
          exact sub_self _
        · rw [clPos_eq cl p hclk, hq, clPos_false cl p hci']
          exact sub_self _
      · obtain ⟨j, k, hjk, hj, hk⟩ := h2 true
        refine ⟨j, k, hjk, ?_, ?_⟩
        · rw [hq, clPos_false cl p hci', clPos_true cl p hj]
        · rw [hq, clPos_false cl p hci', clPos_true cl p hk]

/-- **The weak view of a robot in a two-cluster configuration** is the two-point view: itself on
a multiplicity point (`0`), the other cluster at the relative position of the two cluster sites,
and nothing else.  The number of robots in each cluster is invisible. -/
theorem viewOf_clPos {n : ℕ} (cl : Fin n → Bool) (p : Pt × Pt)
    (h2 : ∀ d : Bool, ∃ i j, i ≠ j ∧ cl i = d ∧ cl j = d) (i : Fin n) :
    viewOf (clPos cl p) i = twoPointView (if cl i then p.2 - p.1 else p.1 - p.2) := by
  have h1 := viewOf_clPos_single cl p h2 i
  have h2' := viewOf_clPos_multi cl p h2 i
  simp only [twoPointView]
  rw [← h1, ← h2']

/-- **The destination of a robot in the `true` cluster.**  By the frame normal form it lies on
the line of the two cluster sites, at the fraction `constOf A` of the displacement to the other
cluster: all robots of a cluster have the same destination. -/
theorem dest_clPos_true {n : ℕ} (A : Algo) (cl : Fin n → Bool) (p : Pt × Pt) (hp : p.1 ≠ p.2)
    (h2 : ∀ d : Bool, ∃ i j, i ≠ j ∧ cl i = d ∧ cl j = d) {i : Fin n} (hci : cl i = true) :
    A.dest (viewOf (clPos cl p) i) = constOf A * (p.2 - p.1) := by
  rw [viewOf_clPos cl p h2 i]
  have hw : (if cl i then p.2 - p.1 else p.1 - p.2) = p.2 - p.1 := by simp [hci]
  rw [hw]
  exact constOf_spec A (sub_ne_zero.mpr (Ne.symm hp))

/-- The destination of a robot in the `false` cluster. -/
theorem dest_clPos_false {n : ℕ} (A : Algo) (cl : Fin n → Bool) (p : Pt × Pt) (hp : p.1 ≠ p.2)
    (h2 : ∀ d : Bool, ∃ i j, i ≠ j ∧ cl i = d ∧ cl j = d) {i : Fin n} (hci : cl i = false) :
    A.dest (viewOf (clPos cl p) i) = constOf A * (p.1 - p.2) := by
  rw [viewOf_clPos cl p h2 i]
  have hw : (if cl i then p.2 - p.1 else p.1 - p.2) = p.1 - p.2 := by simp [hci]
  rw [hw]
  exact constOf_spec A (sub_ne_zero.mpr hp)

/-! ## The adversary of the impossibility

The scheduler moves one cluster at a time and stops every moving robot at a fixed fraction
`stopFrac` of its way, chosen so that the cluster never lands on the other cluster.  This is the
argument the paper invokes at the end of the proof of its Theorem 1: the two multiplicity points
behave exactly like two robots in SSYNC, and two robots cannot meet. -/

/-- The fraction of its move at which the scheduler stops a moving cluster.  `1/2` is the
midpoint between the two clusters, and `c = 2` would make that midpoint the other cluster, so
that case is stopped at `1/4` instead. -/
noncomputable def stopFrac (c : Pt) : ℝ := if c = 2 then 1 / 4 else 1 / 2

theorem stopFrac_nonneg (c : Pt) : 0 ≤ stopFrac c := by
  unfold stopFrac
  split_ifs <;> norm_num

theorem stopFrac_le_one (c : Pt) : stopFrac c ≤ 1 := by
  unfold stopFrac
  split_ifs <;> norm_num

/-- The stop is never the whole way to the destination: the moving cluster does not land on the
other cluster. -/
theorem stopFrac_mul_ne_one (c : Pt) : (stopFrac c : Pt) * c ≠ 1 := by
  unfold stopFrac
  split_ifs with h
  · intro hc
    rw [h] at hc
    norm_num at hc
  · intro hc
    have hcast : ((1 / 2 : ℝ) : Pt) = (1 / 2 : Pt) := by norm_num
    rw [hcast] at hc
    exact h (by linear_combination (2 : Pt) * hc)

/-- The position a cluster is moved to: the fraction `stopFrac c` of the way from the site `s` to
the destination `s + c * (o - s)` that the algorithm gives it, the other cluster being at `o`. -/
noncomputable def moveSite (c : Pt) (s o : Pt) : Pt := s + (stopFrac c : Pt) * (c * (o - s))

/-- **A cluster is never moved onto the other cluster.**  This is the whole adversary: the
fraction of the move is never the one that reaches the destination. -/
theorem moveSite_ne (c s o : Pt) (h : s ≠ o) : moveSite c s o ≠ o := by
  intro heq
  have h2 : moveSite c s o = s + (o - s) := by rw [heq]; ring
  have h1 : (stopFrac c : Pt) * (c * (o - s)) = o - s := add_left_cancel h2
  have hd : o - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have h3 : ((stopFrac c : Pt) * c - 1) * (o - s) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact stopFrac_mul_ne_one c (sub_eq_zero.mp h4)
  · exact hd h4

/-- The two cluster sites after `r` rounds: the `true` cluster moves on even rounds, the `false`
cluster on odd rounds. -/
noncomputable def sites (c : Pt) (a b : Pt) : ℕ → Pt × Pt
  | 0 => (a, b)
  | r + 1 =>
      if r % 2 = 0 then
        (moveSite c (sites c a b r).1 (sites c a b r).2, (sites c a b r).2)
      else
        ((sites c a b r).1, moveSite c (sites c a b r).2 (sites c a b r).1)

/-- **The two clusters stay apart.**  From two distinct sites the adversary never brings the
clusters together: at every round there are still two distinct sites. -/
theorem sites_ne (c a b : Pt) (hab : a ≠ b) : ∀ r, (sites c a b r).1 ≠ (sites c a b r).2 := by
  intro r
  induction r with
  | zero => simpa [sites] using hab
  | succ r ih =>
      simp only [sites]
      split_ifs with h
      · exact moveSite_ne c _ _ ih
      · exact fun heq => moveSite_ne c _ _ (Ne.symm ih) heq.symm

/-- The adversary's run: the configuration after `r` rounds, every robot on the site of its
cluster. -/
noncomputable def clusterRun {n : ℕ} (A : Algo) (cl : Fin n → Bool) (a b : Pt) : ℕ → Cfg n :=
  fun r => clPos cl (sites (constOf A) a b r)

/-- The active set of a round: exactly one cluster, and the robot's membership is decided by its
cluster. -/
theorem mem_clAct {n : ℕ} (cl : Fin n → Bool) (r : ℕ) (hpar : r % 2 = 0) (i : Fin n) :
    i ∈ clAct cl r ↔ cl i = true := by
  simp [clAct, hpar]

theorem mem_clAct_odd {n : ℕ} (cl : Fin n → Bool) (r : ℕ) (hpar : r % 2 ≠ 0) (i : Fin n) :
    i ∈ clAct cl r ↔ cl i = false := by
  simp [clAct, hpar]

/-- **One round of the adversary's run.**  The moving cluster's robots are all stopped at the
same site, which is not the other cluster's site; the other cluster does not move. -/
theorem clusterStep {n : ℕ} (A : Algo) (cl : Fin n → Bool) (a b : Pt) (hab : a ≠ b)
    (hcl : ∀ d : Bool, ∃ i j, i ≠ j ∧ cl i = d ∧ cl j = d) (r : ℕ) :
    Step A (clAct cl r) (clusterRun A cl a b r) (clusterRun A cl a b (r + 1)) := by
  have hp : (sites (constOf A) a b r).1 ≠ (sites (constOf A) a b r).2 :=
    sites_ne (constOf A) a b hab r
  by_cases hpar : r % 2 = 0
  · have hnext : sites (constOf A) a b (r + 1) =
        (moveSite (constOf A) (sites (constOf A) a b r).1 (sites (constOf A) a b r).2,
         (sites (constOf A) a b r).2) := by simp [sites, hpar]
    refine ⟨?_, ?_⟩
    · intro i hi
      have hfalse : cl i = false := by
        cases hc : cl i with
        | false => rfl
        | true => exact absurd ((mem_clAct cl r hpar i).mpr hc) hi
      show clPos cl (sites (constOf A) a b (r + 1)) i = clPos cl (sites (constOf A) a b r) i
      rw [hnext, clPos_false cl _ hfalse, clPos_false cl _ hfalse]
    · intro i hi
      have htrue : cl i = true := (mem_clAct cl r hpar i).mp hi
      refine ⟨stopFrac (constOf A), stopFrac_nonneg _, stopFrac_le_one _, ?_⟩
      have hdest := dest_clPos_true A cl (sites (constOf A) a b r) hp hcl htrue
      show clPos cl (sites (constOf A) a b (r + 1)) i
          = clPos cl (sites (constOf A) a b r) i
            + (stopFrac (constOf A) : Pt) *
                A.dest (viewOf (clPos cl (sites (constOf A) a b r)) i)
      rw [hdest, clPos_true cl _ htrue, clPos_true cl _ htrue, hnext]
      simp [moveSite]
  · have hodd : r % 2 = 1 := by omega
    have hnext : sites (constOf A) a b (r + 1) =
        ((sites (constOf A) a b r).1,
         moveSite (constOf A) (sites (constOf A) a b r).2 (sites (constOf A) a b r).1) := by
      simp [sites, hpar]
    refine ⟨?_, ?_⟩
    · intro i hi
      have htrue : cl i = true := by
        cases hc : cl i with
        | true => rfl
        | false => exact absurd ((mem_clAct_odd cl r hpar i).mpr hc) hi
      show clPos cl (sites (constOf A) a b (r + 1)) i = clPos cl (sites (constOf A) a b r) i
      rw [hnext, clPos_true cl _ htrue, clPos_true cl _ htrue]
    · intro i hi
      have hfalse : cl i = false := (mem_clAct_odd cl r hpar i).mp hi
      refine ⟨stopFrac (constOf A), stopFrac_nonneg _, stopFrac_le_one _, ?_⟩
      have hdest := dest_clPos_false A cl (sites (constOf A) a b r) hp hcl hfalse
      show clPos cl (sites (constOf A) a b (r + 1)) i
          = clPos cl (sites (constOf A) a b r) i
            + (stopFrac (constOf A) : Pt) *
                A.dest (viewOf (clPos cl (sites (constOf A) a b r)) i)
      rw [hdest, clPos_false cl _ hfalse, clPos_false cl _ hfalse, hnext]
      simp [moveSite]

/-- **The adversary's schedule is fair**: every robot is active infinitely often, because its
cluster is active every second round. -/
theorem clAct_fair {n : ℕ} (cl : Fin n → Bool) : Fair (clAct cl) := by
  intro i R
  cases hc : cl i with
  | true =>
      refine ⟨2 * R, by omega, ?_⟩
      rw [mem_clAct cl (2 * R) (by omega) i]
      exact hc
  | false =>
      refine ⟨2 * R + 1, by omega, ?_⟩
      rw [mem_clAct_odd cl (2 * R + 1) (by omega) i]
      exact hc

/-- **The adversary's run never gathers.**  At every round the two clusters are at two distinct
sites, so not all robots are at one point. -/
theorem clusterRun_not_gathered {n : ℕ} (A : Algo) (cl : Fin n → Bool) (a b : Pt) (hab : a ≠ b)
    (hcl : ∀ d : Bool, ∃ i j, i ≠ j ∧ cl i = d ∧ cl j = d) (r : ℕ) :
    ¬ Gathered (clusterRun A cl a b r) := by
  obtain ⟨i, _, _, hi, _⟩ := hcl true
  obtain ⟨j, _, _, hj, _⟩ := hcl false
  have hp := sites_ne (constOf A) a b hab r
  intro hg
  have h1 : clusterRun A cl a b r i = (sites (constOf A) a b r).1 := by
    simp [clusterRun, clPos_true cl _ hi]
  have h2 : clusterRun A cl a b r j = (sites (constOf A) a b r).2 := by
    simp [clusterRun, clPos_false cl _ hj]
  have := hg i j
  rw [h1, h2] at this
  exact hp this

/-- The hypothesis of the impossibility is satisfiable: four robots, two at each of the two
sites.  So the statement is not a statement about an empty set of configurations. -/
theorem four_robots_two_clusters :
    ∀ d : Bool, ∃ i j : Fin 4, i ≠ j ∧ (fun i : Fin 4 => decide ((i : ℕ) < 2)) i = d ∧
      (fun i : Fin 4 => decide ((i : ℕ) < 2)) j = d := by
  intro d
  cases d
  · exact ⟨2, 3, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

/-- **Theorem 1 of the paper, two-multiplicity case.**  Consider a configuration whose robots
stand on exactly two points, each holding at least two robots: the configuration has two
multiplicity points, so it is not legal.  No deterministic algorithm with weak multiplicity
detection gathers all robots from it in SSYNC without agreement on the coordinate system: the
scheduler has a fair execution in which the two clusters are never at the same point.

Pattanayak, Mondal, Ramesh and Mandal, Theorem 1 (p. 3); the proof is the argument the paper
cites, made explicit: two multiplicity points with weak detection behave like two robots, and the
scheduler stops every moving cluster before it reaches the other one. -/
theorem no_gathering_two_multiplicity_points {n : ℕ} (A : Algo) (cl : Fin n → Bool)
    (a b : Pt) (hab : a ≠ b) (hcl : ∀ d : Bool, ∃ i j, i ≠ j ∧ cl i = d ∧ cl j = d) :
    ¬ GathersFrom A (clPos cl (a, b)) := by
  intro hg
  obtain ⟨T, hT⟩ := hg (clusterRun A cl a b) (clAct cl) rfl
    (clusterStep A cl a b hab hcl) (clAct_fair cl)
  exact clusterRun_not_gathered A cl a b hab hcl T (hT T le_rfl)

/-- The start of the impossibility is **not a legal configuration**: `a` and `b` are two distinct
multiplicity points. -/
theorem clPos_not_legal {n : ℕ} (cl : Fin n → Bool) (a b : Pt) (hab : a ≠ b)
    (hcl : ∀ d : Bool, ∃ i j, i ≠ j ∧ cl i = d ∧ cl j = d) : ¬ Legal (clPos cl (a, b)) := by
  intro hleg
  obtain ⟨i, k, hik, hi, hk⟩ := hcl true
  obtain ⟨i', k', hi'k', hi', hk'⟩ := hcl false
  have ha : a ∈ MultiplicityPoints (clPos cl (a, b)) :=
    ⟨i, k, hik, by simpa using clPos_true cl (a, b) hi,
     by simpa using clPos_true cl (a, b) hk⟩
  have hb : b ∈ MultiplicityPoints (clPos cl (a, b)) :=
    ⟨i', k', hi'k', by simpa using clPos_false cl (a, b) hi',
     by simpa using clPos_false cl (a, b) hk'⟩
  exact hab (hleg ha hb)

/-- **Theorem 1 in the crash model.**  With at most `f` crashes, for any `f`, no deterministic
algorithm gathers the correct robots from a configuration with two multiplicity points: the crash
budget `f = 0` is one of its instances, and the adversary's fair run of
theorem `no_gathering_two_multiplicity_points` has no crashed robot. -/
theorem no_gathering_two_multiplicity_points_crash {n : ℕ} (A : Algo) (f : ℕ)
    (cl : Fin n → Bool) (a b : Pt) (hab : a ≠ b)
    (hcl : ∀ d : Bool, ∃ i j, i ≠ j ∧ cl i = d ∧ cl j = d) :
    ¬ GathersCorrect A f (clPos cl (a, b)) := by
  intro hg
  refine no_gathering_two_multiplicity_points A cl a b hab hcl ?_
  intro pos act h0 hstep hfair
  obtain ⟨T, hT⟩ := hg ∅ (by simp) pos act h0 (fun r => Step.toStepC (hstep r)) hfair
  exact ⟨T, fun t ht i j => hT t ht i j (by simp) (by simp)⟩

/-! ## The paper's Behaviour 1: a minimum step

The model `Step` above lets the scheduler stop a moving robot anywhere on its segment, which is
stronger than the paper's model: on p. 3 the paper's **Behaviour 1** says that a non-faulty robot
whose destination is less than `S` away reaches it, and otherwise covers at least `S`.  That
progress guarantee is what makes gathering possible at all (a robot that could always be stopped
just short could never join a multiplicity point), and it is part of the model of the paper's
Theorem 2.  `StepMin S` is that model; `StepMin 0` is `Step` up to the trivial disjunct.

The impossibility below is proved for `StepMin S` with **every** `S ≥ 0`, so it holds in the
paper's model and not merely in the degenerate one. -/

/-- One SSYNC round with the paper's Behaviour 1 (p. 3): an active robot either reaches its
destination or covers at least `S`. -/
def StepMin {n : ℕ} (S : ℝ) (A : Algo) (act : Finset (Fin n)) (pos pos' : Cfg n) : Prop :=
  (∀ i, i ∉ act → pos' i = pos i) ∧
  ∀ i, i ∈ act →
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (t = 1 ∨ S ≤ t * ‖A.dest (viewOf pos i)‖) ∧
      pos' i = pos i + (t : Pt) * A.dest (viewOf pos i)

/-- Without the progress guarantee, a `StepMin` round is a `Step` round. -/
theorem StepMin.toStep {n : ℕ} {S : ℝ} {A : Algo} {act : Finset (Fin n)} {pos pos' : Cfg n}
    (h : StepMin S A act pos pos') : Step A act pos pos' := by
  refine ⟨h.1, fun i hi => ?_⟩
  obtain ⟨t, h0, h1, -, hpos⟩ := h.2 i hi
  exact ⟨t, h0, h1, hpos⟩

/-- The algorithm gathers from the start in the model with minimum step `S`. -/
def GathersFromMin {n : ℕ} (A : Algo) (S : ℝ) (pos0 : Cfg n) : Prop :=
  ∀ (pos : ℕ → Cfg n) (act : ℕ → Finset (Fin n)), pos 0 = pos0 →
    (∀ r, StepMin S A (act r) (pos r) (pos (r + 1))) → Fair act →
    ∃ T, ∀ t, T ≤ t → Gathered (pos t)

/-- The fraction of a cluster move before the progress guarantee is enforced: the whole move if
the destination is within `S`, and otherwise the fraction that covers exactly `S`. -/
noncomputable def stopRaw (c : Pt) (S d : ℝ) : ℝ :=
  if ‖c‖ * d ≤ S then 1 else S / (‖c‖ * d)

theorem stopRaw_nonneg (c : Pt) (S d : ℝ) (hS : 0 ≤ S) : 0 ≤ stopRaw c S d := by
  unfold stopRaw
  split_ifs with h1
  · norm_num
  · have hpos : 0 < ‖c‖ * d := by linarith [not_le.mp h1]
    exact div_nonneg hS (le_of_lt hpos)

theorem stopRaw_le_one (c : Pt) (S d : ℝ) (hS : 0 ≤ S) : stopRaw c S d ≤ 1 := by
  unfold stopRaw
  split_ifs with h1
  · exact le_rfl
  · have hpos : 0 < ‖c‖ * d := by linarith [not_le.mp h1]
    rw [div_le_one hpos]
    linarith [not_le.mp h1]

/-- Behaviour 1 for the scheduler's choice: the robot arrives, or it covers at least `S`. -/
theorem stopRaw_progress (c : Pt) (S d : ℝ) (hS : 0 ≤ S) :
    stopRaw c S d = 1 ∨ S ≤ stopRaw c S d * (‖c‖ * d) := by
  unfold stopRaw
  split_ifs with h1
  · exact Or.inl rfl
  · right
    have hpos : 0 < ‖c‖ * d := by linarith [not_le.mp h1]
    rw [div_mul_cancel₀ _ (ne_of_gt hpos)]

/-- `stopRaw` is the whole move exactly when the destination is within `S`. -/
theorem stopRaw_eq_one_iff (c : Pt) (S d : ℝ) (hS : 0 ≤ S) :
    stopRaw c S d = 1 ↔ ‖c‖ * d ≤ S := by
  unfold stopRaw
  split_ifs with h1
  · exact ⟨fun _ => h1, fun _ => rfl⟩
  · constructor
    · intro h
      have hpos : 0 < ‖c‖ * d := by linarith [not_le.mp h1]
      rw [div_eq_one_iff_eq (ne_of_gt hpos)] at h
      exact absurd h.symm (Ne.symm (ne_of_lt (not_le.mp h1)))
    · intro h
      exact absurd h h1

/-- The fraction of its move at which the scheduler stops a moving cluster, under Behaviour 1.
It is `stopRaw`, except that a fraction that would land the cluster exactly on the other one is
replaced by the whole move: in that case the algorithm sends the cluster onto the other one and
the scheduler lets it arrive, which is what `mustSwap` below uses.  The test for that fraction
is written with the real and imaginary parts so that it decides a real equation. -/
noncomputable def stopT (c : Pt) (S d : ℝ) : ℝ :=
  if c.im = 0 ∧ c.re * stopRaw c S d = 1 then 1 else stopRaw c S d

theorem stopT_nonneg (c : Pt) (S d : ℝ) (hS : 0 ≤ S) : 0 ≤ stopT c S d := by
  unfold stopT
  split_ifs with h
  · norm_num
  · exact stopRaw_nonneg c S d hS

theorem stopT_le_one (c : Pt) (S d : ℝ) (hS : 0 ≤ S) : stopT c S d ≤ 1 := by
  unfold stopT
  split_ifs with h
  · exact le_rfl
  · exact stopRaw_le_one c S d hS

theorem stopT_progress (c : Pt) (S d : ℝ) (hS : 0 ≤ S) :
    stopT c S d = 1 ∨ S ≤ stopT c S d * (‖c‖ * d) := by
  unfold stopT
  split_ifs with h
  · exact Or.inl rfl
  · exact stopRaw_progress c S d hS

/-- **The stopped cluster does not land on the other one**, unless the algorithm sends it exactly
there and the distance is within the minimum step (the case the scheduler handles by moving both
clusters). -/
theorem stopT_mul_ne_one (c : Pt) (S d : ℝ) (hS : 0 ≤ S) (h : ¬ (c = 1 ∧ d ≤ S)) :
    (stopT c S d : Pt) * c ≠ 1 := by
  unfold stopT
  split_ifs with htest
  · intro hc
    have hc1 : c = 1 := by simpa using hc
    have hraw : stopRaw c S d = 1 := by
      have hcr : c.re = 1 := by rw [hc1]; simp
      have h2 := htest.2
      rw [hcr] at h2
      simpa using h2
    have hle : ‖c‖ * d ≤ S := (stopRaw_eq_one_iff c S d hS).mp hraw
    exact h ⟨hc1, by simpa [hc1] using hle⟩
  · intro hc
    have hre : stopRaw c S d * c.re = 1 := by
      have := congrArg Complex.re hc
      simpa [Complex.mul_re] using this
    have him : stopRaw c S d * c.im = 0 := by
      have := congrArg Complex.im hc
      simpa [Complex.mul_im] using this
    have ht0 : stopRaw c S d ≠ 0 := by
      intro h0
      rw [h0] at hc
      norm_num at hc
    have hcim : c.im = 0 := by
      rcases mul_eq_zero.mp him with h' | h'
      · exact absurd h' ht0
      · exact h'
    exact htest ⟨hcim, by rw [mul_comm]; exact hre⟩

/-- The site a cluster is moved to under Behaviour 1. -/
noncomputable def stepSite (c : Pt) (S d : ℝ) (s o : Pt) : Pt :=
  s + (stopT c S d : Pt) * (c * (o - s))

/-- A moved cluster never lands on the other cluster. -/
theorem stepSite_ne (c : Pt) (S : ℝ) (hS : 0 ≤ S) (s o : Pt) (hso : s ≠ o)
    (h : ¬ (c = 1 ∧ ‖o - s‖ ≤ S)) : stepSite c S ‖o - s‖ s o ≠ o := by
  intro heq
  have h2 : stepSite c S ‖o - s‖ s o = s + (o - s) := by rw [heq]; ring
  have h1 : ((stopT c S ‖o - s‖ : ℝ) : Pt) * (c * (o - s)) = o - s := add_left_cancel h2
  have hd : o - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hso)
  have h3 : ((stopT c S ‖o - s‖ : Pt) * c - 1) * (o - s) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact stopT_mul_ne_one c S ‖o - s‖ hS h (sub_eq_zero.mp h4)
  · exact hd h4

/-- The scheduler moves both clusters in a round when the algorithm sends each of them exactly
onto the other and the distance is within the minimum step: then both moves are forced, and the
scheduler lets both happen, which swaps the clusters and keeps two distinct sites. -/
def mustSwap (c : Pt) (S : ℝ) (p : Pt × Pt) : Prop := c = 1 ∧ ‖p.2 - p.1‖ ≤ S

/-- The two cluster sites one round later, under Behaviour 1. -/
noncomputable def nextPair (c : Pt) (S : ℝ) (r : ℕ) (p : Pt × Pt) : Pt × Pt :=
  if mustSwap c S p then (p.2, p.1)
  else if r % 2 = 0 then (stepSite c S ‖p.2 - p.1‖ p.1 p.2, p.2)
  else (p.1, stepSite c S ‖p.1 - p.2‖ p.2 p.1)

noncomputable def sitesMin (c : Pt) (S : ℝ) (a b : Pt) : ℕ → Pt × Pt
  | 0 => (a, b)
  | r + 1 => nextPair c S r (sitesMin c S a b r)

/-- **The two clusters stay apart under Behaviour 1**, for every minimum step `S ≥ 0`. -/
theorem sitesMin_ne (c : Pt) (S : ℝ) (hS : 0 ≤ S) (a b : Pt) (hab : a ≠ b) :
    ∀ r, (sitesMin c S a b r).1 ≠ (sitesMin c S a b r).2 := by
  intro r
  induction r with
  | zero => simpa [sitesMin] using hab
  | succ r ih =>
      have hih : (sitesMin c S a b r).1 ≠ (sitesMin c S a b r).2 := ih
      simp only [sitesMin, nextPair]
      by_cases hsw : mustSwap c S (sitesMin c S a b r)
      · simp only [hsw]
        exact fun h => hih h.symm
      · simp only [hsw]
        by_cases hpar : r % 2 = 0
        · simp only [hpar]
          exact stepSite_ne c S hS _ _ hih hsw
        · simp only [hpar]
          exact fun h => stepSite_ne c S hS _ _ (Ne.symm hih)
            (fun hh => hsw ⟨hh.1, by simpa [norm_sub_rev] using hh.2⟩) h.symm


/-- The adversary's run under Behaviour 1. -/
noncomputable def runMin {n : ℕ} (A : Algo) (cl : Fin n → Bool) (S : ℝ) (a b : Pt) :
    ℕ → Cfg n :=
  fun r => clPos cl (sitesMin (constOf A) S a b r)

/-- The active set of a round under Behaviour 1: both clusters when the distances force the two
moves, and otherwise one cluster, alternating. -/
noncomputable def actMin {n : ℕ} (A : Algo) (cl : Fin n → Bool) (S : ℝ) (a b : Pt) (r : ℕ) :
    Finset (Fin n) :=
  if mustSwap (constOf A) S (sitesMin (constOf A) S a b r) then Finset.univ else clAct cl r

/-- **One round of the adversary's run under Behaviour 1.**  Either one cluster is moved to a
site off the other one, or both clusters swap their sites; in both cases two distinct sites
remain. -/
theorem clusterStepMin {n : ℕ} (A : Algo) (cl : Fin n → Bool) (S : ℝ) (hS : 0 ≤ S)
    (a b : Pt) (hab : a ≠ b) (hcl : ∀ d : Bool, ∃ i j, i ≠ j ∧ cl i = d ∧ cl j = d) (r : ℕ) :
    StepMin S A (actMin A cl S a b r) (runMin A cl S a b r) (runMin A cl S a b (r + 1)) := by
  have hp : (sitesMin (constOf A) S a b r).1 ≠ (sitesMin (constOf A) S a b r).2 :=
    sitesMin_ne (constOf A) S hS a b hab r
  by_cases hsw : mustSwap (constOf A) S (sitesMin (constOf A) S a b r)
  · have hc1 : constOf A = 1 := hsw.1
    have hnext : sitesMin (constOf A) S a b (r + 1) =
        ((sitesMin (constOf A) S a b r).2, (sitesMin (constOf A) S a b r).1) := by
      simp [sitesMin, nextPair, hsw]
    refine ⟨?_, ?_⟩
    · intro i hi
      simp [actMin, hsw] at hi
    · intro i _
      by_cases hci : cl i = true
      · have hdest := dest_clPos_true A cl (sitesMin (constOf A) S a b r) hp hcl hci
        refine ⟨1, by norm_num, by norm_num, Or.inl rfl, ?_⟩
        show clPos cl (sitesMin (constOf A) S a b (r + 1)) i
            = clPos cl (sitesMin (constOf A) S a b r) i
              + (1 : Pt) * A.dest (viewOf (clPos cl (sitesMin (constOf A) S a b r)) i)
        rw [hnext, hdest, hc1, one_mul, clPos_true cl _ hci, clPos_true cl _ hci]
        ring
      · have hci' : cl i = false := by simpa using hci
        have hdest := dest_clPos_false A cl (sitesMin (constOf A) S a b r) hp hcl hci'
        refine ⟨1, by norm_num, by norm_num, Or.inl rfl, ?_⟩
        show clPos cl (sitesMin (constOf A) S a b (r + 1)) i
            = clPos cl (sitesMin (constOf A) S a b r) i
              + (1 : Pt) * A.dest (viewOf (clPos cl (sitesMin (constOf A) S a b r)) i)
        rw [hnext, hdest, hc1, one_mul, clPos_false cl _ hci', clPos_false cl _ hci']
        ring
  · have hact : actMin A cl S a b r = clAct cl r := by simp [actMin, hsw]
    by_cases hpar : r % 2 = 0
    · have hnext : sitesMin (constOf A) S a b (r + 1) =
          (stepSite (constOf A) S ‖(sitesMin (constOf A) S a b r).2
              - (sitesMin (constOf A) S a b r).1‖
            (sitesMin (constOf A) S a b r).1 (sitesMin (constOf A) S a b r).2,
           (sitesMin (constOf A) S a b r).2) := by
        simp [sitesMin, nextPair, hsw, hpar]
      refine ⟨?_, ?_⟩
      · intro i hi
        have hi' : i ∉ clAct cl r := by rw [hact] at hi; exact hi
        have hfalse : cl i = false := by
          cases hc : cl i with
          | false => rfl
          | true => exact absurd ((mem_clAct cl r hpar i).mpr hc) hi'
        show clPos cl (sitesMin (constOf A) S a b (r + 1)) i
            = clPos cl (sitesMin (constOf A) S a b r) i
        rw [hnext, clPos_false cl _ hfalse, clPos_false cl _ hfalse]
      · intro i hi
        have hi' : i ∈ clAct cl r := by rw [hact] at hi; exact hi
        have htrue : cl i = true := (mem_clAct cl r hpar i).mp hi'
        have hdest := dest_clPos_true A cl (sitesMin (constOf A) S a b r) hp hcl htrue
        refine ⟨stopT (constOf A) S ‖(sitesMin (constOf A) S a b r).2
            - (sitesMin (constOf A) S a b r).1‖,
          stopT_nonneg _ _ _ hS, stopT_le_one _ _ _ hS, ?_, ?_⟩
        · rcases stopT_progress (constOf A) S
              ‖(sitesMin (constOf A) S a b r).2 - (sitesMin (constOf A) S a b r).1‖ hS
            with h | h
          · exact Or.inl h
          · right
            have hd : A.dest (viewOf (runMin A cl S a b r) i)
                = constOf A * ((sitesMin (constOf A) S a b r).2
                    - (sitesMin (constOf A) S a b r).1) := hdest
            rw [hd, norm_mul]
            exact h
        · show clPos cl (sitesMin (constOf A) S a b (r + 1)) i
              = clPos cl (sitesMin (constOf A) S a b r) i
                + (stopT (constOf A) S ‖(sitesMin (constOf A) S a b r).2
                    - (sitesMin (constOf A) S a b r).1‖ : Pt)
                  * A.dest (viewOf (clPos cl (sitesMin (constOf A) S a b r)) i)
          rw [hdest, clPos_true cl _ htrue, clPos_true cl _ htrue, hnext]
          rfl
    · have hnext : sitesMin (constOf A) S a b (r + 1) =
          ((sitesMin (constOf A) S a b r).1,
           stepSite (constOf A) S ‖(sitesMin (constOf A) S a b r).1
              - (sitesMin (constOf A) S a b r).2‖
            (sitesMin (constOf A) S a b r).2 (sitesMin (constOf A) S a b r).1) := by
        simp [sitesMin, nextPair, hsw, hpar]
      refine ⟨?_, ?_⟩
      · intro i hi
        have hi' : i ∉ clAct cl r := by rw [hact] at hi; exact hi
        have htrue : cl i = true := by
          cases hc : cl i with
          | true => rfl
          | false => exact absurd ((mem_clAct_odd cl r hpar i).mpr hc) hi'
        show clPos cl (sitesMin (constOf A) S a b (r + 1)) i
            = clPos cl (sitesMin (constOf A) S a b r) i
        rw [hnext, clPos_true cl _ htrue, clPos_true cl _ htrue]
      · intro i hi
        have hi' : i ∈ clAct cl r := by rw [hact] at hi; exact hi
        have hfalse : cl i = false := (mem_clAct_odd cl r hpar i).mp hi'
        have hdest := dest_clPos_false A cl (sitesMin (constOf A) S a b r) hp hcl hfalse
        refine ⟨stopT (constOf A) S ‖(sitesMin (constOf A) S a b r).1
            - (sitesMin (constOf A) S a b r).2‖,
          stopT_nonneg _ _ _ hS, stopT_le_one _ _ _ hS, ?_, ?_⟩
        · rcases stopT_progress (constOf A) S
              ‖(sitesMin (constOf A) S a b r).1 - (sitesMin (constOf A) S a b r).2‖ hS
            with h | h
          · exact Or.inl h
          · right
            have hd : A.dest (viewOf (runMin A cl S a b r) i)
                = constOf A * ((sitesMin (constOf A) S a b r).1
                    - (sitesMin (constOf A) S a b r).2) := hdest
            rw [hd, norm_mul]
            exact h
        · show clPos cl (sitesMin (constOf A) S a b (r + 1)) i
              = clPos cl (sitesMin (constOf A) S a b r) i
                + (stopT (constOf A) S ‖(sitesMin (constOf A) S a b r).1
                    - (sitesMin (constOf A) S a b r).2‖ : Pt)
                  * A.dest (viewOf (clPos cl (sitesMin (constOf A) S a b r)) i)
          rw [hdest, clPos_false cl _ hfalse, clPos_false cl _ hfalse, hnext]
          rfl

/-- **The schedule under Behaviour 1 is fair**: a robot is active in every round in which both
clusters move, and in its cluster's rounds otherwise. -/
theorem actMin_fair {n : ℕ} (A : Algo) (cl : Fin n → Bool) (S : ℝ) (a b : Pt) :
    Fair (actMin A cl S a b) := by
  intro i R
  by_cases hinf : ∀ R₀, ∃ r, R₀ ≤ r ∧
      mustSwap (constOf A) S (sitesMin (constOf A) S a b r)
  · obtain ⟨r, hr, hsw⟩ := hinf R
    exact ⟨r, hr, by simp [actMin, hsw]⟩
  · have hfin : ∃ R₀, ∀ r, R₀ ≤ r →
        ¬ mustSwap (constOf A) S (sitesMin (constOf A) S a b r) := by
      by_contra hc
      apply hinf
      intro R₀
      by_contra hc2
      exact hc ⟨R₀, fun r hr hm => hc2 ⟨r, hr, hm⟩⟩
    obtain ⟨R₀, hR₀⟩ := hfin
    obtain ⟨r, hr, hmem⟩ := clAct_fair cl i (max R R₀)
    refine ⟨r, le_trans (le_max_left R R₀) hr, ?_⟩
    have hno : ¬ mustSwap (constOf A) S (sitesMin (constOf A) S a b r) :=
      hR₀ r (le_trans (le_max_right R R₀) hr)
    simpa [actMin, hno] using hmem

/-- **The adversary's run under Behaviour 1 never gathers.** -/
theorem runMin_not_gathered {n : ℕ} (A : Algo) (cl : Fin n → Bool) (S : ℝ) (hS : 0 ≤ S)
    (a b : Pt) (hab : a ≠ b) (hcl : ∀ d : Bool, ∃ i j, i ≠ j ∧ cl i = d ∧ cl j = d) (r : ℕ) :
    ¬ Gathered (runMin A cl S a b r) := by
  obtain ⟨i, _, _, hi, _⟩ := hcl true
  obtain ⟨j, _, _, hj, _⟩ := hcl false
  have hp := sitesMin_ne (constOf A) S hS a b hab r
  intro hg
  have h1 : runMin A cl S a b r i = (sitesMin (constOf A) S a b r).1 := by
    simp [runMin, clPos_true cl _ hi]
  have h2 : runMin A cl S a b r j = (sitesMin (constOf A) S a b r).2 := by
    simp [runMin, clPos_false cl _ hj]
  have := hg i j
  rw [h1, h2] at this
  exact hp this

/-- **Theorem 1 of the paper, two-multiplicity case, in the paper's movement model.**  For every
minimum step `S ≥ 0` (the paper's Behaviour 1), no deterministic algorithm with weak multiplicity
detection gathers all robots from a configuration whose robots stand on exactly two multiplicity
points, each holding at least two robots, in SSYNC without agreement on the coordinate system.

The scheduler's strategy is the one the paper's proof invokes, made explicit and shown to survive
the progress guarantee: it moves one cluster at a time to a site strictly off the other cluster,
stopping it after exactly `S` (or letting it arrive), and when the algorithm sends each cluster
exactly onto the other one within distance `S` — the only case in which the move is forced — it
lets both clusters move, which swaps them and keeps the two sites apart. -/
theorem no_gathering_two_multiplicity_points_min {n : ℕ} (A : Algo) (S : ℝ) (hS : 0 ≤ S)
    (cl : Fin n → Bool) (a b : Pt) (hab : a ≠ b)
    (hcl : ∀ d : Bool, ∃ i j, i ≠ j ∧ cl i = d ∧ cl j = d) :
    ¬ GathersFromMin A S (clPos cl (a, b)) := by
  intro hg
  obtain ⟨T, hT⟩ := hg (runMin A cl S a b) (actMin A cl S a b) rfl
    (clusterStepMin A cl S hS a b hab hcl) (actMin_fair A cl S a b)
  exact runMin_not_gathered A cl S hS a b hab hcl T (hT T le_rfl)

/-- One SSYNC round under Behaviour 1 with **crash faults**. -/
def StepCmin {n : ℕ} (S : ℝ) (A : Algo) (crash act : Finset (Fin n)) (pos pos' : Cfg n) :
    Prop :=
  (∀ i, i ∈ crash → pos' i = pos i) ∧
  (∀ i, i ∉ act → pos' i = pos i) ∧
  ∀ i, i ∈ act → i ∉ crash →
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (t = 1 ∨ S ≤ t * ‖A.dest (viewOf pos i)‖) ∧
      pos' i = pos i + (t : Pt) * A.dest (viewOf pos i)

theorem StepMin.toStepCmin {n : ℕ} {S : ℝ} {A : Algo} {act : Finset (Fin n)} {pos pos' : Cfg n}
    (h : StepMin S A act pos pos') : StepCmin S A ∅ act pos pos' :=
  ⟨fun _ hi => absurd hi (Finset.notMem_empty _), h.1, fun i hi _ => h.2 i hi⟩

/-- The algorithm gathers the **correct** robots under Behaviour 1 with at most `f` crashes. -/
def GathersCorrectMin {n : ℕ} (A : Algo) (S : ℝ) (f : ℕ) (pos0 : Cfg n) : Prop :=
  ∀ crash : Finset (Fin n), crash.card ≤ f → ∀ (pos : ℕ → Cfg n) (act : ℕ → Finset (Fin n)),
    pos 0 = pos0 → (∀ r, StepCmin S A crash (act r) (pos r) (pos (r + 1))) → Fair act →
    ∃ T, ∀ t, T ≤ t → ∀ i j, i ∉ crash → j ∉ crash → pos t i = pos t j

/-- **Theorem 1 in the crash model, with the progress guarantee**: for every `S ≥ 0` and every
crash budget `f`, no algorithm gathers the correct robots from a two-multiplicity start. -/
theorem no_gathering_two_multiplicity_points_min_crash {n : ℕ} (A : Algo) (S : ℝ) (hS : 0 ≤ S)
    (f : ℕ) (cl : Fin n → Bool) (a b : Pt) (hab : a ≠ b)
    (hcl : ∀ d : Bool, ∃ i j, i ≠ j ∧ cl i = d ∧ cl j = d) :
    ¬ GathersCorrectMin A S f (clPos cl (a, b)) := by
  intro hg
  refine no_gathering_two_multiplicity_points_min A S hS cl a b hab hcl ?_
  intro pos act h0 hstep hfair
  obtain ⟨T, hT⟩ := hg ∅ (by simp) pos act h0 (fun r => StepMin.toStepCmin (hstep r)) hfair
  exact ⟨T, fun t ht i j => hT t ht i j (by simp) (by simp)⟩

/-! ## The two-robot case

Suzuki and Yamashita's impossibility, which is the last step of the paper's proof of Theorem 1
("the configuration with only two multiplicity points is the same as having only two robots in
SSYNC model. So those two can not gather [17]"): two robots, each alone, cannot meet in SSYNC. -/

/-- The two-robot configuration with robot `0` at `p.1` and robot `1` at `p.2`. -/
noncomputable def twoPos (p : Pt × Pt) : Cfg 2 := fun i => if (i : ℕ) = 0 then p.1 else p.2

theorem twoPos_fst (p : Pt × Pt) : twoPos p 0 = p.1 := by simp [twoPos]

theorem twoPos_snd (p : Pt × Pt) : twoPos p 1 = p.2 := by simp [twoPos]

/-- The view of robot `0` in a two-robot configuration: itself at `0` and the other robot at
`p.2 - p.1`, both alone. -/
theorem view_two_zero (p : Pt × Pt) (hp : p.1 ≠ p.2) :
    viewOf (twoPos p) 0 = twoSinglesView (p.2 - p.1) := by
  have hne : p.2 - p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  have h1 : (viewOf (twoPos p) 0).single = {0, p.2 - p.1} := by
    ext q
    simp only [viewOf, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, hj, -⟩
      fin_cases j
      · left; simpa [twoPos] using hj.symm
      · right; simpa [twoPos] using hj.symm
    · rintro (rfl | hq)
      · refine ⟨0, by simp [twoPos], ?_⟩
        intro k hk
        fin_cases k
        · rfl
        · simp [twoPos] at hk
          exact absurd hk hne
      · refine ⟨1, ?_, ?_⟩
        · simp [twoPos]; exact hq.symm
        · intro k hk
          fin_cases k
          · simp [twoPos] at hk
            exact absurd (hk.trans hq) (Ne.symm hne)
          · rfl
  have h2 : (viewOf (twoPos p) 0).multi = ∅ := by
    ext q
    simp only [viewOf, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨j, k, hjk, hj, hk⟩
    fin_cases j <;> fin_cases k <;> simp_all [twoPos]
  simp only [twoSinglesView]
  rw [← h1, ← h2]

/-- The view of robot `1` in a two-robot configuration. -/
theorem view_two_one (p : Pt × Pt) (hp : p.1 ≠ p.2) :
    viewOf (twoPos p) 1 = twoSinglesView (p.1 - p.2) := by
  have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hp
  have h1 : (viewOf (twoPos p) 1).single = {0, p.1 - p.2} := by
    ext q
    simp only [viewOf, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, hj, -⟩
      fin_cases j
      · right; simpa [twoPos] using hj.symm
      · left; simpa [twoPos] using hj.symm
    · rintro (rfl | hq)
      · refine ⟨1, by simp [twoPos], ?_⟩
        intro k hk
        fin_cases k
        · simp [twoPos] at hk
          exact absurd hk hne
        · rfl
      · refine ⟨0, ?_, ?_⟩
        · simp [twoPos]; exact hq.symm
        · intro k hk
          fin_cases k
          · rfl
          · simp [twoPos] at hk
            exact absurd (hk.trans hq) (Ne.symm hne)
  have h2 : (viewOf (twoPos p) 1).multi = ∅ := by
    ext q
    simp only [viewOf, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨j, k, hjk, hj, hk⟩
    fin_cases j <;> fin_cases k <;> simp_all [twoPos]
  simp only [twoSinglesView]
  rw [← h1, ← h2]

/-- The active set of the two-robot execution: robot `0` on even rounds, robot `1` on odd ones. -/
noncomputable def twoAct (r : ℕ) : Finset (Fin 2) :=
  clAct (fun i : Fin 2 => decide (i = 0)) r

/-- The two-robot execution: robot `0` moves on even rounds, robot `1` on odd rounds. -/
noncomputable def twoRun (A : Algo) (a b : Pt) : ℕ → Cfg 2 :=
  fun r => twoPos (sites (constOne A) a b r)

/-- **One round of the two-robot execution.**  The moving robot is stopped at the fraction
`stopFrac` of its way and does not land on the other robot. -/
theorem twoStep (A : Algo) (a b : Pt) (hab : a ≠ b) (r : ℕ) :
    Step A (twoAct r) (twoRun A a b r) (twoRun A a b (r + 1)) := by
  have hp : (sites (constOne A) a b r).1 ≠ (sites (constOne A) a b r).2 :=
    sites_ne (constOne A) a b hab r
  by_cases hpar : r % 2 = 0
  · have hnext : sites (constOne A) a b (r + 1) =
        (moveSite (constOne A) (sites (constOne A) a b r).1 (sites (constOne A) a b r).2,
         (sites (constOne A) a b r).2) := by simp [sites, hpar]
    refine ⟨?_, ?_⟩
    · intro i hi
      fin_cases i
      · exact absurd hi (by simp [twoAct, clAct, hpar])
      · show twoPos (sites (constOne A) a b (r + 1)) 1
            = twoPos (sites (constOne A) a b r) 1
        rw [hnext, twoPos_snd, twoPos_snd]
    · intro i hi
      fin_cases i
      · refine ⟨stopFrac (constOne A), stopFrac_nonneg _, stopFrac_le_one _, ?_⟩
        have hdest : A.dest (viewOf (twoPos (sites (constOne A) a b r)) 0)
            = constOne A * ((sites (constOne A) a b r).2 - (sites (constOne A) a b r).1) := by
          rw [view_two_zero _ hp]
          exact constOne_spec A (sub_ne_zero.mpr (Ne.symm hp))
        show twoPos (sites (constOne A) a b (r + 1)) 0
            = twoPos (sites (constOne A) a b r) 0
              + (stopFrac (constOne A) : Pt) *
                  A.dest (viewOf (twoPos (sites (constOne A) a b r)) 0)
        rw [hdest, twoPos_fst, twoPos_fst, hnext]
        simp [moveSite]
      · exact absurd hi (by simp [twoAct, clAct, hpar])
  · have hnext : sites (constOne A) a b (r + 1) =
        ((sites (constOne A) a b r).1,
         moveSite (constOne A) (sites (constOne A) a b r).2 (sites (constOne A) a b r).1) := by
      simp [sites, hpar]
    refine ⟨?_, ?_⟩
    · intro i hi
      fin_cases i
      · show twoPos (sites (constOne A) a b (r + 1)) 0
            = twoPos (sites (constOne A) a b r) 0
        rw [hnext, twoPos_fst, twoPos_fst]
      · exact absurd hi (by simp [twoAct, clAct, hpar])
    · intro i hi
      fin_cases i
      · exact absurd hi (by simp [twoAct, clAct, hpar])
      · refine ⟨stopFrac (constOne A), stopFrac_nonneg _, stopFrac_le_one _, ?_⟩
        have hdest : A.dest (viewOf (twoPos (sites (constOne A) a b r)) 1)
            = constOne A * ((sites (constOne A) a b r).1 - (sites (constOne A) a b r).2) := by
          rw [view_two_one _ hp]
          exact constOne_spec A (sub_ne_zero.mpr hp)
        show twoPos (sites (constOne A) a b (r + 1)) 1
            = twoPos (sites (constOne A) a b r) 1
              + (stopFrac (constOne A) : Pt) *
                  A.dest (viewOf (twoPos (sites (constOne A) a b r)) 1)
        rw [hdest, twoPos_snd, twoPos_snd, hnext]
        simp [moveSite]

/-- **The two-robot execution never gathers.** -/
theorem twoRun_not_gathered (A : Algo) (a b : Pt) (hab : a ≠ b) (r : ℕ) :
    ¬ Gathered (twoRun A a b r) := by
  have hp := sites_ne (constOne A) a b hab r
  intro hg
  have h := hg 0 1
  simp only [twoRun, twoPos_fst, twoPos_snd] at h
  exact hp h

/-- **Two robots cannot gather in SSYNC** (Suzuki–Yamashita, cited by the paper as [17]).  No
deterministic algorithm without agreement on the coordinate system brings two robots, each alone
at a distinct point, to one point: the scheduler moves them one at a time and stops each of them
before it reaches the other. -/
theorem two_robots_no_gathering (A : Algo) (a b : Pt) (hab : a ≠ b) :
    ¬ GathersFrom A (twoPos (a, b)) := by
  intro hg
  obtain ⟨T, hT⟩ := hg (twoRun A a b) twoAct rfl (twoStep A a b hab)
    (clAct_fair (fun i : Fin 2 => decide (i = 0)))
  exact twoRun_not_gathered A a b hab T (hT T le_rfl)

/-! ## The two-robot case under Behaviour 1

The same adversary for two robots, each alone, in the progress-guarantee model: the step is
`moveSite`/`stepSite` as for the clusters, with the one-robot views `twoSinglesView`, and the
forced case (`c = 1`, the robots within `S`) is again a swap. -/

/-- The two-robot execution under Behaviour 1. -/
noncomputable def twoRunMin (A : Algo) (S : ℝ) (a b : Pt) : ℕ → Cfg 2 :=
  fun r => twoPos (sitesMin (constOne A) S a b r)

/-- The active set of the two-robot execution under Behaviour 1: both robots when a swap is
forced, and otherwise robot `0` on even rounds and robot `1` on odd ones. -/
noncomputable def twoActMin (A : Algo) (S : ℝ) (a b : Pt) (r : ℕ) : Finset (Fin 2) :=
  if mustSwap (constOne A) S (sitesMin (constOne A) S a b r) then Finset.univ
  else clAct (fun i : Fin 2 => decide (i = 0)) r

/-- **One round of the two-robot execution under Behaviour 1.** -/
theorem twoStepMin (A : Algo) (S : ℝ) (hS : 0 ≤ S) (a b : Pt) (hab : a ≠ b) (r : ℕ) :
    StepMin S A (twoActMin A S a b r) (twoRunMin A S a b r) (twoRunMin A S a b (r + 1)) := by
  have hp : (sitesMin (constOne A) S a b r).1 ≠ (sitesMin (constOne A) S a b r).2 :=
    sitesMin_ne (constOne A) S hS a b hab r
  by_cases hsw : mustSwap (constOne A) S (sitesMin (constOne A) S a b r)
  · have hc1 : constOne A = 1 := hsw.1
    have hnext : sitesMin (constOne A) S a b (r + 1) =
        ((sitesMin (constOne A) S a b r).2, (sitesMin (constOne A) S a b r).1) := by
      simp [sitesMin, nextPair, hsw]
    refine ⟨?_, ?_⟩
    · intro i hi
      simp [twoActMin, hsw] at hi
    · intro i _
      fin_cases i
      · refine ⟨1, by norm_num, by norm_num, Or.inl rfl, ?_⟩
        show twoPos (sitesMin (constOne A) S a b (r + 1)) 0
            = twoPos (sitesMin (constOne A) S a b r) 0
              + (1 : Pt) * A.dest (viewOf (twoPos (sitesMin (constOne A) S a b r)) 0)
        rw [view_two_zero _ hp, constOne_spec A (sub_ne_zero.mpr (Ne.symm hp)), hnext,
          twoPos_fst, twoPos_fst, hc1, one_mul]
        ring
      · refine ⟨1, by norm_num, by norm_num, Or.inl rfl, ?_⟩
        show twoPos (sitesMin (constOne A) S a b (r + 1)) 1
            = twoPos (sitesMin (constOne A) S a b r) 1
              + (1 : Pt) * A.dest (viewOf (twoPos (sitesMin (constOne A) S a b r)) 1)
        rw [view_two_one _ hp, constOne_spec A (sub_ne_zero.mpr hp), hnext,
          twoPos_snd, twoPos_snd, hc1, one_mul]
        ring
  · have hact : twoActMin A S a b r = clAct (fun i : Fin 2 => decide (i = 0)) r := by
      simp only [twoActMin, hsw]
      rfl
    by_cases hpar : r % 2 = 0
    · have hnext : sitesMin (constOne A) S a b (r + 1) =
          (stepSite (constOne A) S ‖(sitesMin (constOne A) S a b r).2
              - (sitesMin (constOne A) S a b r).1‖
            (sitesMin (constOne A) S a b r).1 (sitesMin (constOne A) S a b r).2,
           (sitesMin (constOne A) S a b r).2) := by
        simp [sitesMin, nextPair, hsw, hpar]
      refine ⟨?_, ?_⟩
      · intro i hi
        fin_cases i
        · rw [hact] at hi
          exact absurd hi (by simp [clAct, hpar])
        · show twoPos (sitesMin (constOne A) S a b (r + 1)) 1
              = twoPos (sitesMin (constOne A) S a b r) 1
          rw [hnext, twoPos_snd, twoPos_snd]
      · intro i hi
        have hi' : i ∈ clAct (fun i : Fin 2 => decide (i = 0)) r := by rw [hact] at hi; exact hi
        have hidx : i = 0 := by
          rw [mem_clAct (fun i : Fin 2 => decide (i = 0)) r hpar i] at hi'
          simpa using hi'
        subst hidx
        have hdest : A.dest (viewOf (twoPos (sitesMin (constOne A) S a b r)) 0)
            = constOne A * ((sitesMin (constOne A) S a b r).2
                - (sitesMin (constOne A) S a b r).1) := by
          rw [view_two_zero _ hp]
          exact constOne_spec A (sub_ne_zero.mpr (Ne.symm hp))
        refine ⟨stopT (constOne A) S ‖(sitesMin (constOne A) S a b r).2
            - (sitesMin (constOne A) S a b r).1‖,
          stopT_nonneg _ _ _ hS, stopT_le_one _ _ _ hS, ?_, ?_⟩
        · rcases stopT_progress (constOne A) S
              ‖(sitesMin (constOne A) S a b r).2 - (sitesMin (constOne A) S a b r).1‖ hS
            with h | h
          · exact Or.inl h
          · right
            have hd : A.dest (viewOf (twoRunMin A S a b r) 0)
                = constOne A * ((sitesMin (constOne A) S a b r).2
                    - (sitesMin (constOne A) S a b r).1) := hdest
            rw [hd, norm_mul]
            exact h
        · show twoPos (sitesMin (constOne A) S a b (r + 1)) 0
              = twoPos (sitesMin (constOne A) S a b r) 0
                + (stopT (constOne A) S ‖(sitesMin (constOne A) S a b r).2
                    - (sitesMin (constOne A) S a b r).1‖ : Pt)
                  * A.dest (viewOf (twoPos (sitesMin (constOne A) S a b r)) 0)
          rw [hdest, twoPos_fst, twoPos_fst, hnext]
          rfl
    · have hnext : sitesMin (constOne A) S a b (r + 1) =
          ((sitesMin (constOne A) S a b r).1,
           stepSite (constOne A) S ‖(sitesMin (constOne A) S a b r).1
              - (sitesMin (constOne A) S a b r).2‖
            (sitesMin (constOne A) S a b r).2 (sitesMin (constOne A) S a b r).1) := by
        simp [sitesMin, nextPair, hsw, hpar]
      refine ⟨?_, ?_⟩
      · intro i hi
        fin_cases i
        · show twoPos (sitesMin (constOne A) S a b (r + 1)) 0
              = twoPos (sitesMin (constOne A) S a b r) 0
          rw [hnext, twoPos_fst, twoPos_fst]
        · rw [hact] at hi
          exact absurd hi (by simp [clAct, hpar])
      · intro i hi
        have hi' : i ∈ clAct (fun i : Fin 2 => decide (i = 0)) r := by rw [hact] at hi; exact hi
        have hne : i ≠ 0 := by
          rw [mem_clAct_odd (fun i : Fin 2 => decide (i = 0)) r hpar i] at hi'
          intro h0
          rw [h0] at hi'
          simp at hi'
        have hidx : i = 1 := by
          fin_cases i
          · exact absurd rfl hne
          · rfl
        subst hidx
        have hdest : A.dest (viewOf (twoPos (sitesMin (constOne A) S a b r)) 1)
            = constOne A * ((sitesMin (constOne A) S a b r).1
                - (sitesMin (constOne A) S a b r).2) := by
          rw [view_two_one _ hp]
          exact constOne_spec A (sub_ne_zero.mpr hp)
        refine ⟨stopT (constOne A) S ‖(sitesMin (constOne A) S a b r).1
            - (sitesMin (constOne A) S a b r).2‖,
          stopT_nonneg _ _ _ hS, stopT_le_one _ _ _ hS, ?_, ?_⟩
        · rcases stopT_progress (constOne A) S
              ‖(sitesMin (constOne A) S a b r).1 - (sitesMin (constOne A) S a b r).2‖ hS
            with h | h
          · exact Or.inl h
          · right
            have hd : A.dest (viewOf (twoRunMin A S a b r) 1)
                = constOne A * ((sitesMin (constOne A) S a b r).1
                    - (sitesMin (constOne A) S a b r).2) := hdest
            rw [hd, norm_mul]
            exact h
        · show twoPos (sitesMin (constOne A) S a b (r + 1)) 1
              = twoPos (sitesMin (constOne A) S a b r) 1
                + (stopT (constOne A) S ‖(sitesMin (constOne A) S a b r).1
                    - (sitesMin (constOne A) S a b r).2‖ : Pt)
                  * A.dest (viewOf (twoPos (sitesMin (constOne A) S a b r)) 1)
          rw [hdest, twoPos_snd, twoPos_snd, hnext]
          rfl

/-- **The two-robot schedule under Behaviour 1 is fair.** -/
theorem twoActMin_fair (A : Algo) (S : ℝ) (a b : Pt) : Fair (twoActMin A S a b) := by
  intro i R
  by_cases hinf : ∀ R₀, ∃ r, R₀ ≤ r ∧
      mustSwap (constOne A) S (sitesMin (constOne A) S a b r)
  · obtain ⟨r, hr, hsw⟩ := hinf R
    exact ⟨r, hr, by simp [twoActMin, hsw]⟩
  · have hfin : ∃ R₀, ∀ r, R₀ ≤ r →
        ¬ mustSwap (constOne A) S (sitesMin (constOne A) S a b r) := by
      by_contra hc
      apply hinf
      intro R₀
      by_contra hc2
      exact hc ⟨R₀, fun r hr hm => hc2 ⟨r, hr, hm⟩⟩
    obtain ⟨R₀, hR₀⟩ := hfin
    obtain ⟨r, hr, hmem⟩ := clAct_fair (fun i : Fin 2 => decide (i = 0)) i (max R R₀)
    refine ⟨r, le_trans (le_max_left R R₀) hr, ?_⟩
    have hno : ¬ mustSwap (constOne A) S (sitesMin (constOne A) S a b r) :=
      hR₀ r (le_trans (le_max_right R R₀) hr)
    simpa [twoActMin, hno] using hmem

/-- **The two-robot execution under Behaviour 1 never gathers.** -/
theorem twoRunMin_not_gathered (A : Algo) (S : ℝ) (hS : 0 ≤ S) (a b : Pt) (hab : a ≠ b)
    (r : ℕ) : ¬ Gathered (twoRunMin A S a b r) := by
  have hp := sitesMin_ne (constOne A) S hS a b hab r
  intro hg
  have h := hg 0 1
  simp only [twoRunMin, twoPos_fst, twoPos_snd] at h
  exact hp h

/-- **Two robots cannot gather in SSYNC under Behaviour 1** (Suzuki–Yamashita, cited by the paper
as [17]): for every minimum step `S ≥ 0`, the scheduler moves the two robots one at a time and
never lets either of them land on the other. -/
theorem two_robots_no_gathering_min (A : Algo) (S : ℝ) (hS : 0 ≤ S) (a b : Pt) (hab : a ≠ b) :
    ¬ GathersFromMin A S (twoPos (a, b)) := by
  intro hg
  obtain ⟨T, hT⟩ := hg (twoRunMin A S a b) (twoActMin A S a b) rfl
    (twoStepMin A S hS a b hab) (twoActMin_fair A S a b)
  exact twoRunMin_not_gathered A S hS a b hab T (hT T le_rfl)

/-! ## Non-vacuity

A witness that the goal is reachable in this model, so that the impossibility above is a
statement about the two-multiplicity structure and not about an empty model.  It is degenerate:
the algorithm that does not move gathers every start whose robots are already at one point.  A
non-degenerate witness from a legal start with one multiplicity point is the paper's Algorithm 3
(Theorem 2), which is not formalised here. -/

/-- The algorithm that never moves. -/
def stay : Algo where
  dest := fun _ => 0
  hlin := by intro u _ V; simp
  hconj := by intro V; simp

/-- In a run of `stay` a round does not change the configuration. -/
theorem stay_step_eq {n : ℕ} {act : Finset (Fin n)} {pos pos' : Cfg n}
    (h : Step stay act pos pos') : pos' = pos := by
  funext i
  by_cases hi : i ∈ act
  · obtain ⟨t, -, -, ht⟩ := h.2 i hi
    simpa [stay] using ht
  · exact h.1 i hi

theorem stay_run_eq {n : ℕ} (pos0 : Cfg n) (pos : ℕ → Cfg n) (act : ℕ → Finset (Fin n))
    (h0 : pos 0 = pos0) (hstep : ∀ r, Step stay (act r) (pos r) (pos (r + 1))) :
    ∀ t, pos t = pos0 := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih => rw [stay_step_eq (hstep t), ih]

/-- `stay` gathers every start whose robots are already at one point. -/
theorem stay_gathers {n : ℕ} (pos0 : Cfg n) (h : Gathered pos0) : GathersFrom stay pos0 := by
  intro pos act h0 hstep _
  exact ⟨0, fun t _ => by rw [stay_run_eq pos0 pos act h0 hstep t]; exact h⟩

/-- A legal configuration: every robot at the origin, so there is exactly one multiplicity point. -/
def allAtOrigin (n : ℕ) : Cfg n := fun _ => 0

theorem allAtOrigin_gathered (n : ℕ) : Gathered (allAtOrigin n) := fun _ _ => rfl

theorem allAtOrigin_legal (n : ℕ) : Legal (allAtOrigin n) := by
  intro p hp q hq
  obtain ⟨i, _, _, hi, _⟩ := hp
  obtain ⟨j, _, _, hj, _⟩ := hq
  rw [← hi, ← hj]
  rfl

/-- **The witness**: from a legal configuration (one multiplicity point) the `stay` algorithm
gathers.  PROVED but DEGENERATE: the start is already gathered. -/
theorem exists_algorithm_gathers_legal (n : ℕ) :
    ∃ A : Algo, ∃ pos0 : Cfg n, Legal pos0 ∧ GathersFrom A pos0 :=
  ⟨stay, allAtOrigin n, allAtOrigin_legal n, stay_gathers _ (allAtOrigin_gathered n)⟩

end MobilityMatters.Variants.Gathering.Crash
