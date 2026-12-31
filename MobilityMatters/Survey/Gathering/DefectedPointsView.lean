module

public import MobilityMatters.Survey.Gathering.DefectedView
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Analysis.Normed.Affine.AddTorsor

@[expose] public section

/-!
# The adversarial `(N, K)`-defected view over points, FSYNC, non-rigid (hub task 818)

The runtime of the **adversarial `(N, K)`-defected view over points** of [Shukla2026Gathering]
(Shukla, Peddinti, Bhagat, arXiv:2603.05788v1), §2 pp. 4–5 and §3 p. 5, read as in the
source contract of hub task #857 (approved 8 Dec 2026). The plane engine's Look shows every
robot in sight (`sightPositions`); this file adds the defected Look over points as a family
runtime. It holds the model builder `pointsDefectedModel` and every sanity theorem of the
variant; the generated model `Survey/Gathering/Models/DefectedFsyncNonRigid.lean` (generator
patch posted on hub task 818) is a thin wrapper: the definition
`pointsDefectedModel [survey assumptions] (fun _ => 2) 3`, its `teamAt` lemma and the
assumptions lemma, as for hub tasks 815 and 817.

* Robots: `n` anonymous oblivious point robots without colours; arbitrary starts, co-location
  allowed (§2 p. 4).
* Look (`PointsView`, `observe`): robot `i` sees its own point (the origin of its frame) and an
  adversary-chosen set of `min K m` distinct points occupied by other robots, `m` the number of
  distinct occupied points other than its own (§2 p. 5). The choice is made per robot and per
  round. No multiplicity detection: the robot sees points, not robots, and does not know
  whether another robot shares its point.
* Frames: each robot keeps one private similarity (`Plane.Frame`: origin, unit `scale > 0`,
  orthogonal matrix `R` with `R Rᵀ = 1`, so rotations and reflections) for the whole run, placed at its current point (`framed`); the adversary picks the
  similarities once per run (`IsRun`). This is the source's fixed local frame, so engine
  finding D1 (frames re-chosen per activation) does not apply here.
* Compute/Move: a program is a map `Finset P → P` (local destination). FSYNC: every robot looks
  at the same configuration and moves in the same round. Non-rigid (`Plane.NonRigidMove δ`):
  a robot stops on the segment to its destination, at the destination or after travelling at
  least `δ`; `δ > 0` is fixed per world (§2 p. 4) and the stop is the adversary's choice.
* Goal: eventually all robots are at one point and stay there (`DefectedView.GatheredFrom`);
  `Solves` quantifies over every run (frames, views, stops); time = the least uniform number of
  rounds (`GathersWithin`). `someRun_isRun` shows runs exist, so `Solves` is not vacuous.
* Reading the time slot: `time` is `sInf` of the uniform round bounds, so it reads `0` when no
  uniform bound exists (a non-solver, or a solver whose gathering round is unbounded over the
  runs). The time slot is read only together with `Solves` (and `timeBounded`), never alone;
  the source proves finite time only (Thm 4.1 p. 11).
* Team: the builder admits every team `n ≥ minTeam`; the generated model uses `minTeam = 3`
  (the survey's `team = three-plus`) with `K = 2`, which is wider than the source's `n = 4`.
  The source row R1 therefore carries `Bound.exact 4` on the team in the generator patch, so
  that it states the `(4, 2)` case only.

| source | Lean | status |
|---|---|---|
| §2 p. 5, `(N, K)`-defected view over points | `PointsView`, `observe` | definition |
| §2 p. 4, non-rigid moves of at least `δ` | `RoundStep` (`Plane.NonRigidMove`) | definition |
| runs exist (non-vacuity of `Solves`) | `exists_pointsView`, `someRun_isRun` | PROVED |
| model builder (the generated model only applies it) | `pointsDefectedModel` | definition |
| admitted four-robot world on two points | `witness`, `witness_admitted` | PROVED |
| a robot seeing one point moves to the midpoint (Alg. 1, one case) | `midRule`, `witness_solves`, `witness_time` | PROVED on `witness` |
| the idle program fails | `idle_fails` | PROVED on `witness` |
| the adversary's choice matters on four distinct points | `square_views` | PROVED |
| Thm 4.1 p. 11, Algorithm 1 gathers every (4, 2) run | survey row R1 (`Bound.exact 4`) | STATED ONLY (source-proof follow-up) |
| optimal colours (no colours; equivalent to R1) | survey row R2 | STATED ONLY |
| open: number of FSYNC rounds | survey row R4 | NOT STATED |
-/

namespace MobilityMatters.Survey.Gathering.DefectedPointsView

open MobilityMatters.Plane (P Frame NonRigidMove RigidMove compassFrame)
open MobilityMatters.Formalization
open DefectedView (Config Gathered GatheredFrom toGlobal_zero)

noncomputable section
open Classical

/-- The distinct points occupied by robots off the observer's point. -/
def offPoints {n : ℕ} (c : Config n) (i : Fin n) : Finset P :=
  (Finset.univ.filter (fun j => c j ≠ c i)).image c

/-- A legal Look of robot `i`: `min K m` of the `m` distinct points off its own point. -/
structure PointsView {n : ℕ} (K : ℕ) (c : Config n) (i : Fin n) (S : Finset P) : Prop where
  sub : S ⊆ offPoints c i
  card : S.card = min K (offPoints c i).card

/-- An oblivious colourless program: the seen points (local coordinates) to a local
destination. The robot's own point is the local origin. -/
abbrev Program := Finset P → P

/-- The robot's private frame placed at its current point. -/
def framed (F : Frame) (p : P) : Frame := { F with origin := p }

/-- The snapshot: the seen points in local coordinates. -/
def observe (F : Frame) (S : Finset P) : Finset P := S.image F.toLocal

/-- The global destination computed by a robot at `p` with frame `F` and view `S`. -/
def dest (alg : Program) (F : Frame) (p : P) (S : Finset P) : P :=
  (framed F p).toGlobal (alg (observe (framed F p) S))

/-- One FSYNC round with defected views and non-rigid stops. -/
def RoundStep {n : ℕ} (K : ℕ) (δ : ℝ) (alg : Program) (fr : Fin n → Frame)
    (c c' : Config n) : Prop :=
  ∀ i, ∃ S, PointsView K c i S ∧ NonRigidMove δ (c i) (dest alg (fr i) (c i) S) (c' i)

/-- A run: the adversary fixes the private frames once, then views and stops every round. -/
def IsRun {n : ℕ} (K : ℕ) (δ : ℝ) (alg : Program) (start : Config n)
    (pos : ℕ → Config n) : Prop :=
  pos 0 = start ∧ ∃ fr : Fin n → Frame, ∀ t, RoundStep K δ alg fr (pos t) (pos (t + 1))

def GathersWithin {n : ℕ} (K : ℕ) (δ : ℝ) (alg : Program) (start : Config n) (T : ℕ) :
    Prop :=
  ∀ pos, IsRun K δ alg start pos → GatheredFrom pos T

def Gathers {n : ℕ} (K : ℕ) (δ : ℝ) (alg : Program) (start : Config n) : Prop :=
  ∀ pos, IsRun K δ alg start pos → ∃ T, GatheredFrom pos T

/-- An instance: the team, the non-rigidity parameter `δ > 0` and the start. -/
structure World where
  n : ℕ
  δ : ℝ
  δ_pos : 0 < δ
  start : Config n

/-- The model builder: view size `K n`, teams of at least `minTeam` robots. -/
def pointsDefectedModel (assumptions : Assumptions) (K : ℕ → ℕ) (minTeam : ℕ) : Model where
  assumptions := assumptions
  World := World
  Algo := Program
  goal alg w := Gathers (K w.n) w.δ alg w.start
  Solves alg w := Gathers (K w.n) w.δ alg w.start
  team w := w.n
  size w := w.n
  edges _ := 0
  degree _ := 0
  agents _ := 0
  colours _ := 0
  bits _ _ := 0
  time alg w := sInf {T | GathersWithin (K w.n) w.δ alg w.start T}
  admits _ w := minTeam ≤ w.n
  timeBounded alg w := ∃ T, GathersWithin (K w.n) w.δ alg w.start T
  teamAt _ w := w.n

/-! ## Runs exist -/

theorem exists_pointsView {n : ℕ} (K : ℕ) (c : Config n) (i : Fin n) :
    ∃ S, PointsView K c i S := by
  obtain ⟨S, hS⟩ := Finset.powersetCard_nonempty.2 (min_le_right K (offPoints c i).card)
  exact ⟨S, (Finset.mem_powersetCard.mp hS).1, (Finset.mem_powersetCard.mp hS).2⟩

theorem exists_roundStep {n : ℕ} (K : ℕ) (δ : ℝ) (alg : Program) (fr : Fin n → Frame)
    (c : Config n) : ∃ c', RoundStep K δ alg fr c c' := by
  choose S hS using fun i => exists_pointsView K c i
  exact ⟨fun i => dest alg (fr i) (c i) (S i),
    fun i => ⟨S i, hS i, RigidMove.nonRigid (show RigidMove _ _ _ from rfl)⟩⟩

/-- A run with every frame the global one and every robot reaching its destination. -/
def someRun {n : ℕ} (K : ℕ) (δ : ℝ) (alg : Program) (start : Config n) : ℕ → Config n
  | 0 => start
  | t + 1 => Classical.choose
      (exists_roundStep K δ alg (fun _ => compassFrame) (someRun K δ alg start t))

theorem someRun_isRun {n : ℕ} (K : ℕ) (δ : ℝ) (alg : Program) (start : Config n) :
    IsRun K δ alg start (someRun K δ alg start) :=
  ⟨rfl, fun _ => compassFrame, fun t => Classical.choose_spec
    (exists_roundStep K δ alg (fun _ => compassFrame) (someRun K δ alg start t))⟩

theorem time_le_iff {assumptions : Assumptions} {K : ℕ → ℕ} {m : ℕ} {alg : Program}
    {w : World} {T : ℕ} (h : (pointsDefectedModel assumptions K m).timeBounded alg w) :
    (pointsDefectedModel assumptions K m).time alg w ≤ T ↔
      GathersWithin (K w.n) w.δ alg w.start T := by
  change sInf {U | GathersWithin (K w.n) w.δ alg w.start U} ≤ T ↔ _
  constructor
  · intro hle pos hrun
    have hmin := (Nat.sInf_mem
      (show {U | GathersWithin (K w.n) w.δ alg w.start U}.Nonempty from h)) pos hrun
    refine ⟨?_, fun t ht => (hmin.2 t (hle.trans ht)).trans (hmin.2 T hle).symm⟩
    rw [hmin.2 T hle]
    exact hmin.1
  · exact fun hT => Nat.sInf_le hT

/-! ## Moves and views -/

/-- A non-rigid move whose destination is at most `δ` away reaches it. -/
theorem nonRigid_eq {δ : ℝ} {p d q : P} (hd : dist p d ≤ δ) (h : NonRigidMove δ p d q) :
    q = d := by
  rcases h with ⟨hs, hq | hq⟩
  · exact hq
  · have h1 := dist_add_dist_of_mem_segment hs
    have h2 : dist q d = 0 := by linarith [dist_nonneg (x := q) (y := d)]
    exact dist_eq_zero.1 h2

theorem toLocal_framed_self (F : Frame) (p : P) : (framed F p).toLocal p = 0 := by
  simp [Frame.toLocal, framed]

theorem dest_zero {alg : Program} (F : Frame) (p : P) (S : Finset P)
    (h : alg (observe (framed F p) S) = 0) : dest alg F p S = p := by
  rw [dest, h, toGlobal_zero]
  rfl

theorem offPoints_eq_singleton {n : ℕ} {c : Config n} {i : Fin n} {q : P}
    (hq : ∀ j, c j ≠ c i → c j = q) (hex : ∃ j, c j ≠ c i) : offPoints c i = {q} := by
  ext x
  simp only [offPoints, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hq j hj
  · rintro rfl
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, hj, hq j hj⟩

theorem offPoints_eq_empty {n : ℕ} {c : Config n} {i : Fin n} (h : ∀ j, c j = c i) :
    offPoints c i = ∅ :=
  Finset.image_eq_empty.2 (Finset.filter_eq_empty_iff.2 (fun j _ hj => hj (h j)))

theorem view_eq_singleton {n K : ℕ} {c : Config n} {i : Fin n} {S : Finset P} {q : P}
    (hK : 1 ≤ K) (h : PointsView K c i S) (ho : offPoints c i = {q}) : S = {q} := by
  have hc := h.card
  rw [ho, Finset.card_singleton, min_eq_right hK] at hc
  have hsub : S ⊆ {q} := ho ▸ h.sub
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hc, Finset.card_singleton])

theorem view_eq_empty {n K : ℕ} {c : Config n} {i : Fin n} {S : Finset P}
    (h : PointsView K c i S) (ho : offPoints c i = ∅) : S = ∅ :=
  Finset.subset_empty.1 (ho ▸ h.sub)

/-! ## The midpoint rule and the idle program -/

/-- The case of Algorithm 1 for a robot that sees exactly one other point: move to the
midpoint. Every other view: stay. -/
def midRule (S : Finset P) : P :=
  if S.card = 1 then MobilityMatters.Plane.midpoint 0 (∑ x ∈ S, x) else 0

def idle : Program := fun _ => 0

/-- A point is at half the distance from its midpoint with another point (`Plane.midpoint` of
`Plane/LCM.lean`). -/
theorem dist_planeMidpoint (p q : P) :
    dist p (MobilityMatters.Plane.midpoint p q) = dist p q / 2 := by
  rw [dist_eq_norm, dist_eq_norm]
  have h : p - MobilityMatters.Plane.midpoint p q = (1 / 2 : ℝ) • (p - q) := by
    unfold MobilityMatters.Plane.midpoint
    module
  rw [h, norm_smul]
  norm_num
  ring

theorem dest_midRule_single (F : Frame) (p q : P) :
    dest midRule F p {q} = MobilityMatters.Plane.midpoint p q := by
  unfold dest observe midRule
  simp only [Finset.image_singleton, Finset.card_singleton, Finset.sum_singleton, ↓reduceIte]
  rw [← toLocal_framed_self F p, Frame.toLocal_toGlobal_midpoint]

theorem dest_midRule_empty (F : Frame) (p : P) : dest midRule F p ∅ = p :=
  dest_zero F p ∅ (by simp [midRule, observe])

/-- A round of `midRule` from a configuration on two points with `dist p q / 2 ≤ δ`. -/
theorem twoPoint_step {n K : ℕ} {δ : ℝ} {fr : Fin n → Frame} {c c' : Config n} {p q : P}
    (hK : 1 ≤ K) (hpq : p ≠ q) (hc : ∀ j, c j = p ∨ c j = q) (hp : ∃ j, c j = p)
    (hq : ∃ j, c j = q) (hδ : dist p q / 2 ≤ δ) (h : RoundStep K δ midRule fr c c') (i : Fin n) :
    c' i = MobilityMatters.Plane.midpoint p q := by
  obtain ⟨S, hS, hm⟩ := h i
  rcases hc i with hi | hi
  · have ho : offPoints c i = {q} := by
      refine offPoints_eq_singleton (fun j hj => ?_) ?_
      · rcases hc j with h' | h'
        · exact absurd (h'.trans hi.symm) hj
        · exact h'
      · obtain ⟨j, hj⟩ := hq
        exact ⟨j, by rw [hj, hi]; exact Ne.symm hpq⟩
    rw [view_eq_singleton hK hS ho, hi, dest_midRule_single] at hm
    exact nonRigid_eq (by rw [dist_planeMidpoint]; exact hδ) hm
  · have ho : offPoints c i = {p} := by
      refine offPoints_eq_singleton (fun j hj => ?_) ?_
      · rcases hc j with h' | h'
        · exact h'
        · exact absurd (h'.trans hi.symm) hj
      · obtain ⟨j, hj⟩ := hp
        exact ⟨j, by rw [hj, hi]; exact hpq⟩
    rw [view_eq_singleton hK hS ho, hi, dest_midRule_single,
      MobilityMatters.Plane.midpoint_comm q p] at hm
    refine nonRigid_eq ?_ hm
    rw [MobilityMatters.Plane.midpoint_comm p q, dist_planeMidpoint, dist_comm]
    exact hδ

/-- A gathered configuration stays gathered under `midRule`. -/
theorem gathered_step {n K : ℕ} {δ : ℝ} {fr : Fin n → Frame} {c c' : Config n} {p : P}
    (hδ : 0 ≤ δ) (hc : ∀ j, c j = p) (h : RoundStep K δ midRule fr c c') (i : Fin n) :
    c' i = p := by
  obtain ⟨S, hS, hm⟩ := h i
  have ho : offPoints c i = ∅ := offPoints_eq_empty (fun j => (hc j).trans (hc i).symm)
  rw [view_eq_empty hS ho, dest_midRule_empty, hc i] at hm
  exact nonRigid_eq (by rw [dist_self]; exact hδ) hm

/-- Under the idle program no robot moves. -/
theorem idle_stays {n K : ℕ} {δ : ℝ} {start : Config n} {pos : ℕ → Config n} (hδ : 0 ≤ δ)
    (h : IsRun K δ idle start pos) (t : ℕ) : pos t = start := by
  obtain ⟨h0, fr, hs⟩ := h
  induction t with
  | zero => exact h0
  | succ t ih =>
    funext i
    obtain ⟨S, -, hm⟩ := hs t i
    rw [dest_zero (fr i) (pos t i) S rfl] at hm
    rw [nonRigid_eq (by rw [dist_self]; exact hδ) hm, ih]

/-! ## An admitted four-robot world -/

def pointA : P := EuclideanSpace.single 0 1

def pointB : P := EuclideanSpace.single 1 1

private theorem pointA_ne_zero : pointA ≠ 0 := by
  intro h
  have h₀ := congrArg (fun v : P => v 0) h
  simp [pointA] at h₀

private theorem pointB_ne_zero : pointB ≠ 0 := by
  intro h
  have h₁ := congrArg (fun v : P => v 1) h
  simp [pointB] at h₁

private theorem pointA_ne_pointB : pointA ≠ pointB := by
  intro h
  have h₀ := congrArg (fun v : P => v 0) h
  simp [pointA, pointB] at h₀

def start : Config 4 := ![0, 0, pointA, pointA]

private theorem start_cases (j : Fin 4) : start j = 0 ∨ start j = pointA := by
  fin_cases j <;> simp [start]

private theorem start_not_gathered : ¬ Gathered start := fun h => pointA_ne_zero (h 2 0)

def deltaW : ℝ := dist (0 : P) pointA / 2

theorem deltaW_pos : 0 < deltaW := by
  have := dist_pos.2 (Ne.symm pointA_ne_zero)
  unfold deltaW
  linarith

/-- Four robots, two at the origin and two at `pointA`, with `δ = dist 0 pointA / 2`. -/
def witness : World := ⟨4, deltaW, deltaW_pos, start⟩

theorem witness_admitted (assumptions : Assumptions) (K : ℕ → ℕ) {m : ℕ} (hm : m ≤ 4)
    (alg : Program) : (pointsDefectedModel assumptions K m).admits alg witness := hm

theorem witness_gathers {K : ℕ} (hK : 1 ≤ K) :
    GathersWithin K witness.δ midRule witness.start 1 := by
  rintro pos ⟨h0, fr, hs⟩
  have hn : ∀ t, pos (t + 1) = fun _ => MobilityMatters.Plane.midpoint 0 pointA := by
    intro t
    induction t with
    | zero =>
      funext i
      have hs0 := hs 0
      rw [h0] at hs0
      exact twoPoint_step hK (Ne.symm pointA_ne_zero) start_cases ⟨0, rfl⟩ ⟨2, rfl⟩
        le_rfl hs0 i
    | succ t ih =>
      funext i
      exact gathered_step deltaW_pos.le (fun j => congrFun ih j) (hs (t + 1)) i
  have h1 := hn 0
  refine ⟨by rw [h1]; exact fun _ _ => rfl, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_comm 1 k, hn, h1]

theorem witness_solves (assumptions : Assumptions) {K : ℕ → ℕ} {m : ℕ} (hK : 1 ≤ K 4) :
    (pointsDefectedModel assumptions K m).Solves midRule witness :=
  fun pos hp => ⟨1, witness_gathers hK pos hp⟩

/-- The round measure reads 1 on the non-gathered start. -/
theorem witness_time (assumptions : Assumptions) {K : ℕ → ℕ} {m : ℕ} (hK : 1 ≤ K 4) :
    (pointsDefectedModel assumptions K m).time midRule witness = 1 := by
  have hb : (pointsDefectedModel assumptions K m).timeBounded midRule witness :=
    ⟨1, witness_gathers hK⟩
  have hle := (time_le_iff hb).2 (witness_gathers hK)
  apply le_antisymm hle
  by_contra h
  have hz : (pointsDefectedModel assumptions K m).time midRule witness ≤ 0 := by omega
  have hr := someRun_isRun (K 4) witness.δ midRule witness.start
  have hg := ((time_le_iff hb).1 hz _ hr).1
  rw [hr.1] at hg
  exact start_not_gathered hg

theorem idle_fails (assumptions : Assumptions) (K : ℕ → ℕ) (m : ℕ) :
    ¬ (pointsDefectedModel assumptions K m).Solves idle witness := by
  intro h
  have hr := someRun_isRun (K 4) witness.δ idle witness.start
  obtain ⟨T, hT, -⟩ := h _ hr
  rw [idle_stays deltaW_pos.le hr T] at hT
  exact start_not_gathered hT

/-! ## The adversary's choice on four distinct points -/

def square : Config 4 := ![0, pointA, pointB, pointA + pointB]

private theorem pointAB_ne_zero : pointA + pointB ≠ 0 := by
  intro h
  have h₀ := congrArg (fun v : P => v 0) h
  simp [pointA, pointB] at h₀

private theorem pointA_ne_AB : pointA ≠ pointA + pointB := by
  intro h
  exact pointB_ne_zero (by simpa using congrArg (fun v => v - pointA) h.symm)

private theorem pointB_ne_AB : pointB ≠ pointA + pointB := by
  intro h
  exact pointA_ne_zero (by simpa using congrArg (fun v => v - pointB) h.symm)

private theorem square_off : offPoints square 0 = {pointA, pointB, pointA + pointB} := by
  ext x
  simp only [offPoints, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨j, hj, rfl⟩
    fin_cases j
    · exact absurd rfl hj
    · simp [square]
    · simp [square]
    · simp [square]
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by simpa [square] using pointA_ne_zero, rfl⟩
    · exact ⟨2, by simpa [square] using pointB_ne_zero, rfl⟩
    · exact ⟨3, by simpa [square] using pointAB_ne_zero, rfl⟩

/-- On four distinct points the robot at the origin has two legal Looks that differ: the
adversary decides which two of the three other points it sees. -/
theorem square_views :
    PointsView 2 square 0 {pointA, pointB} ∧ PointsView 2 square 0 {pointA, pointA + pointB} := by
  have h3 : (offPoints square 0).card = 3 := by
    rw [square_off, Finset.card_insert_of_notMem, Finset.card_pair pointB_ne_AB]
    simp [pointA_ne_pointB, pointB_ne_zero]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [square_off]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  · rw [h3, Finset.card_pair pointA_ne_pointB]
    rfl
  · rw [square_off]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  · rw [h3, Finset.card_pair pointA_ne_AB]
    rfl

end

end MobilityMatters.Survey.Gathering.DefectedPointsView
