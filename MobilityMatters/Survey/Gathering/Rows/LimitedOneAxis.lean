module

public import MobilityMatters.Formalization.Bound.Gathering.LimitedOneAxis
public import MobilityMatters.Survey.Gathering.Shared.DupBrStep
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Assemble.Plane.ComposeAdmissible
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Convex

@[expose] public section

/-!
# Gathering, variant `limited_one_axis`: teams of two robots (hub task 6085)

**The two rows of this variant stay STATED ONLY.** They ask for one program that gathers every
team at a point, which is the survey's open question; the source gathers on a segment only (ruling
of hub task 861). This file is a partial result: the case of two robots, and the engine part for
every team.

| source | Lean name | status |
|---|---|---|
| row `obligation_Poudel2021TimeOptimal_limited_one_axis_0` (every team, at a point) | none | STATED ONLY; neither the row nor its negation is proved. [Poudel2021TimeOptimal] Theorem 1 (p. 4) gathers on a horizontal segment only; gathering at a point is the survey's open question (audit #861) |
| row `obligation_optimal_colours_limited_one_axis` | none | STATED ONLY: its upper half is the row above |
| the same claim for teams of at most two robots (own program, not from the paper) | `two_robots_claim` | PROVED |
| `open_limited_one_axis_gathering_0` as generated (no program gathers every team of at most two robots) | `not_open_limited_one_axis_gathering_0` | its negation is PROVED; the survey's question, about every team, stays open |
| event runs of a destination rule in global coordinates, every team | `compute_rule`, `gRun`, `solves_of_gRun` | PROVED |

* **Program** (`pairDest`): a robot that sees the other strictly higher goes to it; two robots at
  the same height both go to the apex above their midpoint; otherwise the robot stays. The rule
  commutes with the reflection in the vertical axis, so a common North is enough
  (`pairDest_ok`).
* **Proof** (`two_gather`): from two points of the same height the first robot to move is strictly
  higher from then on (`Launch`, `launch_step`), or both go to the apex (`Meet`). A strictly lower
  robot follows the other one and never passes it (`Chase`, `chase_step`); the leader stays once it
  has arrived.
* **For a proof for every team**: give a rule `D`, prove `Dest.OK D`, and prove that every
  `GRun D` from a connected start gathers; `solves_of_gRun` then gives the generated model.

**Declared deviations.** The frames are chosen again at every activation (engine finding
PE-frames-per-activation), so `two_robots_claim` holds against a stronger adversary than a fixed
frame per robot. No time bound is proved. Robots may start at the same point.

`snapshot_inv` is a private copy of `BhagatCrashOneAxisRule.br_inv`, built on the shared
`DupBrStep.br_step`: importing that file puts the import closure over the budget of 60 files.
-/

namespace MobilityMatters.Survey.Gathering.RowsLimitedOneAxis

open MobilityMatters MobilityMatters.Formalization MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Plane

noncomputable section

/-! ## Programs given by a destination rule -/

/-- A **destination rule**: the destination of a robot at the first argument that sees the points
of the second. -/
abbrev Dest := P → Finset P → P

/-- The rule can be computed by robots with a common North, a common unit and visibility
radius 1: it commutes with every frame that fixes the North and has scale 1, and it does not
depend on points farther than 1. -/
structure Dest.OK (D : Dest) : Prop where
  /-- the rule commutes with the frames of the variant -/
  frame : ∀ (F : Frame), F.R 0 1 = 0 → F.R 1 1 = 1 → F.scale = 1 → ∀ p S,
    F.toGlobal (D (F.toLocal p) (S.image F.toLocal)) = D p S
  /-- points out of the visibility range do not count -/
  far : ∀ p (S S' : Finset P), (∀ x, dist x p ≤ 1 → (x ∈ S ↔ x ∈ S')) → D p S = D p S'

/-- The uniform program of a destination rule: no colour, no memory. -/
def prog (D : Dest) : PlaneUniformProgram axes_limited_one_axis where
  c := 1
  init := ()
  initLight := ()
  compute := fun _ v => ((), (), D v.own v.seen)

/-- The program as an algorithm of the generated model. -/
def algo (D : Dest) : model_limited_one_axis.Algo :=
  ⟨prog D, Compose.Parts.uniform_admissible parts_limited_one_axis
    axes_limited_one_axis goal_limited_one_axis rfl (prog D)⟩

/-- An event run of the program of a rule. -/
abbrev Run (D : Dest) (k : ℕ) (F : Multiset P) :=
  PlaneEventRun axes_limited_one_axis (((prog D).run k).at F)

/-- The frames of the run's Looks fix the North and have the common unit. -/
abbrev FramesOK {D : Dest} {k : ℕ} {F : Multiset P} (r : Run D k F) : Prop :=
  parts_limited_one_axis.framesOkRun axes_limited_one_axis (((prog D).run k).at F) r.adv

variable {D : Dest} {k : ℕ} {F : Multiset P}

/-- **Run invariant**: a robot holding a snapshot took it with one of the adversary's choices of
the run, and its own entry of the snapshot is its current position. -/
private theorem snapshot_inv {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (r : Assemble.PlaneEvents.ERun sys alg paths) :
    ∀ t i a cf, (r.state t).phase i = .looked a cf →
      (∃ m, a = r.adv m) ∧ (cf i).1 = ((r.state t).conf i).1.1 := by
  intro t
  induction t with
  | zero =>
    intro i a cf h
    simp [Assemble.PlaneEvents.ERun.state] at h
  | succ t ih =>
    exact MobilityMatters.Survey.Gathering.Shared.DupBrStep.br_step (fun a => ∃ m, a = r.adv m) (r.state t) (r.adv t) (r.ev t) ih ⟨t, rfl⟩

private theorem seen_positions (frame : Frame) (c : Config k) (i : Fin k) :
    Common.Multiplicity.observe .none (visiblePositions (.limited 1) frame c i) =
      (insert (c i) ((visibleRobots (.limited 1) c i).image c)).image frame.toLocal := by
  apply Finset.ext
  intro x
  rw [Common.Multiplicity.observe_none_mem]
  simp only [visiblePositions, Multiset.mem_cons, Multiset.mem_map, Finset.mem_val,
    Finset.mem_image, Finset.mem_insert]
  constructor
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨c i, Or.inl rfl, rfl⟩
    · exact ⟨c j, Or.inr ⟨j, hj, rfl⟩, rfl⟩
  · rintro ⟨y, (rfl | ⟨j, hj, rfl⟩), rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨j, hj, rfl⟩

private theorem global_destination (hD : D.OK) (frame : Frame) (c : Config k) (i : Fin k)
    (h01 : frame.R 0 1 = 0) (h11 : frame.R 1 1 = 1) (hs : frame.scale = 1) :
    frame.toGlobal (D (frame.toLocal (c i))
      (Common.Multiplicity.observe .none (visiblePositions (.limited 1) frame c i))) =
      D (c i) (Finset.univ.image c) := by
  rw [seen_positions, hD.frame frame h01 h11 hs]
  apply hD.far
  intro x hd
  simp only [Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨j, _, rfl⟩)
    · exact ⟨i, Finset.mem_univ i, rfl⟩
    · exact ⟨j, Finset.mem_univ j, rfl⟩
  · rintro ⟨j, _, rfl⟩
    by_cases hji : j = i
    · subst j
      exact Or.inl rfl
    · refine Or.inr ⟨j, ?_, rfl⟩
      have hdist : dist (c i) (c j) ≤ 1 := by rwa [dist_comm]
      simp only [visibleRobots, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hji, hdist⟩

/-- **The Compute in global coordinates**: a robot holding a snapshot starts moving to the
destination of its current position and of all the positions of the snapshot. -/
theorem compute_rule (hD : D.OK) (r : Run D k F) (hfr : FramesOK r) :
    ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      (r.state (t + 1)).phase i =
        .moving (D (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) := by
  intro t i a cf hev hph
  obtain ⟨⟨m, hm⟩, hpos⟩ := snapshot_inv r t i a cf hph
  let adv : PlaneAdv k := a
  have hframe : (adv.frames i).R 0 1 = 0 ∧ (adv.frames i).R 1 1 = 1 := by
    have h := (PlaneUnit.withUnit.left hfr) m i
    rw [← hm] at h
    exact mem_oneAxisFrames_similarity.1 h
  have hscale : (adv.frames i).scale = 1 := by
    have hall : ∀ t j, ((show PlaneAdv k from r.adv t).frames j).scale = 1 :=
      PlaneUnit.withUnit.holds hfr
    simpa only [adv, hm] using hall m i
  have hdest := global_destination hD (adv.frames i) (fun j => ((cf j).1 : P)) i
    hframe.1 hframe.2 hscale
  have hp : r.posAt t i = (cf i).1 := hpos.symm
  rw [hp]
  show ((r.state t).run _ _ (r.adv t) (r.ev t)).phase i = _
  rw [hev]
  simp only [EState.run, hph, Function.update_self]
  exact congrArg (Phase.moving
    (sys := PlaneAlgo.system axes_limited_one_axis (((prog D).run k).at F))) hdest

/-! ## Runs as positions and targets -/

/-- The point at which the current cycle ends; the own position for a waiting robot. -/
def planned (r : Run D k F) (t : ℕ) (i : Fin k) : P :=
  match (r.state t).phase i with
  | .idle => r.posAt t i
  | .looked _ cf => D (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))
  | .moving q => q

/-- **A Look of robot `i` at time `t`**, read on positions `p` and targets `q`: the robot had
reached its target, gets the destination of the current configuration as its new target, and
nothing else changes. -/
def LookAt (D : Dest) (p q : ℕ → Fin k → P) (t : ℕ) (i : Fin k) : Prop :=
  q t i = p t i ∧ q (t + 1) i = D (p t i) (Finset.univ.image (p t)) ∧
    (∀ j, j ≠ i → q (t + 1) j = q t j) ∧ p (t + 1) = p t

/-- **Fair runs in global coordinates**: every step is a Look of one robot, or leaves the targets
and moves robots towards them; every target is reached; every robot looks again and again. -/
structure GRun (D : Dest) (p q : ℕ → Fin k → P) : Prop where
  /-- every robot waits at the start -/
  init : q 0 = p 0
  /-- the two kinds of steps -/
  step : ∀ t, (∃ i, LookAt D p q t i) ∨
    (q (t + 1) = q t ∧ ∀ i, p (t + 1) i ∈ segment ℝ (p t i) (q t i))
  /-- every target is reached -/
  reach : ∀ t i, ∃ u ≥ t, p u i = q t i
  /-- fairness -/
  look : ∀ t i, ∃ u ≥ t, LookAt D p q u i

private theorem phase_ne {r : Run D k F} {t : ℕ} {i : Fin k}
    (h : ∀ x, r.ev t = x → x ≠ .look i ∧ x ≠ .compute i ∧ x ≠ .arrive i) :
    (r.state (t + 1)).phase i = (r.state t).phase i := by
  rcases he : r.ev t with _ | j | j | ⟨j, q⟩ | j
  · simp only [ERun.state, he, EState.run]
  · have hij : i ≠ j := by rintro rfl; exact (h _ he).1 rfl
    cases hp : (r.state t).phase j <;>
      simp only [ERun.state, he, EState.run, hp, Function.update_of_ne hij]
  · have hij : i ≠ j := by rintro rfl; exact (h _ he).2.1 rfl
    cases hp : (r.state t).phase j <;>
      simp only [ERun.state, he, EState.run, hp, Function.update_of_ne hij]
  · cases hp : (r.state t).phase j <;> simp only [ERun.state, he, EState.run, hp]
    split <;> rfl
  · have hij : i ≠ j := by rintro rfl; exact (h _ he).2.2 rfl
    cases hp : (r.state t).phase j <;>
      simp only [ERun.state, he, EState.run, hp, Function.update_of_ne hij]

private theorem pos_cases (r : Run D k F) (t : ℕ) (i : Fin k) :
    r.posAt (t + 1) i = r.posAt t i ∨
      ∃ y : P, (r.state t).phase i = .moving y ∧
        (r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) y ∨ r.posAt (t + 1) i = y) :=
  EState.pos_run (r.state t) (r.adv t) (r.ev t) i

private theorem pos_still (r : Run D k F) (t : ℕ) (i : Fin k)
    (hn : ∀ y : P, (r.state t).phase i ≠ .moving y) :
    r.posAt (t + 1) i = r.posAt t i := by
  rcases pos_cases r t i with h | ⟨y, hp, _⟩
  · exact h
  · exact (hn y hp).elim

private theorem pos_look (r : Run D k F) {t : ℕ} {i : Fin k} (he : r.ev t = .look i) :
    r.posAt (t + 1) = r.posAt t := by
  funext j
  change (((r.state t).run _ _ (r.adv t) (r.ev t)).conf j).1.1 = ((r.state t).conf j).1.1
  rw [he]
  cases hp : (r.state t).phase i <;> simp only [EState.run, hp]

/-- What an event does to the targets: a successful Look, or nothing. -/
private theorem planned_cases (hD : D.OK) (r : Run D k F) (hfr : FramesOK r) (t : ℕ) :
    (∃ i, r.Looks t i ∧ LookAt D r.posAt (planned r) t i) ∨
      ((∀ i, ¬ r.Looks t i) ∧ planned r (t + 1) = planned r t) := by
  have same : ∀ i, (r.state (t + 1)).phase i = (r.state t).phase i →
      planned r (t + 1) i = planned r t i := by
    intro i hs
    rcases hp : (r.state t).phase i with _ | ⟨a, cf⟩ | y
    · have hpos := pos_still r t i (by simp [hp])
      simp only [planned, hs, hp, hpos]
    · have hpos := pos_still r t i (by simp [hp])
      simp only [planned, hs, hp, hpos]
    · simp only [planned, hs, hp]
      rfl
  by_cases hL : ∃ i, r.Looks t i
  · obtain ⟨i, hl⟩ := hL
    refine Or.inl ⟨i, hl, ?_, ?_, ?_, pos_look r hl.1⟩
    · simp only [planned, hl.2]
    · have h1 : (r.state (t + 1)).phase i = .looked (r.adv t) (r.state t).seen := by
        simp only [ERun.state, hl.1, EState.run, hl.2, Function.update_self]
      simp only [planned, h1, pos_look r hl.1]
      rfl
    · intro j hj
      refine same j (phase_ne fun x hx => ?_)
      rw [hl.1] at hx
      subst hx
      exact ⟨fun h => hj (by cases h; rfl), by simp, by simp⟩
  · have hN : ∀ i, ¬ r.Looks t i := fun i h => hL ⟨i, h⟩
    refine Or.inr ⟨hN, funext fun i => ?_⟩
    rcases he : r.ev t with _ | j | j | ⟨j, q⟩ | j
    · exact same i (phase_ne fun x hx => by rw [he] at hx; subst hx; simp)
    · by_cases hij : i = j
      · subst hij
        apply same
        rcases hp : (r.state t).phase i with _ | ⟨a, cf⟩ | y
        · exact (hN i ⟨he, hp⟩).elim
        · simp only [ERun.state, he, EState.run, hp]
        · simp only [ERun.state, he, EState.run, hp]
      · exact same i (phase_ne fun x hx => by
          rw [he] at hx; subst hx
          exact ⟨fun h => hij (by cases h; rfl), by simp, by simp⟩)
    · by_cases hij : i = j
      · subst hij
        rcases hp : (r.state t).phase i with _ | ⟨a, cf⟩ | y
        · apply same
          simp only [ERun.state, he, EState.run, hp]
        · have hnew := compute_rule hD r hfr t i a cf he hp
          simp only [planned, hnew, hp]
        · apply same
          simp only [ERun.state, he, EState.run, hp]
      · exact same i (phase_ne fun x hx => by
          rw [he] at hx; subst hx
          exact ⟨by simp, fun h => hij (by cases h; rfl), by simp⟩)
    · exact same i (phase_ne fun x hx => by rw [he] at hx; subst hx; simp)
    · by_cases hij : i = j
      · subst hij
        rcases hp : (r.state t).phase i with _ | ⟨a, cf⟩ | y
        · apply same
          simp only [ERun.state, he, EState.run, hp]
        · apply same
          simp only [ERun.state, he, EState.run, hp]
        · have h1 : (r.state (t + 1)).phase i = .idle := by
            simp only [ERun.state, he, EState.run, hp, Function.update_self]
          have h2 : r.posAt (t + 1) i = y := by
            change (((r.state t).run _ _ (r.adv t) (r.ev t)).conf i).1.1 = y
            rw [he]
            exact EState.pos_arrive _ _ _ hp
          simp only [planned, h1, hp, h2]
          rfl
      · exact same i (phase_ne fun x hx => by
          rw [he] at hx; subst hx
          exact ⟨by simp, by simp, fun h => hij (by cases h; rfl)⟩)

private theorem pos_segment (r : Run D k F) (t : ℕ) (i : Fin k) :
    r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) (planned r t i) := by
  rcases pos_cases r t i with hpos | ⟨y, hp, hseg | hpos⟩
  · rw [hpos]
    exact left_mem_segment ℝ _ _
  · simpa only [planned, hp] using hseg
  · rw [planned, hp, hpos]
    exact right_mem_segment ℝ _ _

/-- A waiting robot stays waiting without a Look; a busy one stays busy without a completion. -/
private theorem idle_step (r : Run D k F) (t : ℕ) (i : Fin k) :
    ((r.state t).phase i = .idle → ¬ r.Looks t i → (r.state (t + 1)).phase i = .idle) ∧
    ((r.state t).phase i ≠ .idle → ¬ r.Completes t i → (r.state (t + 1)).phase i ≠ .idle) := by
  have hne : ∀ j, i ≠ j → (r.ev t = .look j ∨ r.ev t = .compute j ∨ r.ev t = .arrive j) →
      (r.state (t + 1)).phase i = (r.state t).phase i := by
    intro j hij h
    refine phase_ne fun x hx => ?_
    rcases h with h | h | h <;> rw [h] at hx <;> subst hx <;>
      refine ⟨?_, ?_, ?_⟩ <;> simp [Ne.symm hij]
  constructor
  · intro hi hl
    rcases he : r.ev t with _ | j | j | ⟨j, q⟩ | j
    · rw [phase_ne fun x hx => by rw [he] at hx; subst hx; simp, hi]
    · by_cases hij : i = j
      · subst hij; exact (hl ⟨he, hi⟩).elim
      · rw [hne j hij (Or.inl he), hi]
    · by_cases hij : i = j
      · subst hij; simp only [ERun.state, he, EState.run, hi]
      · rw [hne j hij (Or.inr (Or.inl he)), hi]
    · rw [phase_ne fun x hx => by rw [he] at hx; subst hx; simp, hi]
    · by_cases hij : i = j
      · subst hij; simp only [ERun.state, he, EState.run, hi]
      · rw [hne j hij (Or.inr (Or.inr he)), hi]
  · intro hi hc
    rcases he : r.ev t with _ | j | j | ⟨j, q⟩ | j
    · rwa [phase_ne fun x hx => by rw [he] at hx; subst hx; simp]
    · by_cases hij : i = j
      · subst hij
        rcases hp : (r.state t).phase i with _ | ⟨a, cf⟩ | y
        · exact (hi hp).elim
        · simp [ERun.state, he, EState.run, hp]
        · simp [ERun.state, he, EState.run, hp]
      · rwa [hne j hij (Or.inl he)]
    · by_cases hij : i = j
      · subst hij
        rcases hp : (r.state t).phase i with _ | ⟨a, cf⟩ | y
        · exact (hi hp).elim
        · simp [ERun.state, he, EState.run, hp]
        · simp [ERun.state, he, EState.run, hp]
      · rwa [hne j hij (Or.inr (Or.inl he))]
    · rwa [phase_ne fun x hx => by rw [he] at hx; subst hx; simp]
    · by_cases hij : i = j
      · subst hij
        rcases hp : (r.state t).phase i with _ | ⟨a, cf⟩ | y
        · exact (hi hp).elim
        · simp [ERun.state, he, EState.run, hp]
        · exact (hc ⟨he, y, hp⟩).elim
      · rwa [hne j hij (Or.inr (Or.inr he))]

/-- **Every fair event run is a fair run in global coordinates** (every team, every rule). -/
theorem gRun (hD : D.OK) (r : Run D k F) (hfr : FramesOK r) (hf : r.Fair) :
    GRun D r.posAt (planned r) where
  init := rfl
  step t := by
    rcases planned_cases hD r hfr t with ⟨i, _, h⟩ | ⟨_, h⟩
    · exact Or.inl ⟨i, h⟩
    · exact Or.inr ⟨h, pos_segment r t⟩
  reach t i := by
    by_cases hi : (r.state t).phase i = .idle
    · exact ⟨t, le_rfl, by rw [planned, hi]⟩
    by_contra hno
    have key : ∀ d, (r.state (t + d)).phase i ≠ .idle ∧ planned r (t + d) i = planned r t i := by
      intro d
      induction d with
      | zero => exact ⟨hi, rfl⟩
      | succ d ih =>
        have hc : ¬ r.Completes (t + d) i := by
          rintro ⟨he, y, hp⟩
          refine hno ⟨t + d + 1, by omega, ?_⟩
          rw [← ih.2, planned, hp]
          change (((r.state (t + d)).run _ _ (r.adv (t + d)) (r.ev (t + d))).conf i).1.1 = y
          rw [he]
          exact EState.pos_arrive _ _ _ hp
        refine ⟨(idle_step r (t + d) i).2 ih.1 hc, ?_⟩
        rw [← ih.2]
        rcases planned_cases hD r hfr (t + d) with ⟨j, hl, h⟩ | ⟨_, h⟩
        · exact h.2.2.1 i (by rintro rfl; exact ih.1 hl.2)
        · exact congrFun h i
    obtain ⟨c, hc, he, y, hp⟩ := hf i t
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
    refine hno ⟨t + d + 1, by omega, ?_⟩
    rw [← (key d).2, planned, hp]
    change (((r.state (t + d)).run _ _ (r.adv (t + d)) (r.ev (t + d))).conf i).1.1 = y
    rw [he]
    exact EState.pos_arrive _ _ _ hp
  look t i := by
    have hl : ∃ u ≥ t, r.Looks u i := by
      obtain ⟨a, hta, he, y, hp⟩ := hf i t
      obtain ⟨b, hab, _, z, hz⟩ := hf i (a + 1)
      by_contra h
      have hn (v : ℕ) (hv : t ≤ v) : ¬ r.Looks v i := fun hl => h ⟨v, hv, hl⟩
      have hi (d : ℕ) : (r.state (a + 1 + d)).phase i = .idle := by
        induction d with
        | zero => simp only [ERun.state, he, EState.run, hp, Function.update_self]
        | succ d ih => exact (idle_step r (a + 1 + d) i).1 ih (hn _ (by omega))
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [hi d] at hz
      cases hz
    obtain ⟨u, hu, hl⟩ := hl
    rcases planned_cases hD r hfr u with ⟨j, hj, h⟩ | ⟨hn, _⟩
    · have : j = i := by
        have := hj.1.symm.trans hl.1
        cases this; rfl
      exact ⟨u, hu, this ▸ h⟩
    · exact (hn i hl).elim

/-! ## The two-robot rule -/

/-- The move towards one other robot at the relative position `v`: go there if it is strictly
higher; meet at the apex above the midpoint if it is at the same height; otherwise stay. -/
def hop (v : P) : P :=
  if 0 < v 1 then v else if v 1 = 0 then !₂[v 0 / 2, |v 0| / 2] else 0

/-- **The rule**: the sum of the moves towards the visible robots (for a team of two there is at
most one other point). -/
def pairDest : Dest := fun p S => p + ∑ x ∈ S.filter (fun x => dist x p ≤ 1), hop (x - p)

theorem p_ext {x y : P} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

theorem hop_zero : hop 0 = 0 := by
  apply p_ext <;> simp [hop]

/-- A frame of the variant in coordinates: a translation, and possibly the reflection in the
vertical axis. -/
theorem frame_coords (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) (hs : F.scale = 1) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ (∀ x : P, (F.toLocal x) 0 = e * (x 0 - F.origin 0)) ∧
      (∀ x : P, (F.toLocal x) 1 = x 1 - F.origin 1) ∧
      (∀ x : P, (F.toGlobal x) 0 = e * x 0 + F.origin 0) ∧
      (∀ x : P, (F.toGlobal x) 1 = x 1 + F.origin 1) := by
  have hO := F.orthogonal
  have e01 := congrFun (congrFun hO 0) 1
  have e00 := congrFun (congrFun hO 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, h01, h11] at e01 e00
  have h10 : F.R 1 0 = 0 := by simpa using e01
  rw [h10] at e00
  have h00 : F.R 0 0 = 1 ∨ F.R 0 0 = -1 := by
    apply mul_self_eq_one_iff.1
    simpa using e00
  refine ⟨F.R 0 0, h00, ?_, ?_, ?_, ?_⟩ <;> intro x <;>
    simp [Frame.toLocal, Frame.toGlobal, hs,
      Matrix.transpose_apply, h01, h11, h10] <;> ring

theorem pairDest_ok : Dest.OK pairDest where
  frame := by
    intro F h01 h11 hs p S
    obtain ⟨e, he, l0, l1, g0, g1⟩ := frame_coords F h01 h11 hs
    have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
    have hab : ∀ a : ℝ, |e * a| = |a| := by
      intro a; rcases he with rfl | rfl <;> simp
    have hinj : Function.Injective F.toLocal := by
      intro x y h
      have h0 := congrArg (fun z : P => z 0) h
      have h1 := congrArg (fun z : P => z 1) h
      simp only [l0, l1] at h0 h1
      refine p_ext ?_ (by linarith)
      have : e * (e * (x 0 - F.origin 0)) = e * (e * (y 0 - F.origin 0)) := by rw [h0]
      rw [← mul_assoc, ← mul_assoc, hee] at this
      linarith
    have hdist : ∀ x y : P, dist (F.toLocal x) (F.toLocal y) = dist x y := by
      intro x y
      rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
      congr 1
      simp only [Fin.sum_univ_two, l0, l1, Real.dist_eq, sq_abs]
      linear_combination ((x 0 - y 0) ^ 2) * hee
    have hfil : (S.image F.toLocal).filter (fun x => dist x (F.toLocal p) ≤ 1) =
        (S.filter (fun x => dist x p ≤ 1)).image F.toLocal := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, h⟩
        exact ⟨x, ⟨hx, by rwa [hdist] at h⟩, rfl⟩
      · rintro ⟨x, ⟨hx, h⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, by rwa [hdist]⟩
    have h0 : ∀ x : P, (hop (F.toLocal x - F.toLocal p)) 0 = e * (hop (x - p)) 0 := by
      intro x
      have a0 : (F.toLocal x - F.toLocal p) 0 = e * (x - p) 0 := by
        simp only [PiLp.sub_apply, l0]; ring
      have a1 : (F.toLocal x - F.toLocal p) 1 = (x - p) 1 := by
        simp only [PiLp.sub_apply, l1]; ring
      unfold hop
      rw [a1]
      split_ifs
      · exact a0
      · simp only [a0]
        simp [mul_div_assoc]
      · simp
    have h1 : ∀ x : P, (hop (F.toLocal x - F.toLocal p)) 1 = (hop (x - p)) 1 := by
      intro x
      have a0 : (F.toLocal x - F.toLocal p) 0 = e * (x - p) 0 := by
        simp only [PiLp.sub_apply, l0]; ring
      have a1 : (F.toLocal x - F.toLocal p) 1 = (x - p) 1 := by
        simp only [PiLp.sub_apply, l1]; ring
      unfold hop
      rw [a1]
      split_ifs
      · exact a1
      · simp only [a0, hab]
        simp
      · simp
    unfold pairDest
    rw [hfil, Finset.sum_image (fun x _ y _ h => hinj h)]
    apply p_ext
    · rw [g0]
      simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, h0, l0, ← Finset.mul_sum]
      linear_combination (p 0 - F.origin 0 +
        ∑ x ∈ S.filter (fun x => dist x p ≤ 1), (hop (x - p)) 0) * hee
    · rw [g1]
      simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, h1, l1]
      ring
  far := by
    intro p S S' h
    have : S.filter (fun x => dist x p ≤ 1) = S'.filter (fun x => dist x p ≤ 1) := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨a, b⟩ => ⟨(h x b).1 a, b⟩, fun ⟨a, b⟩ => ⟨(h x b).2 a, b⟩⟩
    simp only [pairDest, this]

/-! ## Two robots gather -/

/-- The rule for a team of two. -/
theorem pairDest_two (c : Fin 2 → P) {i j : Fin 2} (hij : i ≠ j) (hd : dist (c i) (c j) ≤ 1) :
    pairDest (c i) (Finset.univ.image c) = c i + hop (c j - c i) := by
  have hall : ∀ m : Fin 2, m = i ∨ m = j := by
    intro m; revert hij; fin_cases i <;> fin_cases j <;> fin_cases m <;> simp
  have himg : (Finset.univ.image c).filter (fun x => dist x (c i) ≤ 1) = {c i, c j} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨m, rfl⟩, _⟩
      rcases hall m with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨i, rfl⟩, by simp⟩
      · exact ⟨⟨j, rfl⟩, by rwa [dist_comm]⟩
  unfold pairDest
  rw [himg]
  by_cases h : c i = c j
  · rw [← h]; simp [hop_zero]
  · rw [Finset.sum_pair h]; simp [hop_zero]

/-- Without a visible robot at or above its height a robot stays. -/
theorem pairDest_stay (c : Fin 2 → P) {i j : Fin 2} (hij : i ≠ j)
    (h : c j = c i ∨ (c j) 1 < (c i) 1) :
    pairDest (c i) (Finset.univ.image c) = c i := by
  have hall : ∀ m : Fin 2, m = i ∨ m = j := by
    intro m; revert hij; fin_cases i <;> fin_cases j <;> fin_cases m <;> simp
  unfold pairDest
  rw [Finset.sum_eq_zero, add_zero]
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hx
  obtain ⟨⟨m, rfl⟩, _⟩ := hx
  rcases hall m with rfl | rfl
  · simp [hop_zero]
  · rcases h with h | h
    · rw [h]; simp [hop_zero]
    · have h1 : (c m - c i) 1 < 0 := by simp only [PiLp.sub_apply]; linarith
      simp only [hop, ite_eq_right (not_lt.2 h1.le), ite_eq_right h1.ne]

/-- The common target of two robots at the same height. -/
def apex (a b : P) : P := !₂[(a 0 + b 0) / 2, a 1 + |a 0 - b 0| / 2]

theorem apex_comm {a b : P} (h : a 1 = b 1) : apex a b = apex b a := by
  apply p_ext
  · simp [apex]; ring
  · simp [apex, h, abs_sub_comm (a 0) (b 0)]

theorem add_hop_same {a b : P} (h : a 1 = b 1) : a + hop (b - a) = apex a b := by
  have h1 : (b - a) 1 = 0 := by simp only [PiLp.sub_apply]; linarith
  have h2 : ¬ (0 : ℝ) < (b - a) 1 := by rw [h1]; exact lt_irrefl _
  rw [hop, ite_eq_right h2, ite_eq_left h1]
  apply p_ext
  · simp [apex]; ring
  · simp [apex, abs_sub_comm (a 0) (b 0)]

theorem add_hop_up {a b : P} (h : a 1 < b 1) : a + hop (b - a) = b := by
  have h1 : 0 < (b - a) 1 := by simp only [PiLp.sub_apply]; linarith
  rw [hop, ite_eq_left h1]
  abel

theorem apex_up {a b : P} (h : a 1 = b 1) (hne : a ≠ b) : a 1 < (apex a b) 1 := by
  have h0 : a 0 - b 0 ≠ 0 := fun h' => hne (p_ext (by linarith) h)
  have := abs_pos.2 h0
  simp only [apex, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linarith

theorem dist_apex {a b : P} (h : a 1 = b 1) : dist a (apex a b) ≤ dist a b := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, apex, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, h]
  have := sq_abs (a 0 - b 0)
  nlinarith [sq_nonneg (a 0 - b 0)]

/-- A step on the way to a strictly higher target (or none): where the robot can be. -/
theorem seg_up {a b x : P} (hx : x ∈ segment ℝ a b) (h : a = b ∨ a 1 < b 1) :
    (x = a ∨ a 1 < x 1) ∧ (x = b ∨ x 1 < b 1) := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
  have hv : (s • a + t • b) 1 = s * a 1 + t * b 1 := by simp
  rcases h with rfl | h
  · have : s • a + t • a = a := by rw [← add_smul, hst, one_smul]
    exact ⟨Or.inl this, Or.inl this⟩
  · constructor
    · rcases ht.eq_or_lt with h0 | h0
      · left; rw [← h0] at hst ⊢; simp at hst; simp [hst]
      · right; rw [hv, show s = 1 - t by linarith]
        nlinarith [mul_pos h0 (sub_pos.2 h)]
    · rcases hs.eq_or_lt with h0 | h0
      · left; rw [← h0] at hst ⊢; simp at hst; simp [hst]
      · right; rw [hv, show t = 1 - s by linarith]
        nlinarith [mul_pos h0 (sub_pos.2 h)]

theorem seg_dist {a b x c : P} (hx : x ∈ segment ℝ a b) (ha : dist a c ≤ 1) (hb : dist b c ≤ 1) :
    dist x c ≤ 1 :=
  (convex_closedBall c 1).segment_subset (Metric.mem_closedBall.2 ha) (Metric.mem_closedBall.2 hb) hx

/-- **Launch**: the robots are at two points of the same height, and the target of each is its
own position or the common apex. -/
def Launch (p q : Fin 2 → P) : Prop :=
  p 0 ≠ p 1 ∧ (p 0) 1 = (p 1) 1 ∧ dist (p 0) (p 1) ≤ 1 ∧ ∀ i, q i = p i ∨ q i = apex (p 0) (p 1)

/-- **Meet at `T`**: the target of both robots is `T`, and each is there or lower. -/
def Meet (T : P) (p q : Fin 2 → P) : Prop :=
  ∀ i, q i = T ∧ (p i = T ∨ (p i) 1 < T 1)

/-- **Chase**: robot `i` follows robot `j`. The target of `i` is the position of `j` or a lower
point; every point involved is within the visibility range. -/
def Chase (i j : Fin 2) (p q : Fin 2 → P) : Prop :=
  (p i = q i ∨ (p i) 1 < (q i) 1) ∧ (q i = p j ∨ (q i) 1 < (p j) 1) ∧
    (p j = q j ∨ (p j) 1 < (q j) 1) ∧ dist (q i) (p j) ≤ 1 ∧ dist (q i) (q j) ≤ 1 ∧
    dist (p j) (q j) ≤ 1

variable {p q : ℕ → Fin 2 → P}

theorem meet_step (h : GRun pairDest p q) {T : P} {t : ℕ} (hm : Meet T (p t) (q t)) :
    Meet T (p (t + 1)) (q (t + 1)) := by
  rcases h.step t with ⟨i, hi, hq, hoth, hp⟩ | ⟨hq, hp⟩
  · intro m
    rw [hp]
    by_cases hmi : m = i
    · subst hmi
      refine ⟨?_, (hm m).2⟩
      obtain ⟨j, hj⟩ : ∃ j : Fin 2, m ≠ j := ⟨1 - m, by fin_cases m <;> decide⟩
      have hT : p t m = T := hi.symm.trans (hm m).1
      rw [hq, pairDest_stay (p t) hj (by rw [hT]; exact (hm j).2), hT]
    · rw [hoth m hmi]; exact hm m
  · intro m
    rw [hq]
    refine ⟨(hm m).1, ?_⟩
    have hs := hp m
    rw [(hm m).1] at hs
    exact (seg_up hs (hm m).2).2

theorem chase_step (h : GRun pairDest p q) {i j : Fin 2} (hij : i ≠ j) {t : ℕ}
    (hc : Chase i j (p t) (q t)) :
    Chase i j (p (t + 1)) (q (t + 1)) ∧ q (t + 1) j = q t j ∧
      (LookAt pairDest p q t i → q (t + 1) i = p t j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  have hall : ∀ m : Fin 2, m = i ∨ m = j := by
    intro m; revert hij; fin_cases i <;> fin_cases j <;> fin_cases m <;> simp
  have hlook : LookAt pairDest p q t i → q (t + 1) i = p t j := by
    rintro ⟨hi, hq, -, -⟩
    rw [hi] at h2 h4
    rw [hq, pairDest_two (p t) hij h4]
    rcases h2 with h2 | h2
    · rw [← h2]; simp [hop_zero]
    · exact add_hop_up h2
  rcases h.step t with ⟨m, hl⟩ | ⟨hq, hp⟩
  · rcases hall m with rfl | rfl
    · have h7 := hlook hl
      obtain ⟨hi, -, hoth, hp⟩ := hl
      have h8 := hoth j hij.symm
      refine ⟨?_, h8, fun _ => h7⟩
      unfold Chase
      rw [hp, h7, h8]
      rw [hi] at h2
      exact ⟨h2, Or.inl rfl, h3, by simp, h6, h6⟩
    · obtain ⟨hi, hq, hoth, hp⟩ := hl
      have h8 := hoth i hij
      have h9 : q (t + 1) m = q t m := by
        rw [hq, pairDest_stay (p t) hij.symm, hi]
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact Or.inl (h1.trans h2)
        · right; rw [h1]; exact h2
        · right; rw [← h2]; exact h1
        · exact Or.inr (h1.trans h2)
      refine ⟨?_, h9, hlook⟩
      unfold Chase
      rw [hp, h8, h9]
      exact ⟨h1, h2, h3, h4, h5, h6⟩
  · refine ⟨?_, congrFun hq j, hlook⟩
    have hi := seg_up (hp i) h1
    have hj := seg_up (hp j) h3
    unfold Chase
    rw [hq]
    refine ⟨hi.2, ?_, hj.2, ?_, h5, ?_⟩
    · rcases hj.1 with e | e
      · rw [e]; exact h2
      · rcases h2 with h2 | h2
        · right; rw [h2]; exact e
        · exact Or.inr (h2.trans e)
    · rw [dist_comm]
      exact seg_dist (hp j) (by rwa [dist_comm]) (by rwa [dist_comm])
    · exact seg_dist (hp j) h6 (by simp)

theorem launch_step (h : GRun pairDest p q) {t : ℕ} (hl : Launch (p t) (q t)) :
    (Launch (p (t + 1)) (q (t + 1)) ∧ p (t + 1) = p t) ∨
      (∃ T, Meet T (p (t + 1)) (q (t + 1))) ∨
      ∃ i j, i ≠ j ∧ Chase i j (p (t + 1)) (q (t + 1)) := by
  obtain ⟨hne, hh, hd, hq⟩ := hl
  set T := apex (p t 0) (p t 1) with hT
  have up0 : (p t 0) 1 < T 1 := apex_up hh hne
  have up1 : (p t 1) 1 < T 1 := hh ▸ up0
  have d0 : dist (p t 0) T ≤ 1 := (dist_apex hh).trans hd
  have d1 : dist (p t 1) T ≤ 1 := by
    rw [hT, apex_comm hh]
    exact (dist_apex hh.symm).trans (by rwa [dist_comm])
  have up : ∀ i, (p t i) 1 < T 1 := by intro i; fin_cases i; exacts [up0, up1]
  have dT : ∀ i, dist (p t i) T ≤ 1 := by intro i; fin_cases i; exacts [d0, d1]
  rcases h.step t with ⟨i, hi, hqi, hoth, hp⟩ | ⟨hq', hp⟩
  · left
    refine ⟨?_, hp⟩
    unfold Launch
    rw [hp]
    refine ⟨hne, hh, hd, fun m => ?_⟩
    by_cases hmi : m = i
    · subst hmi
      right
      rw [hqi]
      fin_cases m
      · exact (pairDest_two (p t) (i := 0) (j := 1) (by decide) hd).trans (add_hop_same hh)
      · exact ((pairDest_two (p t) (i := 1) (j := 0) (by decide) (by rwa [dist_comm])).trans
          (add_hop_same hh.symm)).trans (apex_comm hh).symm
    · rw [hoth m hmi]; exact hq m
  · -- one robot waits and the other goes to the apex: the waiting one follows
    have one : ∀ i j : Fin 2, i ≠ j → q t i = p t i → q t j = T → (p t i) 1 = (p t j) 1 →
        dist (p t i) (p t j) ≤ 1 →
        p (t + 1) = p t ∨ Chase i j (p (t + 1)) (q (t + 1)) := by
      intro i j hij ei ej hhij hdij
      have hall : ∀ m : Fin 2, m = i ∨ m = j := by
        intro m; revert hij; fin_cases i <;> fin_cases j <;> fin_cases m <;> simp
      have pi : p (t + 1) i = p t i := by
        have := hp i
        rw [ei, segment_same] at this
        exact this
      have hj := hp j
      rw [ej] at hj
      have sj := seg_up hj (Or.inr (up j))
      rcases sj.1 with e | e
      · left
        funext m
        rcases hall m with rfl | rfl
        · exact pi
        · exact e
      · right
        unfold Chase
        rw [hq', pi, ei, ej]
        refine ⟨Or.inl rfl, Or.inr (by rw [hhij]; exact e), sj.2, ?_, dT i, ?_⟩
        · rw [dist_comm]
          exact seg_dist hj (by rwa [dist_comm]) (by rw [dist_comm]; exact dT i)
        · exact seg_dist hj (dT j) (by simp)
    have stay : p (t + 1) = p t → Launch (p (t + 1)) (q (t + 1)) ∧ p (t + 1) = p t := by
      intro e
      refine ⟨?_, e⟩
      unfold Launch
      rw [e, hq']
      exact ⟨hne, hh, hd, hq⟩
    rcases hq 0 with e0 | e0 <;> rcases hq 1 with e1 | e1
    · left
      apply stay
      funext m
      have := hp m
      have hm : q t m = p t m := by fin_cases m; exacts [e0, e1]
      rw [hm, segment_same] at this
      exact this
    · rcases one 0 1 (by decide) e0 e1 hh hd with e | e
      · exact Or.inl (stay e)
      · exact Or.inr (Or.inr ⟨0, 1, by decide, e⟩)
    · rcases one 1 0 (by decide) e1 e0 hh.symm (by rwa [dist_comm]) with e | e
      · exact Or.inl (stay e)
      · exact Or.inr (Or.inr ⟨1, 0, by decide, e⟩)
    · right; left
      refine ⟨T, fun m => ?_⟩
      have hm : q t m = T := by fin_cases m; exacts [e0, e1]
      have := hp m
      rw [hm] at this
      rw [hq']
      exact ⟨hm, (seg_up this (Or.inr (up m))).2⟩

theorem meet_gathers (h : GRun pairDest p q) {T : P} {t : ℕ} (hm : Meet T (p t) (q t)) :
    ∃ U x, ∀ u ≥ U, ∀ i, p u i = x := by
  have hall : ∀ u ≥ t, Meet T (p u) (q u) := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => exact hm
    | succ u _ ih => exact meet_step h ih
  have hst : ∀ i, ∃ U ≥ t, ∀ u ≥ U, p u i = T := by
    intro i
    obtain ⟨U, hU, e⟩ := h.reach t i
    refine ⟨U, hU, fun u hu => ?_⟩
    induction u, hu using Nat.le_induction with
    | base => exact e.trans (hm i).1
    | succ u hu ih =>
      rcases h.step u with ⟨m, _, _, _, hp⟩ | ⟨_, hp⟩
      · rw [hp]; exact ih
      · have := hp i
        rw [(hall u (hU.trans hu) i).1, ih, segment_same] at this
        exact this
  obtain ⟨U0, -, h0⟩ := hst 0
  obtain ⟨U1, -, h1⟩ := hst 1
  refine ⟨max U0 U1, T, fun u hu i => ?_⟩
  fin_cases i
  · exact h0 u (le_trans (le_max_left _ _) hu)
  · exact h1 u (le_trans (le_max_right _ _) hu)

theorem chase_gathers (h : GRun pairDest p q) {i j : Fin 2} (hij : i ≠ j) {t : ℕ}
    (hc : Chase i j (p t) (q t)) : ∃ U x, ∀ u ≥ U, ∀ m, p u m = x := by
  have hall : ∀ m : Fin 2, m = i ∨ m = j := by
    intro m; revert hij; fin_cases i <;> fin_cases j <;> fin_cases m <;> simp
  have hC : ∀ u ≥ t, Chase i j (p u) (q u) ∧ q u j = q t j := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => exact ⟨hc, rfl⟩
    | succ u _ ih => exact ⟨(chase_step h hij ih.1).1, (chase_step h hij ih.1).2.1.trans ih.2⟩
  have stay : ∀ m u, p u m = q u m → p (u + 1) m = p u m := by
    intro m u e
    rcases h.step u with ⟨_, _, _, _, hp⟩ | ⟨_, hp⟩
    · rw [hp]
    · have := hp m
      rw [← e, segment_same] at this
      exact this
  -- the leader arrives and stays
  obtain ⟨U, hU, e⟩ := h.reach t j
  have hj : ∀ u ≥ U, p u j = q t j := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => exact e
    | succ u hu ih => rw [stay j u (ih.trans (hC u (hU.trans hu)).2.symm), ih]
  -- the follower looks after that, and its target is the leader's point from then on
  obtain ⟨V, hV, hl⟩ := h.look U i
  have hi : ∀ u ≥ V + 1, q u i = q t j := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => rw [(chase_step h hij (hC V (hU.trans hV)).1).2.2 hl, hj V hV]
    | succ u hu ih =>
      have hUu : U ≤ u := by omega
      rcases h.step u with ⟨m, hm⟩ | ⟨hq, _⟩
      · rcases hall m with rfl | rfl
        · rw [(chase_step h hij (hC u (hU.trans hUu)).1).2.2 hm, hj u hUu]
        · rw [hm.2.2.1 i hij, ih]
      · rw [hq, ih]
  obtain ⟨W, hW, e'⟩ := h.reach (V + 1) i
  have hi' : ∀ u ≥ W, p u i = q t j := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => rw [e', hi _ le_rfl]
    | succ u hu ih => rw [stay i u (ih.trans (hi u (hW.trans hu)).symm), ih]
  refine ⟨W, q t j, fun u hu m => ?_⟩
  rcases hall m with rfl | rfl
  · exact hi' u hu
  · exact hj u (by omega)

theorem launch_gathers (h : GRun pairDest p q) {t : ℕ} (hl : Launch (p t) (q t)) :
    ∃ U x, ∀ u ≥ U, ∀ m, p u m = x := by
  by_contra hno
  have hL : ∀ u ≥ t, Launch (p u) (q u) ∧ p u = p t := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => exact ⟨hl, rfl⟩
    | succ u _ ih =>
      rcases launch_step h ih.1 with h1 | ⟨T, h1⟩ | ⟨i, j, hij, h1⟩
      · exact ⟨h1.1, h1.2.trans ih.2⟩
      · exact (hno (meet_gathers h h1)).elim
      · exact (hno (chase_gathers h hij h1)).elim
  obtain ⟨u, hu, -, hq, -, -⟩ := h.look t 0
  obtain ⟨⟨hne, hh, hd, -⟩, e⟩ := hL u hu
  rw [pairDest_two (p u) (i := 0) (j := 1) (by decide) hd, add_hop_same hh] at hq
  obtain ⟨v, hv, hr⟩ := h.reach (u + 1) 0
  have h2 := apex_up hh hne
  rw [← hq, ← hr, (hL v (by omega)).2, e] at h2
  exact lt_irrefl _ h2

/-- **Two robots gather** in every fair run from two points at distance at most 1. -/
theorem two_gather (h : GRun pairDest p q) (hd : dist (p 0 0) (p 0 1) ≤ 1) :
    ∃ U x, ∀ u ≥ U, ∀ m, p u m = x := by
  have hq := h.init
  have ch : ∀ i j : Fin 2, i ≠ j → dist (p 0 i) (p 0 j) ≤ 1 →
      (p 0 i = p 0 j ∨ (p 0 i) 1 < (p 0 j) 1) → ∃ U x, ∀ u ≥ U, ∀ m, p u m = x := by
    intro i j hij hdij hlt
    refine chase_gathers h hij (t := 0) ?_
    unfold Chase
    rw [hq]
    exact ⟨Or.inl rfl, hlt, Or.inl rfl, hdij, hdij, by simp⟩
  rcases lt_trichotomy ((p 0 0) 1) ((p 0 1) 1) with hlt | heq | hgt
  · exact ch 0 1 (by decide) hd (Or.inr hlt)
  · by_cases hne : p 0 0 = p 0 1
    · exact ch 0 1 (by decide) hd (Or.inl hne)
    · refine launch_gathers h (t := 0) ⟨hne, heq, hd, fun i => Or.inl ?_⟩
      rw [hq]
  · exact ch 1 0 (by decide) (by rwa [dist_comm]) (Or.inr hgt)

/-! ## Over the generated model -/

/-- **From global runs to the model**: a rule whose fair global runs from the start of `w` all
gather solves the instance `w` (every team; the bridge for any later rule). -/
theorem solves_of_gRun (hD : D.OK) (w : model_limited_one_axis.World)
    (hG : ∀ p q : ℕ → Fin w.1.1 → P, GRun D p q → p 0 = w.1.2.start →
      ∃ U x, ∀ u ≥ U, ∀ i, p u i = x) :
    model_limited_one_axis.Solves (algo D) w := by
  change (Compose.modelOf axes_limited_one_axis goal_limited_one_axis
      (parts_limited_one_axis.readings axes_limited_one_axis
        goal_limited_one_axis)).Solves
    (Compose.uniformRun axes_limited_one_axis goal_limited_one_axis
      (parts_limited_one_axis.readings axes_limited_one_axis goal_limited_one_axis)
      (parts_limited_one_axis.admitsIdle axes_limited_one_axis
        goal_limited_one_axis rfl)
      (algo D) () w.1.1) w
  have hrun : Compose.uniformRun axes_limited_one_axis goal_limited_one_axis
      (parts_limited_one_axis.readings axes_limited_one_axis goal_limited_one_axis)
      (parts_limited_one_axis.admitsIdle axes_limited_one_axis
        goal_limited_one_axis rfl)
      (algo D) () w.1.1 = ⟨w.1.1, (prog D).run w.1.1, (algo D).2 w.1.1 w.2.1⟩ := by
    unfold Compose.uniformRun
    exact dite_eq_left w.2.1
  rw [hrun]
  refine ⟨rfl, ?_⟩
  rw [ite_eq_left (show (parts_limited_one_axis.readings axes_limited_one_axis
    goal_limited_one_axis).events from ⟨rfl, rfl⟩)]
  intro h r d hadm
  obtain ⟨hinit, hfr, hfault, hfair, -⟩ := Compose.Parts.eventAdmitted.core hadm
  have hz : d.crashed.ncard ≤ 0 := hfault.2
  have hno : d.crashed = ∅ := (Set.ncard_eq_zero hfault.1).mp (Nat.le_zero.mp hz)
  have hfair' : r.Fair := fun i T =>
    hfair i (by simp [hno]) (PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ rfl) r i) T
  have hr0 : r.posAt 0 = w.1.2.start := by
    cases h
    funext i
    change ((r.c₀ i).1.1 : P) = _
    rw [hinit]
    rfl
  obtain ⟨U, x, hU⟩ := hG _ _ (gRun hD r hfr hfair') hr0
  exact ⟨U, x, fun t ht i => hU t ht i⟩

/-- The two-robot rule solves every admitted instance with two robots. -/
theorem pair_solves (w : model_limited_one_axis.World) (hw2 : w.1.1 ≤ 2) :
    model_limited_one_axis.Solves (algo pairDest) w := by
  apply solves_of_gRun pairDest_ok
  have hw := (Compose.Parts.wellFormed_iff parts_limited_one_axis axes_limited_one_axis
    goal_limited_one_axis w.1).mp w.2
  have hstart : (MobilityMatters.Survey.Scattering.visibilityGraph 1 w.1.2.start).Connected :=
    hw.2.2.2
  have hk : 2 ≤ w.1.1 := w.2.1
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  obtain rfl : k = 2 := le_antisymm hw2 hk
  intro p q hG h0
  refine two_gather hG ?_
  rw [h0]
  obtain ⟨j, hj⟩ := hstart.preconnected.exists_adj_of_nontrivial 0
  have hj1 : j = 1 := by
    have := hj.ne
    fin_cases j
    · exact (this rfl).elim
    · rfl
  subst hj1
  simp only [MobilityMatters.Survey.Scattering.visibilityGraph, SimpleGraph.fromRel_adj,
    Plane.SeesLimited] at hj
  rcases hj.2 with h | h
  · exact h
  · rw [dist_comm]; exact h

/-- **Teams of at most two robots gather at a point** in the generated model, with no colour:
one common axis, visibility radius 1, rigid moves, ASYNC, every connected start. This is the row
`obligation_Poudel2021TimeOptimal_limited_one_axis_0` with the team class `≤ 2` in place of all
teams; it is **not** the row. -/
theorem two_robots_claim :
    ClaimT model_limited_one_axis (Bound.atMost (fun _ => 2)) (Bound.atMost (fun _ => 0))
      Bound.finite Bound.finite := by
  refine ⟨algo pairDest, 0,
    ⟨⟨⟨⟨2, ⟨fun _ => 0, 0⟩⟩, by change 2 ≤ 2; omega, trivial, ?_⟩,
      Compose.composeT_admits _ _ _ _, ?_⟩, ?_, trivial, trivial,
      fun w hw => pair_solves w hw.2⟩⟩
  · exact Compose.connected_const (by norm_num) 1 (by norm_num) 0
  · exact le_refl 2
  · intro w _
    exact le_of_eq rfl

/-- **The generated open question is answered negatively as it is stated**:
`open_limited_one_axis_gathering_0` says that no program gathers every team of at most two
robots, and `two_robots_claim` gives one. The survey's question (every team) stays open. -/
theorem not_open_limited_one_axis_gathering_0 :
    ¬ Claims.gathering.open_limited_one_axis_gathering_0_at_model := by
  intro h
  obtain ⟨alg, C, hM⟩ := two_robots_claim
  exact h ⟨alg, C, hM.finite⟩

end

end MobilityMatters.Survey.Gathering.RowsLimitedOneAxis
