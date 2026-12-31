module

public import MobilityMatters.Formalization.Framework.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

/-!
# Deterministic search with segment visibility

Robots start at the origin in a common Euclidean frame with a common clock. Each robot
follows its assigned trajectory before discovery. A target is detected on a closed
segment joining two linked robots. The known-radius model fixes the radius before
choosing the team. The unknown-radius model uses one team on all nonzero targets.

| Source | Lean declarations | Status |
| --- | --- | --- |
| Kranakis2026Segment §1.1, pp. 1–2, and §3.2, p. 9 | `Traj`, `Team`, `linked`, `seenAt`, `modelKnown`, `modelUnknown` | DEFINED |
| Kranakis2026Segment §3.2, p. 9, (11)–(12) | `detTime_isLeast`, `norm_le_of_seenAt` | PROVED |
| Kranakis2026Segment §3.2, pp. 9–10, (17)–(18) | `modelE`, `lower_unknown_of_lower_E` | DEFINED, PROVED (restriction) |
| Kranakis2026Segment §3.2, p. 9 (straight motion to a known point) | `rayTeam_detTime`, `known_ray_witness`, `stationaryTeam_misses` | PROVED (model witnesses) |
| Kranakis2026Segment Thms. 2.1, 3.1, 3.2, 4.1 | Eight search obligations in `Claims.segment_search` | STATED ONLY |
| Kranakis2026Disk Thm. 2.2 and the inherited search lower bound | Two disk evacuation obligations in `Claims.segment_search` | STATED ONLY (task #351) |
-/

namespace MobilityMatters.Assemble.SegmentSearch

open MobilityMatters.Formalization Set

noncomputable section

abbrev P := EuclideanSpace ℝ (Fin 2)

/-- A speed-at-most-one path, extended to real times. Detection uses only nonnegative times.
Every path on nonnegative times extends by waiting at the origin for negative times. -/
structure Traj where
  pos : ℝ → P
  start : pos 0 = 0
  lip : LipschitzWith 1 pos

/-- A deterministic tuple of robot paths, chosen independently of the hidden target. -/
abbrev Team (k : ℕ) := Fin k → Traj

inductive Vis where
  | cyclic
  | all
  deriving DecidableEq

/-- Cyclic visibility links consecutive robots in either order, including the wraparound. -/
def linked {k : ℕ} (vis : Vis) (i j : Fin k) : Prop :=
  i ≠ j ∧ (vis = .all ∨ j.val = (i.val + 1) % k ∨ i.val = (j.val + 1) % k)

theorem linked_cyclic_iff_all_two (i j : Fin 2) : linked .cyclic i j ↔ linked .all i j := by
  fin_cases i <;> fin_cases j <;> simp [linked]

/-- The target lies on the instantaneous closed segment of a linked pair. -/
def seenAt {k : ℕ} (vis : Vis) (T : Team k) (x : P) (t : ℝ) : Prop :=
  ∃ i j, linked vis i j ∧
    ∃ a ∈ Icc (0 : ℝ) 1, x = (1 - a) • (T i).pos t + a • (T j).pos t

def detectionTimes {k : ℕ} (vis : Vis) (T : Team k) (x : P) : Set ℝ :=
  {t | 0 ≤ t ∧ seenAt vis T x t}

def Detects {k : ℕ} (vis : Vis) (T : Team k) (x : P) : Prop :=
  (detectionTimes vis T x).Nonempty

/-- First detection time on targets the team detects. A miss fails `Detects`. -/
def detTime {k : ℕ} (vis : Vis) (T : Team k) (x : P) : ℝ :=
  sInf (detectionTimes vis T x)

private theorem isClosed_pairTimes {k : ℕ} (T : Team k) (x : P) (i j : Fin k) :
    IsClosed {t : ℝ | ∃ a ∈ Icc (0 : ℝ) 1,
      x = (1 - a) • (T i).pos t + a • (T j).pos t} := by
  let : CompactSpace (Icc (0 : ℝ) 1) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  let f : ℝ × Icc (0 : ℝ) 1 → P := fun p =>
    (1 - (p.2 : ℝ)) • (T i).pos p.1 + (p.2 : ℝ) • (T j).pos p.1
  have ha : Continuous (fun p : ℝ × Icc (0 : ℝ) 1 => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hf : Continuous f := by
    exact ((continuous_const.sub ha).smul ((T i).lip.continuous.comp continuous_fst)).add
      (ha.smul ((T j).lip.continuous.comp continuous_fst))
  have hclosed : IsClosed {p | x = f p} := isClosed_eq continuous_const hf
  have hproj := isClosedMap_fst_of_compactSpace _ hclosed
  convert hproj using 1
  ext t
  constructor
  · rintro ⟨a, ha', hx⟩
    exact ⟨(t, ⟨a, ha'⟩), hx, rfl⟩
  · rintro ⟨⟨s, a⟩, hx, rfl⟩
    exact ⟨a, a.property, hx⟩

theorem isClosed_detectionTimes {k : ℕ} (vis : Vis) (T : Team k) (x : P) :
    IsClosed (detectionTimes vis T x) := by
  have hpair (i j : Fin k) : IsClosed {t : ℝ | linked vis i j ∧
      ∃ a ∈ Icc (0 : ℝ) 1, x = (1 - a) • (T i).pos t + a • (T j).pos t} := by
    by_cases h : linked vis i j
    · simpa only [true_and, h] using isClosed_pairTimes T x i j
    · simp [h]
  have hseen : IsClosed {t | seenAt vis T x t} := by
    simpa only [seenAt, ← Set.ofPred_exists] using
      (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite (hpair i))
  exact isClosed_Ici.inter hseen

/-- For a detected target, the infimum is itself a detection time and no detection is earlier. -/
theorem detTime_isLeast {k : ℕ} {vis : Vis} {T : Team k} {x : P}
    (h : Detects vis T x) : IsLeast (detectionTimes vis T x) (detTime vis T x) := by
  have hb : BddBelow (detectionTimes vis T x) := ⟨0, fun _ ht => ht.1⟩
  exact ⟨(isClosed_detectionTimes vis T x).csInf_mem h hb, fun _ ht => csInf_le hb ht⟩

private theorem Traj.norm_pos_le (p : Traj) {t : ℝ} (ht : 0 ≤ t) : ‖p.pos t‖ ≤ t := by
  simpa [p.start, dist_zero_right, Real.dist_eq, abs_of_nonneg ht] using p.lip.dist_le_mul t 0

/-- At time `t`, a segment between reachable robot positions lies within the disk of radius `t`. -/
theorem norm_le_of_seenAt {k : ℕ} {vis : Vis} {T : Team k} {x : P} {t : ℝ}
    (ht : 0 ≤ t) (h : seenAt vis T x t) : ‖x‖ ≤ t := by
  obtain ⟨i, j, _, a, ha, rfl⟩ := h
  have ha' : 0 ≤ 1 - a := sub_nonneg.mpr ha.2
  calc
    _ ≤ ‖(1 - a) • (T i).pos t‖ + ‖a • (T j).pos t‖ := norm_add_le _ _
    _ = (1 - a) * ‖(T i).pos t‖ + a * ‖(T j).pos t‖ := by
      simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha', abs_of_nonneg ha.1]
    _ ≤ (1 - a) * t + a * t :=
      add_le_add (mul_le_mul_of_nonneg_left ((T i).norm_pos_le ht) ha')
        (mul_le_mul_of_nonneg_left ((T j).norm_pos_le ht) ha.1)
    _ = t := by ring

def targetModel (vis : Vis) (k : ℕ) (domain : P → Prop)
    (radius : P → ℝ) (assumptions : Assumptions) : Model where
  assumptions := assumptions
  World := {x : P // domain x}
  Algo := Team k
  goal T x := Detects vis T x.val
  Solves T x := Detects vis T x.val
  team _ := 0
  size _ := 0
  edges _ := 0
  degree _ := 0
  agents _ := k
  colours _ := 0
  bits _ _ := 0
  time _ _ := 0
  cost T x := detTime vis T x.val / radius x.val
  admits _ _ := True

/-- At a supplied positive radius the team may depend on the radius. -/
def modelKnown (vis : Vis) (k : ℕ) (d : ℝ) (assumptions : Assumptions := []) : Model :=
  targetModel vis k (fun x => ‖x‖ = d) (fun _ => d) assumptions

/-- One team must handle every nonzero target, at arbitrary positive distance. -/
def modelUnknown (vis : Vis) (k : ℕ) (assumptions : Assumptions := []) : Model :=
  targetModel vis k (fun x => x ≠ 0) (fun x => ‖x‖) assumptions

/-- The target class in Theorem 3.2, with three possible radii known in advance. -/
def ThreeCircles (x : P) : Prop :=
  ‖x‖ = 1 / 8 ∨ ‖x‖ = 1 / 4 ∨ ‖x‖ = 1

def modelE (vis : Vis) (assumptions : Assumptions := []) : Model :=
  targetModel vis 2 ThreeCircles (fun x => ‖x‖) assumptions

theorem ThreeCircles.ne_zero {x : P} (h : ThreeCircles x) : x ≠ 0 := by
  rintro rfl
  norm_num [ThreeCircles] at h

/-- The same target in the unrestricted model, with the same solve and cost predicates. -/
def eTargetToUnknown {vis : Vis} {assumptions : Assumptions}
    (x : (modelE vis assumptions).World) : (modelUnknown vis 2 assumptions).World :=
  ⟨x.val, ThreeCircles.ne_zero x.property⟩

/-- Restricting a solver on all nonzero targets gives a solver on the three circles. -/
theorem solves_E_of_solves_unknown {vis : Vis} {assumptions : Assumptions} {T : Team 2}
    (h : ∀ x, (modelUnknown vis 2 assumptions).Solves T x) :
    ∀ x, (modelE vis assumptions).Solves T x :=
  fun x => h (eTargetToUnknown x)

/-- A three-circle lower bound implies the same bound on the unrestricted target domain. -/
theorem lower_unknown_of_lower_E {vis : Vis} {assumptions : Assumptions} {r : ℝ}
    (h : RNeeds (modelE vis assumptions) r) : RNeeds (modelUnknown vis 2 assumptions) r := by
  intro T hsol ε hε
  obtain ⟨x, hx⟩ := h T (fun x _ => solves_E_of_solves_unknown (fun y => hsol y trivial) x) ε hε
  exact ⟨eTargetToUnknown x, hx⟩

/-- A robot can wait at the origin for the whole search. -/
def Traj.stationary : Traj where
  pos _ := 0
  start := rfl
  lip := LipschitzWith.of_dist_le_mul fun _ _ => by simp

def stationaryTeam (k : ℕ) : Team k := fun _ => Traj.stationary

theorem stationaryTeam_misses {k : ℕ} {vis : Vis} {x : P} (hx : x ≠ 0) :
    ¬ Detects vis (stationaryTeam k) x := by
  rintro ⟨t, _, i, j, _, a, _, h⟩
  exact hx (by simpa [stationaryTeam, Traj.stationary] using h)

def axisPoint (t : ℝ) : P := EuclideanSpace.single 0 t

def ray : Traj where
  pos := axisPoint
  start := by simp [axisPoint]
  lip := LipschitzWith.of_dist_le_mul fun s t => by
    simp [axisPoint]

/-- Robot zero moves along the first coordinate axis and the others wait. -/
def rayTeam (k : ℕ) : Team k := fun i => if i.val = 0 then ray else Traj.stationary

private theorem rayTeam_detectionTime {k : ℕ} (hk : 2 ≤ k) (vis : Vis) {d : ℝ} (hd : 0 ≤ d) :
    d ∈ detectionTimes vis (rayTeam k) (axisPoint d) := by
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have := congrArg Fin.val h
    simp [i, j] at this
  refine ⟨hd, i, j, ⟨hij, Or.inr (Or.inl ?_)⟩, 0, by simp, ?_⟩
  · exact (Nat.mod_eq_of_lt j.isLt).symm
  · simp [rayTeam, i, ray]

/-- The moving team detects its positive-axis target exactly at the speed-limit time. -/
theorem rayTeam_detTime {k : ℕ} (hk : 2 ≤ k) (vis : Vis) {d : ℝ} (hd : 0 ≤ d) :
    detTime vis (rayTeam k) (axisPoint d) = d := by
  have hhit := rayTeam_detectionTime hk vis hd
  have h := detTime_isLeast ⟨d, hhit⟩
  refine le_antisymm (h.2 hhit) ?_
  have hnorm := norm_le_of_seenAt h.1.1 h.1.2
  simpa [axisPoint, Real.norm_eq_abs, abs_of_nonneg hd] using hnorm

/-- For any supplied positive radius, a two-robot team is admitted and detects a target at cost
one. The stationary team is also admitted and misses the same target. -/
theorem known_ray_witness (vis : Vis) {d : ℝ} (hd : 0 < d)
    (assumptions : Assumptions := []) :
    let M := modelKnown vis 2 d assumptions
    ∃ T x, M.admits T x ∧ M.Solves T x ∧ M.cost T x = 1 ∧
      M.admits (stationaryTeam 2) x ∧ ¬ M.Solves (stationaryTeam 2) x := by
  have hx : ‖axisPoint d‖ = d := by
    simp [axisPoint, Real.norm_eq_abs, abs_of_pos hd]
  refine ⟨rayTeam 2, ⟨axisPoint d, hx⟩, trivial, ⟨d, rayTeam_detectionTime le_rfl vis hd.le⟩,
    ?_, trivial, stationaryTeam_misses ?_⟩
  · change detTime vis (rayTeam 2) (axisPoint d) / d = 1
    rw [rayTeam_detTime le_rfl vis hd.le, div_self hd.ne']
  · intro h
    change axisPoint d = 0 at h
    rw [h, norm_zero] at hx
    exact hd.ne' hx.symm

end
end MobilityMatters.Assemble.SegmentSearch
