module

public import MobilityMatters.Formalization.Bound.PatternFormation.Chirality
public import MobilityMatters.Survey.PatternFormation.Shared.DupExistsIsseccentre
public import MobilityMatters.Formalization.Bound.PatternFormation.AsyncDisoriented
public import MobilityMatters.Formalization.Bound.PatternFormation.OpaqueLights
public import MobilityMatters.Assemble.Plane.ComposeAdmissible
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Pattern formation: SEC centres, two symmetricity facts and the class witnesses

Hub task 1408 (#305 F7, #307 C5).  Library lemmas about the class predicates of
`Survey/PatternFormation/Goal.lean` and the non-vacuity witnesses (`_at_model_inhabited`, #706
rule) of the async-disoriented, chirality and opaque-lights class rows.  Every witness uses the
idle uniform program (`composeT_admits_here`, the statement of `Compose.composeT_admits`: the uniform model admits every instance for every
program).

| Source | Lean name | Status |
| --- | --- | --- |
| [Fujinaga2015Pattern] p.743, `c(P)`: an SEC centre of a nonempty finite multiset exists | `exists_isSECCentre` | PROVED |
| uniqueness of the SEC centre | — | NOT STATED (`symmetricity` quantifies over SEC centres, so it is not needed) |
| regular partitions: `m ∣ |F|`; the partition into points | `dvd_card_of_hasRegularPartition`, `hasRegularPartition_one` | PROVED |
| sanity (#305 review): `ρ = 1` for the asymmetric set `{(0,0),(1,0),(0,1),(1,2)}` | `symmetricity_asym4` | PROVED |
| sanity (#305 review): `ρ = 3` for the equilateral triangle inscribed in the unit circle | `symmetricity_triangle` (SEC centre: `isSECCentre_triangle`) | PROVED |
| [Cicerone2019Asynchronous] Def 6: a scalene start is a leader configuration | `isLeaderConfig_lead3` | PROVED |
| witness `obligation_Cicerone2019Asynchronous_async_disoriented_1_at_model_inhabited` | same name | PROVED (three robots at `(0,0),(1,0),(0,2)`) |
| witness `obligation_optimal_colours_async_disoriented_at_model_inhabited` | same name | PROVED (same instance) |
| witness `obligation_Cicerone2021Solving_chirality_0_at_model_inhabited` | same name | PROVED (`n = 3`, pattern = the start's snapshot, `ρ ∣ ρ`) |
| witness `obligation_Cicerone2020Methodology_chirality_1_at_model_inhabited` | same name | PROVED (same instance) |
| witness `obligation_optimal_colours_chirality_at_model_inhabited` | same name | PROVED (same instance) |
| witness `obligation_Dieudonne2010Leader_chirality_2_at_model_inhabited` | same name | PROVED (four robots on the asymmetric set, `ρ(R) = 1`) |
| witness `obligation_Bose2021Opaque_opaque_lights_0_at_model_inhabited` (#307 C5) | same name | PROVED (three robots in `lead3`, `not_mirrorPaired_three`) |

Method for `ρ`: a part of a regular partition into `m`-gons has `m` points, so `m ∣ |F|`; for
`m ∈ {2, 4}` every part is symmetric about the centre (rotation by `π`), and the asymmetric set is
not point-symmetric about any centre.  The triangle's SEC radius is `1`: for any centre `c'` the
sum of the squared distances to the three vertices is `3 + 3|c'|² ≥ 3`.
-/

namespace MobilityMatters.Survey.PatternFormation.ClassWitnesses

open MobilityMatters.Plane MobilityMatters.Survey.PatternFormation
open MobilityMatters.Survey.PatternFormation.Models

noncomputable section

/-! ## Item 1: an SEC centre exists -/

/-- **SEC-centre existence** (shared proof in `Shared.DupExistsIsseccentre`). -/
theorem exists_isSECCentre (F : Multiset P) (hF : F ≠ 0) : ∃ c, IsSECCentre F c :=
  MobilityMatters.Survey.PatternFormation.Shared.DupExistsIsseccentre.exists_isSECCentre F hF

/-! ## Regular partitions -/

/-- If `h : HasRegularPartition F c m`, then `F` is the sum of parts each of which is a regular `m`-gon about `c`, hence each part has `m` points. Therefore `m ∣ Multiset.card F`. -/
theorem dvd_card_of_hasRegularPartition {F : Multiset P} {c : P} {m : ℕ}
    (h : HasRegularPartition F c m) : m ∣ Multiset.card F :=
  MobilityMatters.Survey.PatternFormation.Shared.DupExistsIsseccentre.dvd_card_of_hasRegularPartition h

/-- For every multiset `F` and centre `c`, `HasRegularPartition F c 1` holds: take the parts to be the singletons `{p}` for `p ∈ F`, each a regular `1`-gon about `c` by `isRegularGon_one`. -/
theorem hasRegularPartition_one (F : Multiset P) (c : P) : HasRegularPartition F c 1 :=
  ⟨F.map (fun p => {p}), Multiset.sum_map_singleton F, fun Q hQ => by
    obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hQ
    exact isRegularGon_one c p⟩

/-- The coordinate `0` of the point `pt a b` is `a`. -/
theorem pt_apply_zero (a b : ℝ) : pt a b 0 = a := MobilityMatters.Survey.PatternFormation.Shared.DupExistsIsseccentre.pt_apply_zero a b
/-- The coordinate `1` of the point `pt a b` is `b`. -/
theorem pt_apply_one (a b : ℝ) : pt a b 1 = b := MobilityMatters.Survey.PatternFormation.Shared.DupExistsIsseccentre.pt_apply_one a b

/-- Two points built by `pt` are equal exactly when their first coordinates are equal and their second coordinates are equal: `pt a b = pt a' b'` iff `a = a' ∧ b = b'`. -/
theorem pt_eq_pt {a b a' b' : ℝ} : pt a b = pt a' b' ↔ a = a' ∧ b = b' := MobilityMatters.Survey.PatternFormation.Shared.DupExistsIsseccentre.pt_eq_pt

/-- Rotations about the same centre `c` compose by adding angles: rotating `p` about `c` by `b` and then by `a` is the same as rotating `p` about `c` by `a + b`. -/
theorem rotAbout_add (c : P) (a b : ℝ) (p : P) :
    rotAbout c a (rotAbout c b p) = rotAbout c (a + b) p := by
  simp only [rotAbout, pt_apply_zero, pt_apply_one, Real.cos_add, Real.sin_add, pt_eq_pt]
  constructor <;> ring

/-- If the angles `a` and `b` are equal, or differ by `2 * Real.pi` (`b = a + 2 * Real.pi`), then rotating `p` about `c` by `a` gives the same point as rotating it by `b`. -/
theorem rotAbout_angle_eq {c p : P} {a b : ℝ} (h : a = b ∨ b = a + 2 * Real.pi) :
    rotAbout c a p = rotAbout c b p := by
  rcases h with rfl | rfl
  · rfl
  · unfold rotAbout; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Rotation about `c` by `Real.pi` sends `x` to the point symmetric to `x` in `c`: the coordinates are `2 * c 0 - x 0` and `2 * c 1 - x 1`. -/
theorem rotAbout_pi (c x : P) : rotAbout c Real.pi x = pt (2 * c 0 - x 0) (2 * c 1 - x 1) := by
  simp only [rotAbout, Real.cos_pi, Real.sin_pi, pt_eq_pt]
  constructor <;> ring

/-- A regular `2`-gon or `4`-gon about `c` is symmetric about `c`. -/
theorem rotAbout_pi_mem {c : P} {m : ℕ} (hm : m = 2 ∨ m = 4) {Q : Multiset P}
    (hQ : IsRegularGon c m Q) {x : P} (hx : x ∈ Q) : rotAbout c Real.pi x ∈ Q := by
  obtain ⟨p, rfl⟩ := hQ
  obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hx
  rw [rotAbout_add]
  apply Multiset.mem_map.2
  have hj' : j < m := by
    obtain ⟨i, rfl⟩ := (by simpa using hj : ∃ i : Fin m, (i : ℕ) = j)
    exact i.isLt
  rcases hm with rfl | rfl
  · interval_cases j
    · exact ⟨1, by simp, rotAbout_angle_eq (by left; push_cast; ring)⟩
    · exact ⟨0, by simp, rotAbout_angle_eq (by right; push_cast; ring)⟩
  · interval_cases j
    · exact ⟨2, by simp, rotAbout_angle_eq (by left; push_cast; ring)⟩
    · exact ⟨3, by simp, rotAbout_angle_eq (by left; push_cast; ring)⟩
    · exact ⟨0, by simp, rotAbout_angle_eq (by right; push_cast; ring)⟩
    · exact ⟨1, by simp, rotAbout_angle_eq (by right; push_cast; ring)⟩

/-! ## Item 2a: an asymmetric 4-point set -/

/-- Four robots at `(0,0)`, `(1,0)`, `(0,1)`, `(1,2)`. -/
def asymStart : Config 4 := ![pt 0 0, pt 1 0, pt 0 1, pt 1 2]

/-- Their snapshot, the asymmetric 4-point set. -/
def asym4 : Multiset P := strongSnapshot asymStart

/-- A point `x` belongs to `asym4`, the snapshot of `asymStart`, exactly when `x` is one of `pt 0 0`, `pt 1 0`, `pt 0 1` or `pt 1 2`. -/
theorem mem_asym4 {x : P} : x ∈ asym4 ↔ x = pt 0 0 ∨ x = pt 1 0 ∨ x = pt 0 1 ∨ x = pt 1 2 := by
  simp [asym4, strongSnapshot, asymStart]

/-- The asymmetric set `asym4` has exactly `4` points, counted with multiplicity. -/
theorem card_asym4 : Multiset.card asym4 = 4 := by simp [asym4, strongSnapshot]

/-- `asymStart` is injective: distinct robot indices in `Fin 4` have distinct starting positions. -/
theorem asymStart_injective : Function.Injective asymStart := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [asymStart, pt_eq_pt] at h ⊢

/-- For any centre `c` and any `m` with `hm : m = 2 ∨ m = 4`, `asym4` has no regular partition into regular `m`-gons about `c`: each part would be symmetric about `c` under rotation by `π`, but the four points are not closed under that symmetry. -/
theorem not_hasRegularPartition_asym4 (c : P) (m : ℕ) (hm : m = 2 ∨ m = 4) :
    ¬ HasRegularPartition asym4 c m := by
  rintro ⟨parts, hsum, hQ⟩
  have inv : ∀ x ∈ asym4, pt (2 * c 0 - x 0) (2 * c 1 - x 1) ∈ asym4 := by
    intro x hx
    have hx' : x ∈ Multiset.join parts := by show x ∈ parts.sum; rw [hsum]; exact hx
    obtain ⟨Q, hQp, hxQ⟩ := Multiset.mem_join.1 hx'
    rw [← hsum, ← rotAbout_pi]
    exact Multiset.mem_join.2 ⟨Q, hQp, rotAbout_pi_mem hm (hQ Q hQp) hxQ⟩
  have h1 := mem_asym4.1 (inv (pt 0 0) (mem_asym4.2 (Or.inl rfl)))
  have h2 := mem_asym4.1 (inv (pt 1 0) (mem_asym4.2 (Or.inr (Or.inl rfl))))
  have h3 := mem_asym4.1 (inv (pt 0 1) (mem_asym4.2 (Or.inr (Or.inr (Or.inl rfl)))))
  simp only [pt_apply_zero, pt_apply_one, pt_eq_pt] at h1 h2 h3
  rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
  rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
  rcases h3 with ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩ <;> linarith

/-- **Item 2a**: `ρ = 1` for the asymmetric 4-point set. -/
theorem symmetricity_asym4 : symmetricity asym4 = 1 := by
  unfold symmetricity
  apply IsGreatest.csSup_eq
  refine ⟨⟨one_pos, ?_⟩, ?_⟩
  · obtain ⟨c, hc⟩ := exists_isSECCentre asym4 (by
      intro h; have := card_asym4; rw [h] at this; simp at this)
    exact ⟨c, hc, hasRegularPartition_one asym4 c⟩
  · rintro m ⟨hm0, c, -, hpart⟩
    have hd := dvd_card_of_hasRegularPartition hpart
    rw [card_asym4] at hd
    have hle : m ≤ 4 := Nat.le_of_dvd (by norm_num) hd
    by_contra hlt
    have : m = 2 ∨ m = 4 := by interval_cases m <;> omega
    exact not_hasRegularPartition_asym4 c m this hpart

/-! ## Item 2b: the equilateral triangle -/

/-- The equilateral triangle inscribed in the unit circle about the origin. -/
def triangle : Multiset P :=
  (Finset.univ : Finset (Fin 3)).val.map
    (fun j => rotAbout 0 (2 * Real.pi * ((j : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) (pt 1 0))

theorem rotAbout_zero_pt (θ : ℝ) : rotAbout 0 θ (pt 1 0) = pt (Real.cos θ) (Real.sin θ) := by
  simp [rotAbout, pt_apply_zero, pt_apply_one]

theorem dist_sq_eq (x y : P) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

/-- The vertices of `triangle`. -/
def triF (j : ℕ) : P := rotAbout 0 (2 * Real.pi * (j : ℝ) / ((3 : ℕ) : ℝ)) (pt 1 0)

theorem triangle_vertices :
    triF 0 = pt 1 0 ∧ triF 1 = pt (-(1 / 2)) (Real.sqrt 3 / 2) ∧
      triF 2 = pt (-(1 / 2)) (-(Real.sqrt 3 / 2)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [triF, rotAbout_zero_pt]
  · simp
  · rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by
      push_cast; ring, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
  · rw [show 2 * Real.pi * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi / 3 + Real.pi by
      push_cast; ring, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three,
      Real.sin_pi_div_three]

theorem mem_triangle {x : P} : x ∈ triangle ↔
    x = pt 1 0 ∨ x = pt (-(1 / 2)) (Real.sqrt 3 / 2) ∨ x = pt (-(1 / 2)) (-(Real.sqrt 3 / 2)) := by
  obtain ⟨h0, h1, h2⟩ := triangle_vertices
  constructor
  · intro hx
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hx
    rcases (by simpa using hj : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  · rintro (rfl | rfl | rfl)
    · exact Multiset.mem_map.2 ⟨0, by simp, h0⟩
    · exact Multiset.mem_map.2 ⟨1, by simp, h1⟩
    · exact Multiset.mem_map.2 ⟨2, by simp, h2⟩

theorem tri_bound (a b s : ℝ) (hs : s ^ 2 = 3) (q1 : (1 - a) ^ 2 + (0 - b) ^ 2 < 1)
    (q2 : (-(1 / 2) - a) ^ 2 + (s / 2 - b) ^ 2 < 1)
    (q3 : (-(1 / 2) - a) ^ 2 + (-(s / 2) - b) ^ 2 < 1) : False := by
  nlinarith [sq_nonneg a, sq_nonneg b]

/-- The origin is the SEC centre of the triangle (radius `1`). -/
theorem isSECCentre_triangle : IsSECCentre triangle 0 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨1, fun p hp => ?_, fun c' r' h' => ?_⟩
  · have hd := dist_sq_eq p 0
    have hn := dist_nonneg (x := p) (y := 0)
    rcases mem_triangle.1 hp with rfl | rfl | rfl <;>
      simp only [pt_apply_zero, pt_apply_one, PiLp.zero_apply] at hd <;>
      nlinarith
  · have e1 := h' _ (mem_triangle.2 (Or.inl rfl))
    have e2 := h' _ (mem_triangle.2 (Or.inr (Or.inl rfl)))
    have e3 := h' _ (mem_triangle.2 (Or.inr (Or.inr rfl)))
    by_contra hlt
    rw [not_le] at hlt
    have q1 := pow_lt_one₀ dist_nonneg (lt_of_le_of_lt e1 hlt) two_ne_zero
    have q2 := pow_lt_one₀ dist_nonneg (lt_of_le_of_lt e2 hlt) two_ne_zero
    have q3 := pow_lt_one₀ dist_nonneg (lt_of_le_of_lt e3 hlt) two_ne_zero
    rw [dist_sq_eq] at q1 q2 q3
    simp only [pt_apply_zero, pt_apply_one] at q1 q2 q3
    exact tri_bound (c' 0) (c' 1) (Real.sqrt 3) hs q1 q2 q3

/-- **Item 2b**: `ρ = 3` for the equilateral triangle. -/
theorem symmetricity_triangle : symmetricity triangle = 3 := by
  unfold symmetricity
  apply IsGreatest.csSup_eq
  refine ⟨⟨by norm_num, 0, isSECCentre_triangle, {triangle}, Multiset.sum_singleton _,
    fun Q hQ => ?_⟩, ?_⟩
  · rw [Multiset.mem_singleton.1 hQ]
    exact ⟨pt 1 0, rfl⟩
  · rintro m ⟨-, c, -, hpart⟩
    have hd := dvd_card_of_hasRegularPartition hpart
    have hcard : Multiset.card triangle = 3 := by simp [triangle]
    rw [hcard] at hd
    exact Nat.le_of_dvd (by norm_num) hd

/-! ## Item 3: the class witnesses -/

/-- Three robots at `(0,0)`, `(1,0)`, `(0,2)`: a scalene triangle. -/
def lead3 : Config 3 := ![pt 0 0, pt 1 0, pt 0 2]

/-- Squared distances of `lead3`. -/
def lead3Sq : Fin 3 → Fin 3 → ℕ := ![![0, 1, 4], ![1, 0, 5], ![4, 5, 0]]

theorem lead3_dist_sq (a b : Fin 3) : dist (lead3 a) (lead3 b) ^ 2 = (lead3Sq a b : ℝ) := by
  rw [dist_sq_eq]
  fin_cases a <;> fin_cases b <;> simp [lead3, lead3Sq, pt_apply_zero, pt_apply_one] <;> norm_num

/-- The scalene start is a leader configuration: robot `0` is fixed by every isometry. -/
theorem isLeaderConfig_lead3 : IsLeaderConfig lead3 := by
  refine ⟨0, fun φ hφ => ?_⟩
  have hsq : ∀ j k, lead3Sq (φ j) (φ k) = lead3Sq j k := fun j k => by
    have h := congrArg (· ^ 2) (hφ j k)
    simp only [lead3_dist_sq] at h
    exact_mod_cast h
  have key : ∀ a b d : Fin 3, lead3Sq a b = 1 → lead3Sq a d = 4 → a = 0 := by decide
  rw [key (φ 0) (φ 1) (φ 2) (hsq 0 1) (hsq 0 2)]

theorem lead3_injective : Function.Injective lead3 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [lead3, pt_eq_pt] at h ⊢

/-- The async-disoriented world: three robots in `lead3`, the pattern their snapshot. -/
def worldAsync : model_async_disoriented.World :=
  ⟨⟨3, ⟨lead3, strongSnapshot lead3⟩⟩, by
    refine ⟨?_, trivial, ?_⟩
    · simp [Assemble.Plane.TeamOk, goal_async_disoriented, Problems.GatherAny]
    · exact ⟨by simp [strongSnapshot], lead3_injective, fun h => by simp [goal_async_disoriented] at h⟩⟩

/-- The chirality world on `lead3`. -/
def worldChir3 : model_chirality.World :=
  ⟨⟨3, ⟨lead3, strongSnapshot lead3⟩⟩, by
    refine ⟨?_, trivial, ?_⟩
    · simp [Assemble.Plane.TeamOk, goal_chirality, Problems.GatherAny]
    · exact ⟨by simp [strongSnapshot], lead3_injective, fun h => by simp [goal_chirality] at h⟩⟩

/-- The chirality world on `asymStart`. -/
def worldChir4 : model_chirality.World :=
  ⟨⟨4, ⟨asymStart, asym4⟩⟩, by
    refine ⟨?_, trivial, ?_⟩
    · simp [Assemble.Plane.TeamOk, goal_chirality, Problems.GatherAny]
    · exact ⟨card_asym4, asymStart_injective, fun h => by simp [goal_chirality] at h⟩⟩

open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.Compose in
/-- Every uniform program admits every well-formed instance of `composeT`: the statement of
`Compose.composeT_admits`, proved here from `Compose.uniformRun` so that this file does not import
`ComposeFacts` (whose closure would exceed the import budget). -/
theorem composeT_admits_here {axes : PlaneAxes} {goal : PlaneGoal} (X : Parts)
    (hacc : X.memory.access = axes.memory.access) (u : (composeT axes goal X hacc).Algo)
    (w : (composeT axes goal X hacc).World) : (composeT axes goal X hacc).admits u w := by
  classical
  show (uniformRun axes goal (X.readings axes goal) (X.admitsIdle axes goal hacc) u ()
    w.1.1).1 = w.1.1
  simp [uniformRun, w.2.1]

def idleAsync : model_async_disoriented.Algo :=
  ⟨Assemble.Plane.PlaneProgram.ofAlgo (Assemble.Plane.idlePlaneAlgo _ 0),
    parts_async_disoriented.uniform_admissible _ _ rfl _⟩

def idleChir : model_chirality.Algo :=
  ⟨Assemble.Plane.PlaneProgram.ofAlgo (Assemble.Plane.idlePlaneAlgo _ 0),
    parts_chirality.uniform_admissible _ _ rfl _⟩

def idleOpaque : model_opaque_lights.Algo :=
  ⟨Assemble.Plane.PlaneProgram.ofAlgo (Assemble.Plane.idlePlaneAlgo _ 0),
    parts_opaque_lights.uniform_admissible _ _ rfl _⟩

theorem obligation_Cicerone2019Asynchronous_async_disoriented_1_at_model_inhabited :
    Claims.pattern_formation.obligation_Cicerone2019Asynchronous_async_disoriented_1_at_model_inhabited :=
  ⟨idleAsync, worldAsync, composeT_admits_here _ rfl _ _, isLeaderConfig_lead3⟩

theorem obligation_optimal_colours_async_disoriented_at_model_inhabited :
    Claims.pattern_formation.obligation_optimal_colours_async_disoriented_at_model_inhabited :=
  obligation_Cicerone2019Asynchronous_async_disoriented_1_at_model_inhabited

theorem chiralityFormable_lead3 : ChiralityFormable lead3 (strongSnapshot lead3) :=
  ⟨le_refl 3, dvd_refl _⟩

theorem obligation_Cicerone2021Solving_chirality_0_at_model_inhabited :
    Claims.pattern_formation.obligation_Cicerone2021Solving_chirality_0_at_model_inhabited :=
  ⟨idleChir, worldChir3, composeT_admits_here _ rfl _ _, chiralityFormable_lead3⟩

theorem obligation_Cicerone2020Methodology_chirality_1_at_model_inhabited :
    Claims.pattern_formation.obligation_Cicerone2020Methodology_chirality_1_at_model_inhabited :=
  ⟨idleChir, worldChir3, composeT_admits_here _ rfl _ _, chiralityFormable_lead3⟩

theorem obligation_optimal_colours_chirality_at_model_inhabited :
    Claims.pattern_formation.obligation_optimal_colours_chirality_at_model_inhabited :=
  ⟨idleChir, worldChir3, composeT_admits_here _ rfl _ _, chiralityFormable_lead3⟩

theorem obligation_Dieudonne2010Leader_chirality_2_at_model_inhabited :
    Claims.pattern_formation.obligation_Dieudonne2010Leader_chirality_2_at_model_inhabited :=
  ⟨idleChir, worldChir4, composeT_admits_here _ rfl _ _,
    le_refl 4, Multiset.Nodup.map asymStart_injective Finset.univ.nodup, symmetricity_asym4⟩

/-- The opaque-lights world on `lead3` (a set pattern, as the variant asks). -/
def worldOpaque3 : model_opaque_lights.World :=
  ⟨⟨3, ⟨lead3, strongSnapshot lead3⟩⟩, by
    refine ⟨?_, trivial, ?_⟩
    · simp [Assemble.Plane.TeamOk, goal_opaque_lights, Problems.GatherAny]
    · exact ⟨by simp [strongSnapshot], lead3_injective,
        fun _ => Multiset.Nodup.map lead3_injective Finset.univ.nodup⟩⟩

/-- Three robots are never paired with mirror images: an involution of three robots has a fixed
point (the argument of `OpaqueEventAbs.not_mirror_three`). -/
theorem not_mirrorPaired_three (w : Assemble.Plane.PlaneInstance 3) :
    ¬ Assemble.Plane.Symmetry.MirrorPairedStart w := by
  rintro ⟨c, σ, hσ, hinv, -, -⟩
  have key : ∀ a b d : Fin 3, a ≠ 0 → b ≠ 1 → d ≠ 2 → a ≠ b → a ≠ d → b ≠ d →
      (a = 1 → b = 0) → (a = 2 → d = 0) → False := by decide
  refine key (σ 0) (σ 1) (σ 2) (hσ 0) (hσ 1) (hσ 2)
    (fun h => absurd (σ.injective h) (by decide)) (fun h => absurd (σ.injective h) (by decide))
    (fun h => absurd (σ.injective h) (by decide)) (fun ha => ?_) (fun ha => ?_)
  · have h0 := hinv 0
    rw [ha] at h0
    exact h0
  · have h0 := hinv 0
    rw [ha] at h0
    exact h0

theorem obligation_Bose2021Opaque_opaque_lights_0_at_model_inhabited :
    Claims.pattern_formation.obligation_Bose2021Opaque_opaque_lights_0_at_model_inhabited :=
  ⟨idleOpaque, worldOpaque3, composeT_admits_here _ rfl _ _, not_mirrorPaired_three _⟩

end

end MobilityMatters.Survey.PatternFormation.ClassWitnesses
