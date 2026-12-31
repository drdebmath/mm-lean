module

public import MobilityMatters.Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots.Deterministic
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.Chirality
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Sequential
public import MobilityMatters.Survey.ShapeFormationAmoebots.UniversalGoal

@[expose] public section

/-!
# Programmable matter: the goal of the variant `universal` of `shape-formation-amoebots`

Hub task 1406 (Step-1 contract of 11 Dec 2026, items D3-D5, approved by the coordinator the
same day; audit #317, contract-317.md findings 3-5, condition C4).  Source:
[Derakhshandeh2016Universal] (SPAA 2016, pp. 289-298).  The family goal asks for a translate of
an arbitrary connected `n`-node target; this file gives the variant its own goal (the mechanism of
`Deterministic.lean`, hub task 1391): a rotated translate of a scale of a minimal face shape,
from a contracted triangle start.  The definitions are in
`Survey/ShapeFormationAmoebots/UniversalGoal.lean`.

| source | Lean | status |
|---|---|---|
| a representation of a scale of S up to translation and rotation (pp. 290-291, l. 247-252, 327-329) | `task`: `ExecUniversalGoal e w.target` | DEFINED |
| S a connected set of faces, minimal (l. 348-356; `MinimalTarget`, indep-316 finding 9) | `input`: `UniversalTarget w.target` | DEFINED |
| contracted triangle start, last row possibly incomplete (p. 291, l. 322-326) | `input`: `TriangleStart w` | DEFINED |
| expanded particles allowed at the end (l. 328-329) | no contraction conjunct, no `ncard = n` | DEFINED |
| termination | #316 D9 caveat: read on the occupied set ("stays equal from `T` on") | DEFINED (weaker reading, caveat) |
| the unique leader on a vertex of the start that stores S (p. 291) | NOT FORMALISED: every particle starts in `p.init`; a restated R1 over this model asks a leaderless deterministic program, a declared STRENGTHENING (task 1406 D2; the paper's election is randomised, l. 237-238) | NOT FORMALISED |
| a face and the rhombus are minimal targets | `minimalTarget_face`, `minimalTarget_rhombus` (via `minimalTarget_of_parity`) | PROVED |
| a single edge is not a face shape | `not_faceShape_edge` | PROVED |
| sanity: some program meets the goal on some admitted instance | `goal_met` (stationary program, side-2 triangle start, target the face) | PROVED |
| sanity: not every program does | `not_every_program` (same start, target the rhombus) | PROVED |

The sanity facts are stated over `Amoebot.assembleT ax g variantParts` with the assumption values
of `model_universal` (chirality, sequential scheduler, adversarial activation, constant memory,
simply connected start, connected, moving) and this goal.  The restated rows R1/R2/R4 are NOT
booked here: they are CONDITIONAL on hub task 144 (engine finding E1, no communication) and on
the per-target classes of `Amoebot/TargetReadable.lean` (TB1), and wait for the coordinator's
generator step (builds/t1406-generator-patch.md).
NOT FORMALISED: the leader (above), communication (E1), persistent ports (E2), Lemma 4's
"sufficiently large s and L" beyond the threshold `n₀`, termination as "no further move".
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots.Universal

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter
open MobilityMatters.Survey.ShapeFormationAmoebots (scaledComplex LatticeCongruent latLinear latRot
  latRefl MinimalTarget HasEdge latLinear_injective occupiedSet LatticeRotCongruent
  ExecUniversalGoal ExecUniversalGoalAt UniversalTarget TriangleStart FaceShape lattFace
  mem_lattFace mem_face00 rhombus mem_rhombus_iff scaledComplex_one latticeRotCongruent_refl
  faceShape_lattFace faceShape_rhombus parity_face00 parity_rhombus triRows_two_zero
  image_latLinear_zero face00_connected face00_simplyConnected)
open MobilityMatters.Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots.Deterministic
  (latLinear_nsmul nsmul_dirVec_inj edgeShape edgeShape_no_triangle stayProg stay_positions
  rrSched rrSched_sequential)

/-- The goal of the variant `universal`: the particles form a rotated translate of a scale of the
minimal face shape of the instance and keep it ([Derakhshandeh2016Universal], pp. 290-291); the
input is a minimal face shape target and a contracted triangle start (p. 291). -/
def meaning : Goal.Meaning where
  task _ w e := ExecUniversalGoal e w.target
  taskAt _ w e T := ExecUniversalGoalAt e w.target T
  input w := UniversalTarget w.target ∧ TriangleStart w

/-- The task holds exactly when the task at some round holds (the same witness). -/
theorem task_iff_exists_taskAt {k q : ℕ} (p : MatterProgram k q) (w : MatterInstance)
    (e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)) :
    meaning.task p w e ↔ ∃ T, meaning.taskAt p w e T := Iff.rfl

/-! ## Minimality of the face and the rhombus -/

theorem latRot_add (p q : Node) : latRot (p + q) = latRot p + latRot q := by
  ext <;> simp only [latRot, Prod.fst_add, Prod.snd_add] <;> ring

theorem latRot_iterate_add (n : ℕ) (p q : Node) :
    latRot^[n] (p + q) = latRot^[n] p + latRot^[n] q := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
        latRot_add, ih]

/-- A lattice isometry is additive. -/
theorem latLinear_add (r : Fin 6) (b : Bool) (p q : Node) :
    latLinear r b (p + q) = latLinear r b p + latLinear r b q := by
  cases b
  · simp only [latLinear, Bool.false_eq_true, ite_false]
    exact latRot_iterate_add _ _ _
  · simp only [latLinear, ite_true]
    rw [show latRefl (p + q) = latRefl p + latRefl q from Prod.ext rfl rfl, latRot_iterate_add]

/-- **A target with no two nodes an even vector apart, and with the edge `(0,0)-(1,0)`, is
minimal.**  A scale `s ≥ 2` of a shape with an edge holds two nodes `2 • dirVec d` apart, and a
lattice isometry keeps that; a scale of a shape without an edge has its nodes `s` apart. -/
theorem minimalTarget_of_parity {F : Set Node}
    (hpar : ∀ x ∈ F, ∀ y ∈ F, ∀ w : Node, x = y + 2 • w → x = y)
    (h0 : ((0, 0) : Node) ∈ F) (h1 : ((1, 0) : Node) ∈ F) : MinimalTarget F := by
  intro F' s hs ⟨r, b, v, h⟩
  rw [scaledComplex_one] at h
  have hf : Function.Injective (fun p => latLinear r b p + v) :=
    fun x y hxy => latLinear_injective r b (add_right_cancel hxy)
  have himg : ∀ x ∈ scaledComplex s F', latLinear r b x + v ∈ F := by
    intro x hx
    rw [h]
    exact Set.mem_image_of_mem _ hx
  by_cases hE : HasEdge F'
  · obtain ⟨u, hu, d, hd⟩ := hE
    have hx0 : s • u + 0 • dirVec d ∈ scaledComplex s F' :=
      Or.inr (Or.inl ⟨u, hu, d, hd, 0, by omega, rfl⟩)
    have hx2 : s • u + 2 • dirVec d ∈ scaledComplex s F' :=
      Or.inr (Or.inl ⟨u, hu, d, hd, 2, hs, rfl⟩)
    have key := hpar _ (himg _ hx2) _ (himg _ hx0) (latLinear r b (dirVec d)) (by
      simp only [latLinear_add, latLinear_nsmul, zero_nsmul, add_zero]
      abel)
    exact absurd (nsmul_dirVec_inj d (add_left_cancel (hf key))) (by omega)
  · have hpt : ∀ x ∈ scaledComplex s F', ∃ u ∈ F', x = s • u := by
      rintro x (⟨u, hu, rfl⟩ | ⟨u, hu, d, hd, -⟩ | ⟨u, hu, d, hd, -⟩)
      · exact ⟨u, hu, rfl⟩
      · exact absurd ⟨u, hu, d, hd⟩ hE
      · exact absurd ⟨u, hu, d, hd⟩ hE
    have h0' : ((0, 0) : Node) ∈ (fun p => latLinear r b p + v) '' scaledComplex s F' := by
      rw [← h]; exact h0
    have h1' : ((1, 0) : Node) ∈ (fun p => latLinear r b p + v) '' scaledComplex s F' := by
      rw [← h]; exact h1
    obtain ⟨x, hx, hfx⟩ := h0'
    obtain ⟨y, hy, hfy⟩ := h1'
    obtain ⟨u, -, rfl⟩ := hpt x hx
    obtain ⟨u', -, rfl⟩ := hpt y hy
    simp only [latLinear_nsmul] at hfx hfy
    have e1 := congrArg Prod.fst hfx
    have e2 := congrArg Prod.fst hfy
    simp only [Prod.fst_add, Prod.smul_fst] at e1 e2
    simp only [nsmul_eq_mul] at e1 e2
    have hs' : (2 : ℤ) ≤ s := by exact_mod_cast hs
    generalize (latLinear r b u).1 = a at e1
    generalize (latLinear r b u').1 = a' at e2
    have e3 : (s : ℤ) * (a' - a) = 1 := by
      rw [mul_sub]; linarith
    rcases le_or_gt (a' - a) 0 with h4 | h4 <;> nlinarith

/-- **The face is minimal.** -/
theorem minimalTarget_face : MinimalTarget (lattFace 0 0) :=
  minimalTarget_of_parity parity_face00 (mem_face00.mpr (Or.inl rfl))
    (mem_face00.mpr (Or.inr (Or.inl rfl)))

/-- **The rhombus is minimal.** -/
theorem minimalTarget_rhombus : MinimalTarget rhombus :=
  minimalTarget_of_parity parity_rhombus (mem_rhombus_iff.mpr (Or.inl rfl))
    (mem_rhombus_iff.mpr (Or.inr (Or.inl rfl)))

theorem universalTarget_face : UniversalTarget (lattFace 0 0) :=
  ⟨faceShape_lattFace 0 0, minimalTarget_face⟩

theorem universalTarget_rhombus : UniversalTarget rhombus :=
  ⟨faceShape_rhombus, minimalTarget_rhombus⟩

/-- **A single edge is not a face shape** (it is a `BaseShape`, `Deterministic.baseShape_edge`). -/
theorem not_faceShape_edge : ¬ FaceShape edgeShape := by
  rintro ⟨-, ⟨u, d, hsub⟩, -, -⟩
  exact edgeShape_no_triangle u d (hsub (mem_lattFace.mpr (Or.inl rfl)))
    (hsub (mem_lattFace.mpr (Or.inr (Or.inl rfl)))) (hsub (mem_lattFace.mpr (Or.inr (Or.inr rfl))))

/-! ## Sanity over the model of the variant -/

/-- A scaling by `s ≥ 1` is injective. -/
theorem nsmul_node_injective {s : ℕ} (hs : 1 ≤ s) : Function.Injective (fun p : Node => s • p) := by
  intro x y h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.smul_fst, Prod.smul_snd] at h1 h2
  simp only [nsmul_eq_mul] at h1 h2
  have hs' : (s : ℤ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  exact Prod.ext (mul_left_cancel₀ hs' h1) (mul_left_cancel₀ hs' h2)

/-- No scale of the rhombus (four nodes) is a rotated translate of the face (three nodes). -/
theorem not_rotCongruent_face_rhombus {s : ℕ} (hs : 1 ≤ s) :
    ¬ LatticeRotCongruent (lattFace 0 0) (scaledComplex s rhombus) := by
  rintro ⟨r, v, h⟩
  have hmem : ∀ a ∈ rhombus, latLinear r false (s • a) + v ∈ lattFace 0 0 := by
    intro a ha
    rw [h]
    exact ⟨s • a, Or.inl ⟨a, ha, rfl⟩, rfl⟩
  have hcard := Finset.card_le_card_of_injOn (fun a : Node => latLinear r false (s • a) + v)
    (s := ({(0, 0), (1, 0), (0, 1), (-1, 1)} : Finset Node))
    (t := ({(0, 0), (1, 0), (0, 1)} : Finset Node))
    (by
      intro a ha
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha ⊢
      exact mem_face00.mp (hmem a (mem_rhombus_iff.mpr ha)))
    (by
      intro a _ b _ hab
      exact nsmul_node_injective hs (latLinear_injective r false (add_right_cancel hab)))
  revert hcard
  decide

/-- The **side-2 triangle start** `(0,0), (1,0), (0,1)`, contracted, with the target `F`. -/
def triInstance (F : Set Node) : MatterInstance where
  n := 3
  init := fun i => ⟨(![(0, 0), (1, 0), (0, 1)] : Fin 3 → Node) i, none⟩
  target := F
  object := ∅
  site₁ := (0, 0)
  site₂ := (0, 0)
  sources := ∅
  cost := 0
  colour := fun _ => false
  h := 0
  α := 1
  δ := 0

theorem triInstance_occupied (F : Set Node) : (triInstance F).occupied = lattFace 0 0 := by
  ext x
  rw [mem_face00]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp [triInstance, Amp.occupied] at hi <;> simp [hi]
  · rintro (rfl | rfl | rfl)
    · exact ⟨(0 : Fin 3), by simp [triInstance, Amp.occupied]⟩
    · exact ⟨(1 : Fin 3), by simp [triInstance, Amp.occupied]⟩
    · exact ⟨(2 : Fin 3), by simp [triInstance, Amp.occupied]⟩

theorem triInstance_physicallyValid (F : Set Node) : (triInstance F).PhysicallyValid := by
  refine ⟨fun _ => trivial, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [triInstance, Amp.occupied]

theorem triangleStart_tri (F : Set Node) : TriangleStart (triInstance F) := by
  refine ⟨fun _ => rfl, 0, 0, 2, 0, by norm_num, ?_⟩
  rw [triInstance_occupied, triRows_two_zero, image_latLinear_zero]

/-- The parts of the variant `universal` with this goal (the assumption values of
`parts_universal`, goal replaced). -/
abbrev variantParts : Amoebot.Parts where
  orientation := Assumptions.Model.Orientation.Chirality.meaning
  scheduler := Assumptions.Model.Scheduler.Sequential.meaning
  activation := Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.meaning
  memory := Assumptions.Model.Memory.Constant.meaning
  shape := Assumptions.Model.Shape.SimplyConnected.meaning
  connectivity := Assumptions.Model.Connectivity.Connected.meaning
  movement := Assumptions.Family.LeaderElectionAmoebots.Movement.Moving.meaning
  goal := meaning

/-- The stationary program as an algorithm of the variant's model. -/
def stayAlgo (ax : MatterAxes) (g : MatterGoal) : (Amoebot.assembleT ax g variantParts).Algo :=
  ⟨1, 1, stayProg, ⟨Nat.one_pos, trivial⟩, rfl⟩

/-- The side-2 triangle start with a universal target is admitted. -/
theorem admits_tri (ax : MatterAxes) (g : MatterGoal) {F : Set Node} (hF : UniversalTarget F) :
    (Amoebot.assembleT ax g variantParts).admits (stayAlgo ax g) (triInstance F) := by
  refine (Amoebot.assembleT_admits _ _ _ _ _).2 ⟨⟨by show 0 < 3; norm_num, ?_,
    triInstance_physicallyValid F⟩, hF, triangleStart_tri F⟩
  show SimplyConnectedShape (triInstance F).occupied
  rw [triInstance_occupied]
  exact face00_simplyConnected

/-- Under the stationary program the occupied nodes stay the start. -/
theorem stay_occupied (w : MatterInstance)
    (e : Execution (amoebaSystem (Fin w.n))
      (({stayProg with particles := max 1 w.n} : MatterProgram 1 1).toAlgorithm w.n))
    (h0 : e.conf 0 = initialConfiguration (amoebaSystem (Fin w.n))
      (({stayProg with particles := max 1 w.n} : MatterProgram 1 1).toAlgorithm w.n)
        (fun i => w.init i)) (t : ℕ) :
    occupiedSet e t = w.occupied :=
  congrArg occupiedNodes (funext (stay_positions (fun _ _ _ => rfl) w e h0 t))

/-- **Sanity 1: the goal can be met.**  On the contracted side-2 triangle start with the face as
target, the stationary program meets the goal under every admitted run of the variant's model,
and an admitted run exists. -/
theorem goal_met (ax : MatterAxes) (g : MatterGoal) :
    ∃ (u : (Amoebot.assembleT ax g variantParts).Algo)
      (w : (Amoebot.assembleT ax g variantParts).World),
      (Amoebot.assembleT ax g variantParts).admits u w ∧
        (Amoebot.assembleT ax g variantParts).Solves u w := by
  refine ⟨stayAlgo ax g, triInstance (lattFace 0 0), admits_tri ax g universalTarget_face, ?_, ?_⟩
  · refine ⟨execOf _ (rrSched 3 (by norm_num)) (fun _ _ => ⟨0, false⟩)
      (initialConfiguration _ _ (fun i => (triInstance (lattFace 0 0)).init i)), rfl, ?_, rfl,
      fun _ _ => rfl⟩
    exact rrSched_sequential 3 (by norm_num)
  · intro e he
    have hS : ∀ t, occupiedSet e t = lattFace 0 0 := fun t =>
      (stay_occupied _ e he.1 t).trans (triInstance_occupied _)
    refine ⟨fun t => (congrArg ConnectedShape (hS t)).mpr face00_connected, trivial, 0,
      ⟨1, le_rfl, ?_⟩, fun t _ => (hS t).trans (hS 0).symm⟩
    exact (congrArg (fun A => LatticeRotCongruent A (scaledComplex 1 (lattFace 0 0))) (hS 0)).mpr
      (by rw [scaledComplex_one]; exact latticeRotCongruent_refl _)

/-- **Sanity 2: not every program meets the goal.**  On the same start with the rhombus as target
(admitted), the stationary program keeps three nodes, and every scale of the rhombus has four. -/
theorem not_every_program (ax : MatterAxes) (g : MatterGoal) :
    ∃ (u : (Amoebot.assembleT ax g variantParts).Algo)
      (w : (Amoebot.assembleT ax g variantParts).World),
      (Amoebot.assembleT ax g variantParts).admits u w ∧
        ¬ (Amoebot.assembleT ax g variantParts).Solves u w := by
  refine ⟨stayAlgo ax g, triInstance rhombus, admits_tri ax g universalTarget_rhombus, ?_⟩
  intro hsol
  obtain ⟨e, he⟩ := hsol.1
  obtain ⟨-, -, T, ⟨s, hs, hc⟩, -⟩ := hsol.2 e he
  have h2 : occupiedSet e T = lattFace 0 0 :=
    (stay_occupied _ e he.1 T).trans (triInstance_occupied _)
  exact not_rotCongruent_face_rhombus hs
    ((congrArg (fun A => LatticeRotCongruent A (scaledComplex s rhombus)) h2).mp hc)

end MobilityMatters.Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots.Universal
