module

public import MobilityMatters.Survey.PatternSequences.LightsAsyncModel
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

/-!
# `pattern-sequences/lights-async`, step S2: the ASYNC event engine as abstract steps

Hub task #6865 (plan G of #6844).  The proofs of [Das2020Luminous] §IV speak of global points,
colours and robots that may still be moving.  The engine of `model_lights_async`
(`LightsAsyncModel.lean`) works with frames, views, travels and internal states.  This file replaces
the engine by an abstract transition system, in both directions, so steps S3 to S7 need none of
these.

**The abstract system.**  A state `GS` has the point, the colour and the phase of every robot.  A
`Rule` gives, for the observation `obs` of a configuration, the own point and the own colour, the set
of the allowed answers: a new colour and a global destination.  It is a set, since a robot on a
centre of symmetry must choose a direction from its own frame.  The steps (`Step`) are:
* `look`: a waiting robot sees the current configuration.  Its new colour and its stop are fixed at
  this moment (`Outcome`), so everything that follows rests on a *Look* that may be stale;
* `compute`: it shows its new colour, and its move is pending;
* `slide`, `arrive`: it advances on the segment to its stop, and ends its move there.
The other robots can act between any two of these steps.  `Fair` is the fairness of the engine, and
`Run.fair_iff_epoch` reads it as epochs.

**How to use it.**  Define a rule on the set of the occupied pairs (point, colour), prove that it
commutes with `x ↦ b + r R_θ x`, and take `RuleProg.ofPairs`.  Prove `SolvesAbs`, with the one-robot
lemmas (`Step.of_idle`, `Step.of_looked`, `Step.of_moving`, `Step.others`), `Run.invariant`,
`Run.sound` (stale looks) and `Epoch.cycle` (progress).  Then `theorem17_iff_rule` and
`theorem17Colours_iff_rule` give the statements of the model.

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| *Look*, *Compute*, *Move* with stale looks and robots seen while moving, p. 90579-90580 | `Step`, `Run` | DEFINED |
| non-rigid moves, p. 90579 (`δ = 1`, as in the model) | `Outcome` | DEFINED |
| every stop of `NonRigidMove` is a choice of the adversary | `exists_travel` | PROVED |
| a non-rigid move to the own point stays | `move_self` | PROVED (shared lemma) |
| every robot acts infinitely often, p. 90580 | `Fair`, `Epoch` | DEFINED |
| a run is fair iff an epoch starts at every time | `Run.fair_iff_epoch` | PROVED |
| in an epoch every robot performs a full cycle with a fresh *Look* | `Epoch.cycle` | PROVED |
| common chirality, p. 90579: the frames are the maps `x ↦ b + r R_θ x` | `toLocal_dirSim`, `exists_frame` | PROVED |
| the view of the engine is a function of `obs`, own point and own colour | `viewOf_eq` | PROVED |
| the answers of a program over all frames | `ruleOf` | DEFINED |
| this rule is never empty and commutes with direct similarities | `ruleOf_total`, `ruleOf_equivariant` | PROVED |
| one event of the engine is one abstract step, and conversely | `engine_step`, `exists_engine_step` | PROVED |
| admitted event runs are the fair abstract runs from the start | `abs_of_admitted`, `exists_admitted` | PROVED |
| `SeqSolves` and the time bound in abstract terms | `solves_iff_abs`, `timeBd_iff_abs` | PROVED |
| a rule gives one program for all teams, with the same palette | `progU`, `solves_of_rule` | PROVED |
| Theorem 17, p. 90595, in terms of rules | `theorem17_iff_rule` | PROVED (an equivalence) |
| the colour bound `Theorem17Colours` in terms of rules | `theorem17Colours_iff_rule` | PROVED (an equivalence) |
| fair abstract runs exist | `exists_fair_run` | PROVED |
| Theorem 17, p. 90595, and the colour bound | `LightsAsyncModel.Theorem17`, `Theorem17Colours` | STATED ONLY (not proved here) |

## The model shows more than the source

"The robots can distinguish the colors of robots co-located at a point, but not their number"
(p. 90580).  Footnote 1 there says that without lights this is the absence of multiplicity
detection.  So a robot of the source sees the **set** of the occupied pairs (point, colour), `pairs`.
The engine marks each pair, in addition, as held by one robot or by several (`weak`), and
`marks_say_more` shows that this is more information.  An algorithm that uses the marks would
therefore prove less than Theorem 17.  `RuleProg.ReadsPairs` says that a rule does not use them, and
the rules built by `RuleProg.ofPairs` have this property.  The equivalences above are about the
model as accepted, so they allow all rules.

The source puts each robot at the origin of its own frame (p. 90579).  The engine allows any
origin.  The view contains the own point, so a program can translate it to the origin.
-/

namespace MobilityMatters.Survey.PatternSequences.Lights.EventSteps

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.Sequence
open MobilityMatters.Formalization.Symmetricity
open MobilityMatters.Assemble.Plane.Sequence.NonVacuity (axesLA goalLA partsLA events_LA
  toLocal_0 toLocal_1 frame_orth toLocal_injective)
open MobilityMatters.Survey.PatternSequences.LightsAsyncModel

noncomputable section

variable {n c : ℕ}

/-! ## Snapshots -/

/-- A configuration: the point and the colour of every robot. -/
abbrev Snap (n c : ℕ) := Fin n → P × Fin c

/-- What a *Look* shows, in global coordinates: every occupied pair of a point and a colour, with
the mark `single` (one robot) or `multiple` (two or more robots). -/
abbrev Obs (c : ℕ) := Finset ((P × Fin c) × Occupancy)

/-- The observation of a configuration. -/
def obs (cf : Snap n c) : Obs c :=
  Multiplicity.observe .weak (Finset.univ.val.map cf)

/-- The occupied pairs of a point and a colour, without the marks. -/
def pairs (C : Obs c) : Finset (P × Fin c) := C.image Prod.fst

/-- The observation read through a map `σ` of the plane. -/
def mapObs (σ : P → P) (C : Obs c) : Obs c := C.image fun a => ((σ a.1.1, a.1.2), a.2)

/-- The number of robots at a point with a colour. -/
theorem count_snap (cf : Snap n c) (a : P × Fin c) :
    (Finset.univ.val.map cf).count a = (Finset.univ.filter fun i => cf i = a).card := by
  rw [Multiset.count_map]
  simp only [Finset.card_def, Finset.filter_val, eq_comm]

/-- The mark `single` means exactly one robot. -/
theorem mem_obs_single (cf : Snap n c) (a : P × Fin c) :
    (a, Occupancy.single) ∈ obs cf ↔ (Finset.univ.filter fun i => cf i = a).card = 1 := by
  rw [← count_snap]
  exact Multiplicity.observe_weak_single _ _

/-- The mark `multiple` means at least two robots. -/
theorem mem_obs_multiple (cf : Snap n c) (a : P × Fin c) :
    (a, Occupancy.multiple) ∈ obs cf ↔ 2 ≤ (Finset.univ.filter fun i => cf i = a).card := by
  rw [← count_snap]
  exact Multiplicity.observe_weak_multiple _ _

/-- Without the marks, an observation is the set of the occupied pairs. -/
theorem pairs_obs (cf : Snap n c) : pairs (obs cf) = Finset.univ.image cf := by
  ext a
  simp [pairs, obs, Multiplicity.observe]

/-- The weak view of an injective image. -/
theorem observe_map {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (m : Multiset α) :
    (Multiplicity.observe .weak (m.map f) : Finset (β × Occupancy)) =
      (Multiplicity.observe .weak m : Finset (α × Occupancy)).image fun a => (f a.1, a.2) := by
  show (m.map f).toFinset.image _ = (m.toFinset.image _).image _
  rw [Finset.image_image, Multiset.toFinset_map, Finset.image_image]
  refine Finset.image_congr fun a _ => ?_
  simp only [Function.comp_apply, Multiset.count_map_eq_count' f m hf a]

/-- Reading the observation through an injective map is observing the moved configuration. -/
theorem mapObs_obs {σ : P → P} (hσ : Function.Injective σ) (cf : Snap n c) :
    mapObs σ (obs cf) = obs fun j => (σ (cf j).1, (cf j).2) := by
  have hf : Function.Injective (fun a : P × Fin c => (σ a.1, a.2)) := by
    rintro ⟨x, l⟩ ⟨y, l'⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (hσ h.1) h.2
  have h := observe_map hf (Finset.univ.val.map cf)
  rw [Multiset.map_map] at h
  exact h.symm

theorem mapObs_mapObs (σ τ : P → P) (C : Obs c) :
    mapObs σ (mapObs τ C) = mapObs (σ ∘ τ) C := by
  simp only [mapObs, Finset.image_image]; rfl

theorem mapObs_id (C : Obs c) : mapObs id C = C := by
  simp [mapObs]

theorem pairs_mapObs (σ : P → P) (C : Obs c) :
    pairs (mapObs σ C) = (pairs C).image fun a => (σ a.1, a.2) := by
  simp only [pairs, mapObs, Finset.image_image]; rfl

/-- The occupied points with their marks: a point is `multiple` when one of its pairs is, or when
it shows two colours. -/
def seenOf (C : Obs c) : Finset (P × Occupancy) :=
  open Classical in
  C.image fun a => (a.1.1,
    if a.2 = .multiple ∨ ∃ b ∈ C, b.1.1 = a.1.1 ∧ b.1.2 ≠ a.1.2 then .multiple else .single)

theorem count_fst_ne_one (m : Multiset (P × Fin c)) {a : P × Fin c} (ha : a ∈ m) :
    (m.map Prod.fst).count a.1 ≠ 1 ↔
      (m.count a ≠ 1 ∨ ∃ b ∈ m, b.1 = a.1 ∧ b.2 ≠ a.2) := by
  obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.map_cons, Multiset.count_cons_self, Multiset.count_cons_self]
  constructor
  · intro h
    have h' : a.1 ∈ m'.map Prod.fst := Multiset.count_pos.1 (by omega)
    obtain ⟨b, hb, hba⟩ := Multiset.mem_map.1 h'
    by_cases h2 : b.2 = a.2
    · have : b = a := Prod.ext hba h2
      subst this
      have := Multiset.count_pos.2 hb
      left; omega
    · exact Or.inr ⟨b, Multiset.mem_cons_of_mem hb, hba, h2⟩
  · intro h
    have h' : a.1 ∈ m'.map Prod.fst := by
      rcases h with h | ⟨b, hb, h1, h2⟩
      · exact Multiset.mem_map_of_mem _ (Multiset.count_pos.1 (by omega))
      · rcases Multiset.mem_cons.1 hb with rfl | hb
        · exact absurd rfl h2
        · exact h1 ▸ Multiset.mem_map_of_mem _ hb
    have := Multiset.count_pos.2 h'
    omega

/-- **The positions with their marks carry nothing new**: they are read off the coloured
observation. -/
theorem observe_fst (m : Multiset (P × Fin c)) :
    (Multiplicity.observe .weak (m.map Prod.fst) : Finset (P × Occupancy)) =
      seenOf (Multiplicity.observe .weak m : Finset ((P × Fin c) × Occupancy)) := by
  classical
  show (m.map Prod.fst).toFinset.image _ = (m.toFinset.image _).image _
  rw [Finset.image_image, Multiset.toFinset_map, Finset.image_image]
  refine Finset.image_congr fun a ha => ?_
  have ha' : a ∈ m := Multiset.mem_toFinset.1 ha
  have key := count_fst_ne_one m ha'
  have hex : (∃ b ∈ (Multiplicity.observe .weak m : Finset ((P × Fin c) × Occupancy)),
      b.1.1 = a.1 ∧ b.1.2 ≠ a.2) ↔ ∃ b ∈ m, b.1 = a.1 ∧ b.2 ≠ a.2 := by
    constructor
    · rintro ⟨b, hb, h⟩
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
      exact ⟨b', Multiset.mem_toFinset.1 hb', h⟩
    · rintro ⟨b, hb, h⟩
      exact ⟨_, Finset.mem_image.2 ⟨b, Multiset.mem_toFinset.2 hb, rfl⟩, h⟩
  simp only [Function.comp_apply, hex, Occupancy.ofCount_multiple]
  refine Prod.ext rfl ?_
  show Occupancy.ofCount _ = _
  by_cases h : (m.map Prod.fst).count a.1 = 1
  · rw [ite_eq_right (fun h' => key.2 h' h)]
    exact Occupancy.ofCount_single.2 h
  · rw [ite_eq_left (key.1 h)]
    exact Occupancy.ofCount_multiple.2 h

/-! ## Frames of the common chirality are the maps `dirSim` -/

private theorem exists_angle {a s : ℝ} (h : a ^ 2 + s ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = a ∧ Real.sin θ = s := by
  have hn : ‖(⟨a, s⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
    linarith
  have h0 : (⟨a, s⟩ : ℂ) ≠ 0 := fun h' => by rw [h', norm_zero] at hn; exact zero_ne_one hn
  exact ⟨Complex.arg ⟨a, s⟩, by rw [Complex.cos_arg h0, hn, div_one],
    by rw [Complex.sin_arg, hn, div_one]⟩

private theorem frame_entries (F : Frame) (h : F.R.det = 1) :
    F.R 1 1 = F.R 0 0 ∧ F.R 0 1 = -F.R 1 0 := by
  obtain ⟨h1, h2, h3⟩ := frame_orth F
  rw [Matrix.det_fin_two] at h
  have h0 : (F.R 0 0 - F.R 1 1) ^ 2 + (F.R 0 1 + F.R 1 0) ^ 2 = 0 := by nlinarith
  constructor
  · nlinarith [sq_nonneg (F.R 0 0 - F.R 1 1), sq_nonneg (F.R 0 1 + F.R 1 0),
      pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm (by nlinarith [sq_nonneg (F.R 0 1 + F.R 1 0)])
        (sq_nonneg (F.R 0 0 - F.R 1 1)))]
  · nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm
      (by nlinarith [sq_nonneg (F.R 0 0 - F.R 1 1)]) (sq_nonneg (F.R 0 1 + F.R 1 0)))]

/-- A frame of determinant one reads the plane by some `x ↦ b + r R_θ x`. -/
theorem toLocal_dirSim (F : Frame) (h : F.R.det = 1) :
    ∃ r > 0, ∃ (θ : ℝ) (b : P), F.toLocal = dirSim r θ b := by
  obtain ⟨e1, e2⟩ := frame_entries F h
  obtain ⟨θ, hc, hs⟩ := exists_angle (frame_orth F).1
  refine ⟨F.scale, F.scale_pos, θ, F.toLocal 0, funext fun x => ?_⟩
  ext i
  fin_cases i
  · show F.toLocal x 0 = _
    simp only [dirSim, toLocal_0, hc, hs, e2]
    simp
    ring
  · show F.toLocal x 1 = _
    simp only [dirSim, toLocal_1, hc, hs, e1]
    simp
    ring

/-- The map back to global coordinates has the same form. -/
theorem toGlobal_dirSim (F : Frame) (h : F.R.det = 1) :
    ∃ r > 0, ∃ (θ : ℝ) (b : P), F.toGlobal = dirSim r θ b := by
  obtain ⟨e1, e2⟩ := frame_entries F h
  obtain ⟨θ, hc, hs⟩ := exists_angle (frame_orth F).1
  refine ⟨F.scale⁻¹, inv_pos.2 F.scale_pos, -θ, F.origin, funext fun x => ?_⟩
  ext i
  fin_cases i <;>
  · simp [dirSim, Frame.toGlobal, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc, hs, e1, e2]
    try ring

/-- Every map `x ↦ b + r R_θ x` with `r > 0` is read by some frame of determinant one.  (The same
frame is `simFrame` of `Das2015/EngineStep.lean`; importing that file would use up the import
budget.) -/
theorem exists_frame {r : ℝ} (hr : 0 < r) (θ : ℝ) (b : P) :
    ∃ F : Frame, F.R.det = 1 ∧ F.toLocal = dirSim r θ b := by
  have h := Real.sin_sq_add_cos_sq θ
  have hr' : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  let F : Frame :=
    { origin := !₂[-(r⁻¹ * (Real.cos θ * b 0 + Real.sin θ * b 1)),
        -(r⁻¹ * (-Real.sin θ * b 0 + Real.cos θ * b 1))]
      scale := r
      scale_pos := hr
      R := !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]
      orthogonal := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith }
  refine ⟨F, ?_, funext fun x => ?_⟩
  · simp only [F, Matrix.det_fin_two_of]
    nlinarith
  ext i
  fin_cases i
  · show F.toLocal x 0 = _
    rw [toLocal_0]
    simp [F, dirSim]
    linear_combination (b 0 * (Real.cos θ ^ 2 + Real.sin θ ^ 2)) * hr' + b 0 * h
  · show F.toLocal x 1 = _
    rw [toLocal_1]
    simp [F, dirSim]
    linear_combination (b 1 * (Real.cos θ ^ 2 + Real.sin θ ^ 2)) * hr' + b 1 * h

/-- The frame that reads the points already read by `G` as `F` reads the original points. -/
def changeFrame (F G : Frame) : Frame where
  origin := G.toLocal F.origin
  scale := F.scale * G.scale⁻¹
  scale_pos := mul_pos F.scale_pos (inv_pos.2 G.scale_pos)
  R := F.R * G.R.transpose
  orthogonal := by
    have hG : G.R * G.R.transpose = 1 := G.rot_mul_transpose
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc F.R.transpose, F.orthogonal, Matrix.one_mul, hG]

theorem changeFrame_det {F G : Frame} (hF : F.R.det = 1) (hG : G.R.det = 1) :
    (changeFrame F G).R.det = 1 := by
  simp [changeFrame, Matrix.det_mul, hF, hG]

theorem changeFrame_toLocal (F G : Frame) (x : P) :
    (changeFrame F G).toLocal (G.toLocal x) = F.toLocal x := by
  obtain ⟨h1, h2, h3⟩ := frame_orth G
  have hs : G.scale⁻¹ * G.scale = 1 := inv_mul_cancel₀ G.scale_pos.ne'
  have e0 : G.scale⁻¹ * (G.R 0 0 * (G.toLocal x 0 - G.toLocal F.origin 0) +
      G.R 1 0 * (G.toLocal x 1 - G.toLocal F.origin 1)) = x 0 - F.origin 0 := by
    simp only [toLocal_0, toLocal_1]
    linear_combination (x 0 - F.origin 0) * h1 + (x 1 - F.origin 1) * h3 +
      ((G.R 0 0 ^ 2 + G.R 1 0 ^ 2) * (x 0 - F.origin 0) +
        (G.R 0 0 * G.R 0 1 + G.R 1 0 * G.R 1 1) * (x 1 - F.origin 1)) * hs
  have e1 : G.scale⁻¹ * (G.R 0 1 * (G.toLocal x 0 - G.toLocal F.origin 0) +
      G.R 1 1 * (G.toLocal x 1 - G.toLocal F.origin 1)) = x 1 - F.origin 1 := by
    simp only [toLocal_0, toLocal_1]
    linear_combination (x 1 - F.origin 1) * h2 + (x 0 - F.origin 0) * h3 +
      ((G.R 0 1 ^ 2 + G.R 1 1 ^ 2) * (x 1 - F.origin 1) +
        (G.R 0 0 * G.R 0 1 + G.R 1 0 * G.R 1 1) * (x 0 - F.origin 0)) * hs
  ext i
  fin_cases i
  · show (changeFrame F G).toLocal (G.toLocal x) 0 = F.toLocal x 0
    rw [toLocal_0, toLocal_0 F]
    simp only [changeFrame, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
    linear_combination F.scale * F.R 0 0 * e0 + F.scale * F.R 0 1 * e1
  · show (changeFrame F G).toLocal (G.toLocal x) 1 = F.toLocal x 1
    rw [toLocal_1, toLocal_1 F]
    simp only [changeFrame, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
    linear_combination F.scale * F.R 1 0 * e0 + F.scale * F.R 1 1 * e1

theorem changeFrame_toGlobal (F G : Frame) (u : P) :
    (changeFrame F G).toGlobal u = G.toLocal (F.toGlobal u) := by
  have h := changeFrame_toLocal F G (F.toGlobal u)
  rw [Frame.toLocal_toGlobal] at h
  rw [← Frame.toGlobal_toLocal (changeFrame F G) (G.toLocal (F.toGlobal u)), h]

/-! ## Rules -/

/-- A **rule** with `c` colours: from the observation, the own point and the own colour, the set of
the allowed answers.  An answer is the new colour and the destination.  All points are global. -/
abbrev Rule (c : ℕ) := Obs c → P → Fin c → Set (Fin c × P)

/-- The rule commutes with every direct similarity `x ↦ b + r R_θ x`, `r > 0`: robots with a common
chirality can follow it.  One inclusion is enough (`Equivariant.mem_iff`). -/
def Equivariant (R : Rule c) : Prop :=
  ∀ r > 0, ∀ (θ : ℝ) (b : P) (C : Obs c) (x : P) (l l' : Fin c) (D : P), (l', D) ∈ R C x l →
    (l', dirSim r θ b D) ∈ R (mapObs (dirSim r θ b) C) (dirSim r θ b x) l

/-- An equivariant rule commutes with the frames of determinant one, in both directions. -/
theorem Equivariant.frame_iff {R : Rule c} (hR : Equivariant R) (F : Frame) (hF : F.R.det = 1)
    {C : Obs c} {x : P} {l l' : Fin c} {D : P} :
    (l', F.toLocal D) ∈ R (mapObs F.toLocal C) (F.toLocal x) l ↔ (l', D) ∈ R C x l := by
  constructor
  · intro h
    obtain ⟨r, hr, θ, b, hG⟩ := toGlobal_dirSim F hF
    have h' := hR r hr θ b _ _ _ _ _ h
    rw [← hG, mapObs_mapObs, Frame.toGlobal_toLocal, Frame.toGlobal_toLocal,
      show F.toGlobal ∘ F.toLocal = id from funext F.toGlobal_toLocal, mapObs_id] at h'
    exact h'
  · intro h
    obtain ⟨r, hr, θ, b, hL⟩ := toLocal_dirSim F hF
    rw [hL]
    exact hR r hr θ b _ _ _ _ _ h

/-- Equivariance in both directions. -/
theorem Equivariant.mem_iff {R : Rule c} (hR : Equivariant R) {r : ℝ} (hr : 0 < r) (θ : ℝ) (b : P)
    {C : Obs c} {x : P} {l l' : Fin c} {D : P} :
    (l', dirSim r θ b D) ∈ R (mapObs (dirSim r θ b) C) (dirSim r θ b x) l ↔ (l', D) ∈ R C x l := by
  obtain ⟨F, hF, h⟩ := exists_frame hr θ b
  rw [← h]
  exact hR.frame_iff F hF

open Classical in
/-- The rule `R`, where a robot without an answer keeps its colour and stays. -/
def orStay (R : Rule c) : Rule c := fun C x l => if (R C x l).Nonempty then R C x l else {(l, x)}

theorem orStay_of_nonempty {R : Rule c} {C : Obs c} {x : P} {l : Fin c}
    (h : (R C x l).Nonempty) : orStay R C x l = R C x l := ite_eq_left h

theorem orStay_of_empty {R : Rule c} {C : Obs c} {x : P} {l : Fin c}
    (h : ¬ (R C x l).Nonempty) : orStay R C x l = {(l, x)} := ite_eq_right h

theorem orStay_total (R : Rule c) (C : Obs c) (x : P) (l : Fin c) :
    (orStay R C x l).Nonempty := by
  by_cases h : (R C x l).Nonempty
  · rwa [orStay_of_nonempty h]
  · rw [orStay_of_empty h]; exact Set.singleton_nonempty _

theorem orStay_equivariant {R : Rule c} (hR : Equivariant R) : Equivariant (orStay R) := by
  intro r hr θ b C x l l' D h
  by_cases hne : (R C x l).Nonempty
  · rw [orStay_of_nonempty hne] at h
    have h' := hR r hr θ b _ _ _ _ _ h
    rwa [orStay_of_nonempty ⟨_, h'⟩]
  · have hne' : ¬ (R (mapObs (dirSim r θ b) C) (dirSim r θ b x) l).Nonempty := by
      rintro ⟨⟨l₁, z⟩, hz⟩
      obtain ⟨F, -, hF⟩ := exists_frame hr θ b
      have hz' : dirSim r θ b (F.toGlobal z) = z := by rw [← hF, Frame.toLocal_toGlobal]
      rw [← hz'] at hz
      exact hne ⟨_, (hR.mem_iff hr θ b).1 hz⟩
    rw [orStay_of_empty hne] at h
    rw [orStay_of_empty hne']
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 h)
    exact Set.mem_singleton _

/-- A **rule program**: a palette with its first colour, and a rule that robots with a common
chirality can follow and that always has an answer. -/
structure RuleProg where
  /-- the number of colours, with OFF counted -/
  c : ℕ
  /-- the colour at the start, OFF -/
  off : Fin c
  /-- the rule -/
  R : Rule c
  /-- the rule commutes with the direct similarities -/
  equivariant : Equivariant R
  /-- every robot has an answer -/
  total : ∀ C x l, (R C x l).Nonempty

/-- An equivariant rule as a rule program: robots without an answer stay. -/
def RuleProg.ofRule (off : Fin c) (R : Rule c) (h : Equivariant R) : RuleProg :=
  ⟨c, off, orStay R, orStay_equivariant h, orStay_total R⟩

/-- **A rule program that reads only the set of the occupied pairs** of a point and a colour.  This
is what the robots of the source see (p. 90580); the marks of `Obs` say more. -/
def RuleProg.ofPairs (off : Fin c) (Q : Finset (P × Fin c) → P → Fin c → Set (Fin c × P))
    (h : ∀ r > 0, ∀ (θ : ℝ) (b : P) (V : Finset (P × Fin c)) (x : P) (l l' : Fin c) (D : P),
      (l', D) ∈ Q V x l → (l', dirSim r θ b D) ∈
        Q (V.image fun a => (dirSim r θ b a.1, a.2)) (dirSim r θ b x) l) : RuleProg :=
  .ofRule off (fun C => Q (pairs C)) fun r hr θ b C x l l' D hD => by
    show (l', dirSim r θ b D) ∈ Q (pairs (mapObs (dirSim r θ b) C)) (dirSim r θ b x) l
    rw [pairs_mapObs]
    exact h r hr θ b _ x l l' D hD

/-- On a configuration, a rule on pairs reads the set of the points and colours. -/
theorem RuleProg.ofPairs_obs (off : Fin c) (Q : Finset (P × Fin c) → P → Fin c → Set (Fin c × P))
    (h) (cf : Snap n c) (x : P) (l : Fin c) (hne : (Q (Finset.univ.image cf) x l).Nonempty) :
    (RuleProg.ofPairs off Q h).R (obs cf) x l = Q (Finset.univ.image cf) x l := by
  rw [← pairs_obs] at hne ⊢
  exact orStay_of_nonempty (R := fun C => Q (pairs C)) hne

/-- The rule program reads only the set of the occupied pairs, as the robots of the source do. -/
def RuleProg.ReadsPairs (A : RuleProg) : Prop := ∀ C C', pairs C = pairs C' → A.R C = A.R C'

theorem RuleProg.ofPairs_readsPairs (off : Fin c)
    (Q : Finset (P × Fin c) → P → Fin c → Set (Fin c × P)) (h) :
    (RuleProg.ofPairs off Q h).ReadsPairs := by
  intro C C' hC
  funext x l
  exact congrArg (fun V => orStay (fun _ : Obs c => Q V) ∅ x l) hC

/-- **The marks say more than the pairs**: three robots on two points, two of them together on the
first or on the second point, show the same pairs and different observations. -/
theorem marks_say_more {a b : P × Fin c} (hab : a ≠ b) :
    pairs (obs ![a, a, b]) = pairs (obs ![a, b, b]) ∧ obs ![a, a, b] ≠ obs ![a, b, b] := by
  constructor
  · rw [pairs_obs, pairs_obs]
    ext x
    simp [Fin.exists_fin_succ]
  · intro h
    have h1 : (a, Occupancy.single) ∈ obs ![a, b, b] := by
      rw [mem_obs_single, Finset.card_eq_one]
      refine ⟨0, ?_⟩
      ext i
      fin_cases i <;> simp [hab.symm]
    rw [← h, mem_obs_single, Finset.card_eq_one] at h1
    obtain ⟨i, hi⟩ := h1
    have h0 : (0 : Fin 3) ∈ ({i} : Finset (Fin 3)) := by rw [← hi]; simp
    have h2 : (1 : Fin 3) ∈ ({i} : Finset (Fin 3)) := by rw [← hi]; simp
    rw [Finset.mem_singleton] at h0 h2
    exact absurd (h0.trans h2.symm) (by decide)

/-! ## The abstract transition system -/

/-- The phase of a robot.  After a *Look* it holds the configuration `cf` it saw (stale from then
on), the colour `l` it will show and the point `y` where its move will end. -/
inductive Ph (n c : ℕ) where
  /-- the robot waits -/
  | idle : Ph n c
  /-- the robot has looked at `cf`; its colour `l` and its stop `y` are decided -/
  | looked (cf : Snap n c) (l : Fin c) (y : P) : Ph n c
  /-- the robot shows its new colour and moves to `y` -/
  | moving (y : P) : Ph n c

/-- The abstract state: points, colours, phases. -/
structure GS (n c : ℕ) where
  /-- the point of each robot -/
  pos : Fin n → P
  /-- the colour of each robot -/
  lt : Fin n → Fin c
  /-- the phase of each robot -/
  ph : Fin n → Ph n c

theorem GS.ext' {a b : GS n c} (h1 : a.pos = b.pos) (h2 : a.lt = b.lt) (h3 : a.ph = b.ph) :
    a = b := by
  cases a; cases b; simp_all

/-- The current configuration. -/
def cur (g : GS n c) : Snap n c := fun j => (g.pos j, g.lt j)

/-- The start: every robot waits and shows the first colour. -/
def start (p : Config n) (off : Fin c) : GS n c := ⟨p, fun _ => off, fun _ => .idle⟩

/-- The **outcomes** of a *Look*: an allowed colour, and a point where a non-rigid move to the
allowed destination may stop: the destination, or a point of the segment at distance at least
`1`. -/
def Outcome (R : Rule c) (C : Obs c) (x : P) (l : Fin c) : Set (Fin c × P) :=
  {o | ∃ D, (o.1, D) ∈ R C x l ∧ NonRigidMove 1 x D o.2}

/-- **One abstract step.**  The adversary picks the robot, the outcome of a *Look* and the points
of a move. -/
inductive Step (R : Rule c) (g : GS n c) : GS n c → Prop where
  /-- nothing happens -/
  | stay : Step R g g
  /-- a waiting robot looks, and its outcome is fixed -/
  | look (i : Fin n) (l : Fin c) (y : P) (h : g.ph i = .idle)
      (ho : (l, y) ∈ Outcome R (obs (cur g)) (g.pos i) (g.lt i)) :
      Step R g { g with ph := Function.update g.ph i (.looked (cur g) l y) }
  /-- a robot that has looked shows its new colour and starts its move -/
  | compute (i : Fin n) (cf : Snap n c) (l : Fin c) (y : P) (h : g.ph i = .looked cf l y) :
      Step R g { g with lt := Function.update g.lt i l, ph := Function.update g.ph i (.moving y) }
  /-- a moving robot advances on its segment -/
  | slide (i : Fin n) (y q : P) (h : g.ph i = .moving y) (hq : q ∈ segment ℝ (g.pos i) y) :
      Step R g { g with pos := Function.update g.pos i q }
  /-- a moving robot ends its move -/
  | arrive (i : Fin n) (y : P) (h : g.ph i = .moving y) :
      Step R g { g with pos := Function.update g.pos i y, ph := Function.update g.ph i .idle }

/-- An abstract run. -/
def Run (R : Rule c) (g : ℕ → GS n c) : Prop := ∀ t, Step R (g t) (g (t + 1))

/-- Robot `i` looks at time `t`. -/
def Looks (g : ℕ → GS n c) (t : ℕ) (i : Fin n) : Prop :=
  (g t).ph i = .idle ∧ ∃ l y, (g (t + 1)).ph i = .looked (cur (g t)) l y

/-- Robot `i` completes a cycle at time `t`. -/
def Completes (g : ℕ → GS n c) (t : ℕ) (i : Fin n) : Prop :=
  (∃ y, (g t).ph i = .moving y) ∧ (g (t + 1)).ph i = .idle

/-- Fairness: every robot completes infinitely many cycles. -/
def Fair (g : ℕ → GS n c) : Prop := ∀ i T, ∃ t ≥ T, Completes g t i

/-- An **epoch**: in the times `s, …, u - 1` every robot looks and later completes a cycle. -/
def Epoch (g : ℕ → GS n c) (s u : ℕ) : Prop :=
  s ≤ u ∧ ∀ i, ∃ a b, s ≤ a ∧ a ≤ b ∧ b < u ∧ Looks g a i ∧ Completes g b i

/-- The times `s, …, t - 1` contain `m` consecutive epochs. -/
def Epochs (g : ℕ → GS n c) : ℕ → ℕ → ℕ → Prop
  | 0, s, t => s ≤ t
  | m + 1, s, t => ∃ u, Epoch g s u ∧ Epochs g m u t

/-- **The rule solves the instance**: every fair abstract run from the start forms the sequence
for ever. -/
def SolvesAbs (R : Rule c) (off : Fin c) (w : SeqWorld) : Prop :=
  ∀ g : ℕ → GS w.1 c, Run R g → Fair g → g 0 = start w.2.2.start off →
    GoalSetDirect w.2.2.length (fun t => (g t).pos) w.2.2.seq

/-- `B` epochs suffice, in every fair abstract run, to form the sequence once. -/
def TimeBdAbs (R : Rule c) (off : Fin c) (w : SeqWorld) (B : ℕ) : Prop :=
  ∀ g : ℕ → GS w.1 c, Run R g → Fair g → g 0 = start w.2.2.start off →
    ∀ T, Epochs g B 0 T → FormedOnceBy (fun t => (g t).pos) w.2.2.seq T

theorem Outcome.mono {R R' : Rule c} (h : ∀ C x l, R C x l ⊆ R' C x l) (C : Obs c) (x : P)
    (l : Fin c) : Outcome R C x l ⊆ Outcome R' C x l :=
  fun _ ⟨D, h1, h2⟩ => ⟨D, h _ _ _ h1, h2⟩

/-- A step of a smaller rule is a step of a larger one. -/
theorem Step.mono {R R' : Rule c} (h : ∀ C x l, R C x l ⊆ R' C x l) {g g' : GS n c}
    (hs : Step R g g') : Step R' g g' := by
  cases hs with
  | stay => exact .stay
  | look i l y h1 h2 => exact .look i l y h1 (Outcome.mono h _ _ _ h2)
  | compute i cf l y h1 => exact .compute i cf l y h1
  | slide i y q h1 h2 => exact .slide i y q h1 h2
  | arrive i y h1 => exact .arrive i y h1

theorem SolvesAbs.anti {R R' : Rule c} (h : ∀ C x l, R C x l ⊆ R' C x l) {off : Fin c}
    {w : SeqWorld} (hs : SolvesAbs R' off w) : SolvesAbs R off w :=
  fun g hg hf h0 => hs g (fun t => (hg t).mono h) hf h0

/-! ## One robot across a step -/

section OneRobot
variable {R : Rule c} {g g' : GS n c}

/-- At most one robot changes in a step. -/
theorem Step.others (h : Step R g g') :
    ∃ s : Set (Fin n), s.Subsingleton ∧
      ∀ j ∉ s, g'.pos j = g.pos j ∧ g'.lt j = g.lt j ∧ g'.ph j = g.ph j := by
  cases h with
  | stay => exact ⟨∅, Set.subsingleton_empty, fun j _ => ⟨rfl, rfl, rfl⟩⟩
  | look i | compute i | slide i | arrive i =>
    refine ⟨{i}, Set.subsingleton_singleton, fun j hj => ?_⟩
    have hj' : j ≠ i := hj
    simp [Function.update_of_ne hj']

/-- A waiting robot keeps its point and colour; it waits on, or it has looked. -/
theorem Step.of_idle (h : Step R g g') {j : Fin n} (hj : g.ph j = .idle) :
    g'.pos j = g.pos j ∧ g'.lt j = g.lt j ∧ (g'.ph j = .idle ∨
      ∃ l y, g'.ph j = .looked (cur g) l y ∧
        (l, y) ∈ Outcome R (obs (cur g)) (g.pos j) (g.lt j)) := by
  cases h with
  | stay => exact ⟨rfl, rfl, Or.inl hj⟩
  | look i l y h1 h2 =>
    by_cases hij : j = i
    · subst hij; exact ⟨rfl, rfl, Or.inr ⟨l, y, by simp, h2⟩⟩
    · simp [Function.update_of_ne hij, hj]
  | compute i cf l y h1 | slide i y q h1 h2 | arrive i y h1 =>
    have hij : j ≠ i := by rintro rfl; rw [hj] at h1; cases h1
    simp [Function.update_of_ne hij, hj]

/-- A robot that has looked keeps its point; it holds on, or it takes its new colour and starts its
move to the decided point. -/
theorem Step.of_looked (h : Step R g g') {j : Fin n} {cf : Snap n c} {l : Fin c} {y : P}
    (hj : g.ph j = .looked cf l y) :
    g'.pos j = g.pos j ∧ ((g'.lt j = g.lt j ∧ g'.ph j = .looked cf l y) ∨
      (g'.lt j = l ∧ g'.ph j = .moving y)) := by
  cases h with
  | stay => exact ⟨rfl, Or.inl ⟨rfl, hj⟩⟩
  | compute i cf' l' y' h1 =>
    by_cases hij : j = i
    · subst hij
      rw [hj] at h1
      cases h1
      exact ⟨rfl, Or.inr ⟨by simp, by simp⟩⟩
    · simp [Function.update_of_ne hij, hj]
  | look i _ _ h1 _ | slide i _ _ h1 _ | arrive i _ h1 =>
    have hij : j ≠ i := by rintro rfl; rw [hj] at h1; cases h1
    simp [Function.update_of_ne hij, hj]

/-- A moving robot keeps its colour; it is on the way to its decided point, or it stands there and
waits. -/
theorem Step.of_moving (h : Step R g g') {j : Fin n} {y : P} (hj : g.ph j = .moving y) :
    g'.lt j = g.lt j ∧ ((g'.ph j = .moving y ∧ g'.pos j ∈ segment ℝ (g.pos j) y) ∨
      (g'.ph j = .idle ∧ g'.pos j = y)) := by
  cases h with
  | stay => exact ⟨rfl, Or.inl ⟨hj, left_mem_segment ℝ _ _⟩⟩
  | slide i y' q h1 h2 =>
    by_cases hij : j = i
    · subst hij
      rw [hj] at h1
      cases h1
      exact ⟨rfl, Or.inl ⟨hj, by simpa using h2⟩⟩
    · simp [Function.update_of_ne hij, hj, left_mem_segment]
  | arrive i y' h1 =>
    by_cases hij : j = i
    · subst hij
      rw [hj] at h1
      cases h1
      exact ⟨rfl, Or.inr ⟨by simp, by simp⟩⟩
    · simp [Function.update_of_ne hij, hj, left_mem_segment]
  | look i _ _ h1 _ | compute i _ _ _ h1 =>
    have hij : j ≠ i := by rintro rfl; rw [hj] at h1; cases h1
    simp [Function.update_of_ne hij, hj, left_mem_segment]

end OneRobot

/-! ## Runs: invariants, stale looks, cycles, epochs -/

section Runs
variable {R : Rule c} {g : ℕ → GS n c}

/-- A property that every step keeps holds for ever. -/
theorem Run.invariant (hg : Run R g) {I : GS n c → Prop} (hI : ∀ a b, I a → Step R a b → I b)
    {s : ℕ} (h0 : I (g s)) : ∀ t ≥ s, I (g t) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact h0
  | succ t _ ih => exact hI _ _ ih (hg t)

/-- A run read from time `s` on is a run. -/
theorem Run.shift (hg : Run R g) (s : ℕ) : Run R fun t => g (s + t) := fun t => hg (s + t)

theorem Fair.shift (hf : Fair g) (s : ℕ) : Fair fun t => g (s + t) := by
  intro i T
  obtain ⟨t, ht, hc⟩ := hf i (s + T)
  refine ⟨t - s, by omega, ?_⟩
  have e : s + (t - s) = t := by omega
  simp only [Completes, e, ← Nat.add_assoc] at hc ⊢
  exact hc

/-- What a robot holds after a *Look* is sound: it has not moved or changed colour since, and its
outcome is one that the rule allows on the configuration it saw. -/
def Sound (R : Rule c) (g : GS n c) : Prop :=
  ∀ i cf l y, g.ph i = .looked cf l y →
    cf i = cur g i ∧ (l, y) ∈ Outcome R (obs cf) (g.pos i) (g.lt i)

theorem sound_start (R : Rule c) (p : Config n) (off : Fin c) : Sound R (start p off) := by
  intro i cf l y h
  cases h

theorem Sound.step {a b : GS n c} (ha : Sound R a) (h : Step R a b) : Sound R b := by
  intro i cf l y hb
  cases hi : a.ph i with
  | idle =>
    obtain ⟨h1, h2, h3 | ⟨l', y', h3, h4⟩⟩ := h.of_idle hi
    · rw [h3] at hb; cases hb
    · rw [h3] at hb
      cases hb
      rw [h1, h2]
      exact ⟨by simp only [cur, h1, h2], h4⟩
  | looked cf' l' y' =>
    obtain ⟨h1, ⟨h2, h3⟩ | ⟨-, h3⟩⟩ := h.of_looked hi
    · rw [h3] at hb
      cases hb
      have := ha i cf l y hi
      simp only [cur, h1, h2] at this ⊢
      exact this
    · rw [h3] at hb; cases hb
  | moving y' =>
    obtain ⟨-, ⟨h3, -⟩ | ⟨h3, -⟩⟩ := h.of_moving hi <;> · rw [h3] at hb; cases hb

/-- In a run from the start the looks are sound at every time. -/
theorem Run.sound (hg : Run R g) {p : Config n} {off : Fin c} (h0 : g 0 = start p off) (t : ℕ) :
    Sound R (g t) :=
  hg.invariant (I := Sound R) (fun _ _ => Sound.step) (h0 ▸ sound_start R p off) t t.zero_le

/-- One full **cycle** of robot `i`: it looks at time `a`, shows its colour `l` after time `b`, and
stands on its decided point `y` after time `d`. -/
structure Cycle (R : Rule c) (g : ℕ → GS n c) (i : Fin n) (a b d : ℕ) (l : Fin c) (y : P) :
    Prop where
  look_lt : a < b
  compute_lt : b < d
  /-- the robot waits before its *Look* -/
  idle : (g a).ph i = .idle
  /-- the outcome is allowed on the configuration at the *Look* -/
  outcome : (l, y) ∈ Outcome R (obs (cur (g a))) ((g a).pos i) ((g a).lt i)
  /-- between *Look* and *Compute* the robot stands still with its old colour -/
  hold : ∀ t, a < t → t ≤ b → (g t).ph i = .looked (cur (g a)) l y ∧
    (g t).pos i = (g a).pos i ∧ (g t).lt i = (g a).lt i
  /-- during its move it shows its new colour and is on the segment to its stop -/
  move : ∀ t, b < t → t ≤ d → (g t).ph i = .moving y ∧ (g t).lt i = l ∧
    (g t).pos i ∈ segment ℝ ((g a).pos i) y
  /-- at the end it waits on its stop, with its new colour -/
  done : (g (d + 1)).ph i = .idle ∧ (g (d + 1)).pos i = y ∧ (g (d + 1)).lt i = l

theorem Run.looked_until (hg : Run R g) {i : Fin n} {cf : Snap n c} {l : Fin c} {y y' : P} :
    ∀ k s, (g s).ph i = .looked cf l y → (g (s + k)).ph i = .moving y' →
      ∃ b, s ≤ b ∧ b < s + k ∧ (∀ t, s ≤ t → t ≤ b → (g t).ph i = .looked cf l y ∧
        (g t).pos i = (g s).pos i ∧ (g t).lt i = (g s).lt i) ∧
        (g (b + 1)).ph i = .moving y ∧ (g (b + 1)).pos i = (g s).pos i ∧ (g (b + 1)).lt i = l := by
  intro k
  induction k with
  | zero => intro s hs hb; rw [Nat.add_zero, hs] at hb; cases hb
  | succ k ih =>
    intro s hs hb
    obtain ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := (hg s).of_looked hs
    · obtain ⟨b, b1, b2, b3, b4, b5, b6⟩ := ih (s + 1) h3
        (by rw [show s + 1 + k = s + (k + 1) by ring]; exact hb)
      refine ⟨b, by omega, by omega, fun t ht ht' => ?_, b4, b5.trans h1, b6⟩
      rcases Nat.eq_or_lt_of_le ht with rfl | ht
      · exact ⟨hs, rfl, rfl⟩
      · obtain ⟨e1, e2, e3⟩ := b3 t ht ht'
        exact ⟨e1, e2.trans h1, e3.trans h2⟩
    · refine ⟨s, le_rfl, by omega, fun t ht ht' => ?_, h3, h1, h2⟩
      obtain rfl : t = s := le_antisymm ht' ht
      exact ⟨hs, rfl, rfl⟩

theorem Run.moving_until (hg : Run R g) {i : Fin n} {y : P} :
    ∀ k s, (g s).ph i = .moving y → (g (s + k + 1)).ph i = .idle →
      ∃ d, s ≤ d ∧ d ≤ s + k ∧ (∀ t, s ≤ t → t ≤ d → (g t).ph i = .moving y ∧
        (g t).lt i = (g s).lt i ∧ (g t).pos i ∈ segment ℝ ((g s).pos i) y) ∧
        (g (d + 1)).ph i = .idle ∧ (g (d + 1)).pos i = y ∧ (g (d + 1)).lt i = (g s).lt i := by
  intro k
  induction k with
  | zero =>
    intro s hs hb
    obtain ⟨h1, ⟨h2, -⟩ | ⟨h2, h3⟩⟩ := (hg s).of_moving hs
    · rw [show s + 0 + 1 = s + 1 by ring, h2] at hb; cases hb
    · refine ⟨s, le_rfl, by omega, fun t ht ht' => ?_, h2, h3, h1⟩
      obtain rfl : t = s := le_antisymm ht' ht
      exact ⟨hs, rfl, left_mem_segment ℝ _ _⟩
  | succ k ih =>
    intro s hs hb
    obtain ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := (hg s).of_moving hs
    · obtain ⟨d, d1, d2, d3, d4, d5, d6⟩ := ih (s + 1) h2
        (by rw [show s + 1 + k + 1 = s + (k + 1) + 1 by ring]; exact hb)
      refine ⟨d, by omega, by omega, fun t ht ht' => ?_, d4, d5, d6.trans h1⟩
      rcases Nat.eq_or_lt_of_le ht with rfl | ht
      · exact ⟨hs, rfl, left_mem_segment ℝ _ _⟩
      · obtain ⟨e1, e2, e3⟩ := d3 t ht ht'
        exact ⟨e1, e2.trans h1,
          (convex_segment ((g s).pos i) y).segment_subset h3 (right_mem_segment ℝ _ _) e3⟩
    · refine ⟨s, le_rfl, by omega, fun t ht ht' => ?_, h2, h3, h1⟩
      obtain rfl : t = s := le_antisymm ht' ht
      exact ⟨hs, rfl, left_mem_segment ℝ _ _⟩

/-- A *Look* with a later completed cycle is the *Look* of a full cycle. -/
theorem Run.exists_cycle (hg : Run R g) {i : Fin n} {a e : ℕ} (ha : Looks g a i) (hae : a ≤ e)
    (he : Completes g e i) : ∃ b d l y, d ≤ e ∧ Cycle R g i a b d l y := by
  obtain ⟨hi, l₀, y₀, hl₀⟩ := ha
  obtain ⟨⟨y', hy'⟩, hidle⟩ := he
  obtain ⟨p1, p2, p3 | ⟨l, y, p3, p4⟩⟩ := (hg a).of_idle hi
  · rw [p3] at hl₀; cases hl₀
  have hne : a ≠ e := by rintro rfl; rw [hi] at hy'; cases hy'
  obtain ⟨b, b1, b2, b3, b4, b5, b6⟩ := hg.looked_until (e - (a + 1)) (a + 1) p3
    (by rw [show a + 1 + (e - (a + 1)) = e by omega]; exact hy')
  obtain ⟨d, d1, d2, d3, d4, d5, d6⟩ := hg.moving_until (e - (b + 1)) (b + 1) b4
    (by rw [show b + 1 + (e - (b + 1)) + 1 = e + 1 by omega]; exact hidle)
  refine ⟨b, d, l, y, by omega, by omega, by omega, hi, p4, fun t ht ht' => ?_,
    fun t ht ht' => ?_, d4, d5, d6.trans b6⟩
  · obtain ⟨e1, e2, e3⟩ := b3 t ht ht'
    exact ⟨e1, e2.trans p1, e3.trans p2⟩
  · obtain ⟨e1, e2, e3⟩ := d3 t ht ht'
    rw [b5, p1] at e3
    exact ⟨e1, e2.trans b6, e3⟩

/-- **In an epoch every robot performs a full cycle with a fresh *Look***. -/
theorem Epoch.cycle (hg : Run R g) {s u : ℕ} (h : Epoch g s u) (i : Fin n) :
    ∃ a b d l y, s ≤ a ∧ d < u ∧ Cycle R g i a b d l y := by
  obtain ⟨a, e, h1, h2, h3, h4, h5⟩ := h.2 i
  obtain ⟨b, d, l, y, hd, hc⟩ := hg.exists_cycle h4 h2 h5
  exact ⟨a, b, d, l, y, h1, by omega, hc⟩

theorem Epoch.mono {s s' u u' : ℕ} (hs : s' ≤ s) (hu : u ≤ u') (h : Epoch g s u) :
    Epoch g s' u' :=
  ⟨hs.trans (h.1.trans hu), fun i => by
    obtain ⟨a, b, h1, h2, h3, h4⟩ := h.2 i
    exact ⟨a, b, hs.trans h1, h2, h3.trans_le hu, h4⟩⟩

theorem Run.look_between (hg : Run R g) {i : Fin n} {y : P} :
    ∀ k s, (g s).ph i = .idle → (g (s + k)).ph i = .moving y →
      ∃ a, s ≤ a ∧ a < s + k ∧ Looks g a i := by
  intro k
  induction k with
  | zero => intro s hs hb; rw [Nat.add_zero, hs] at hb; cases hb
  | succ k ih =>
    intro s hs hb
    obtain ⟨-, -, h | ⟨l, y', h, -⟩⟩ := (hg s).of_idle hs
    · obtain ⟨a, h1, h2, h3⟩ := ih (s + 1) h
        (by rw [show s + 1 + k = s + (k + 1) by ring]; exact hb)
      exact ⟨a, by omega, by omega, h3⟩
    · exact ⟨s, le_rfl, by omega, hs, l, y', h⟩

/-- **Fairness as epochs**: a run is fair exactly when an epoch starts at every time. -/
theorem Run.fair_iff_epoch (hg : Run R g) : Fair g ↔ ∀ s, ∃ u, Epoch g s u := by
  constructor
  · intro hf s
    have h : ∀ i, ∃ a b, s ≤ a ∧ a ≤ b ∧ Looks g a i ∧ Completes g b i := by
      intro i
      obtain ⟨t, ht, -, hidle⟩ := hf i s
      obtain ⟨b, hb, hc⟩ := hf i (t + 1)
      obtain ⟨y, hy⟩ := hc.1
      obtain ⟨a, h1, h2, h3⟩ := hg.look_between (b - (t + 1)) (t + 1) hidle
        (by rw [show t + 1 + (b - (t + 1)) = b by omega]; exact hy)
      exact ⟨a, b, by omega, by omega, h3, hc⟩
    choose a b h1 h2 h3 h4 using h
    refine ⟨s + Finset.univ.sup b + 1, by omega, fun i => ⟨a i, b i, h1 i, h2 i, ?_, h3 i, h4 i⟩⟩
    have := Finset.le_sup (f := b) (Finset.mem_univ i)
    omega
  · intro h i T
    obtain ⟨u, -, hu⟩ := h T
    obtain ⟨a, b, h1, h2, -, -, h5⟩ := hu i
    exact ⟨b, h1.trans h2, h5⟩

/-- A fair run is an endless series of epochs. -/
theorem Run.epoch_series (hg : Run R g) (hf : Fair g) (s : ℕ) :
    ∃ τ : ℕ → ℕ, τ 0 = s ∧ ∀ m, Epoch g (τ m) (τ (m + 1)) := by
  choose e he using hg.fair_iff_epoch.1 hf
  exact ⟨fun m => Nat.rec s (fun _ t => e t) m, rfl, fun m => he _⟩

/-- A fair run contains any number of epochs from any time on. -/
theorem Run.exists_epochs (hg : Run R g) (hf : Fair g) : ∀ m s, ∃ t, Epochs g m s t
  | 0, s => ⟨s, le_rfl⟩
  | m + 1, s => by
    obtain ⟨u, hu⟩ := hg.fair_iff_epoch.1 hf s
    obtain ⟨t, ht⟩ := hg.exists_epochs hf m u
    exact ⟨t, u, hu, ht⟩

end Runs

/-! ## The non-rigid stop -/

/-- The stops that the travel of the adversary can reach are exactly those of `NonRigidMove`. -/
theorem exists_travel {x D y : P} (h : NonRigidMove 1 x D y) : ∃ τ, stopPoint x D τ 1 = y := by
  obtain ⟨hs, rfl | hd⟩ := h
  · exact ⟨1, by simp [stopPoint]⟩
  rw [segment_eq_image'] at hs
  obtain ⟨τ, ⟨h0, h1⟩, rfl⟩ := hs
  refine ⟨τ, ?_⟩
  have hd' : 1 ≤ τ * dist x D := by
    have : dist x (x + τ • (D - x)) = τ * dist x D := by
      rw [dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0, dist_eq_norm',]
    rwa [this] at hd
  rcases h1.eq_or_lt with rfl | h1
  · simp [stopPoint]
  · simp only [stopPoint, not_le.2 h1, dite_false, h0, hd', and_self, dite_true]

/-! ## From a program to its rule -/

/-- The view of a robot with point `x` and colour `l` in the frame `F`, from the observation. -/
def viewObs (k : ℕ) (F : Frame) (C : Obs c) (x : P) (l : Fin c) : LightView .weak (Fin c) k where
  own := F.toLocal x
  seen := seenOf (mapObs F.toLocal C)
  ownLight := some l
  othersLights := mapObs F.toLocal C

/-- **The view of the engine is a function of the observation**, the own point and the own
colour. -/
theorem viewOf_eq {k : ℕ} (F : Frame) (cf : Snap k c) (i : Fin k) :
    viewOf F cf i = viewObs k F (obs cf) (cf i).1 (cf i).2 := by
  have h := mapObs_obs (toLocal_injective F) cf
  have h2 := observe_fst (Finset.univ.val.map fun j => (F.toLocal (cf j).1, (cf j).2))
  rw [Multiset.map_map] at h2
  unfold viewOf viewObs
  rw [h]
  congr 1

section Prog
variable {k : ℕ}

/-- The answer of the program, with the destination in global coordinates. -/
def answer (prog : SeqProgram axesLA k) (S : SeqData) (F : Frame) (C : Obs prog.c) (x : P)
    (l : Fin prog.c) : Fin prog.c × P :=
  ((prog.compute S (viewObs k F C x l)).2.1, F.toGlobal (prog.compute S (viewObs k F C x l)).2.2)

/-- **The rule of a program**: its answers over all frames of the common chirality. -/
def ruleOf (prog : SeqProgram axesLA k) (S : SeqData) : Rule prog.c :=
  fun C x l => {o | ∃ F : Frame, F.R.det = 1 ∧ o = answer prog S F C x l}

/-- The rule of a team-free program does not depend on the team that runs it. -/
theorem ruleOf_run (u : SeqProgram axesLA 0) (k : ℕ) (S : SeqData) :
    ruleOf (run u k) S = ruleOf u S := rfl

theorem ruleOf_total (prog : SeqProgram axesLA k) (S : SeqData) (C : Obs prog.c) (x : P)
    (l : Fin prog.c) : (ruleOf prog S C x l).Nonempty :=
  ⟨_, compassFrame, by simp [compassFrame], rfl⟩

theorem ruleOf_equivariant (prog : SeqProgram axesLA k) (S : SeqData) :
    Equivariant (ruleOf prog S) := by
  rintro r hr θ b C x l l' D ⟨F, hF, h⟩
  obtain ⟨G, hG, hGe⟩ := exists_frame hr θ b
  refine ⟨changeFrame F G, changeFrame_det hF hG, ?_⟩
  have hv : viewObs k (changeFrame F G) (mapObs G.toLocal C) (G.toLocal x) l =
      viewObs k F C x l := by
    simp only [viewObs, mapObs_mapObs, changeFrame_toLocal,
      show (changeFrame F G).toLocal ∘ G.toLocal = F.toLocal from
        funext (changeFrame_toLocal F G)]
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  rw [← hGe]
  unfold answer
  rw [hv, changeFrame_toGlobal, h1, h2]

/-- The rule program of a program with the sequence fixed. -/
def ruleProg (prog : SeqProgram axesLA k) (S : SeqData) : RuleProg :=
  ⟨prog.c, prog.initLight, ruleOf prog S, ruleOf_equivariant prog S, ruleOf_total prog S⟩

/-! ## The engine as abstract steps -/

variable (prog : SeqProgram axesLA k) (S : SeqData)

/-- The system of the program. -/
abbrev Sys := PlaneAlgo.system axesLA (prog.at S)

/-- The event states of the program. -/
abbrev ESt := EState (Sys prog S) (planeState axesLA.memory)

/-- One event of the engine. -/
abbrev estep (s : ESt prog S) (a : PlaneAdv k) (e : Ev k P) : ESt prog S :=
  s.run (PlaneAlgo.algorithm axesLA (prog.at S)) (planePaths axesLA (prog.at S)) a e

/-- The colour and the stop that a *Look* at `cf` with the choices `a` leads to. -/
def outE (a : PlaneAdv k) (cf : Snap k prog.c) (i : Fin k) : Fin prog.c × P :=
  ((answer prog S (a.frames i) (obs cf) (cf i).1 (cf i).2).1,
    stopPoint (cf i).1 (answer prog S (a.frames i) (obs cf) (cf i).1 (cf i).2).2 (a.travel i) 1)

theorem outE_mem {a : PlaneAdv k} {i : Fin k} (h : (a.frames i).R.det = 1) (cf : Snap k prog.c) :
    outE prog S a cf i ∈ Outcome (ruleOf prog S) (obs cf) (cf i).1 (cf i).2 :=
  ⟨_, ⟨_, h, rfl⟩, stopPoint_nonRigid _ _ _ _⟩

theorem exists_outE {C : Snap k prog.c} {i : Fin k} {o : Fin prog.c × P}
    (h : o ∈ Outcome (ruleOf prog S) (obs C) (C i).1 (C i).2) :
    ∃ a : PlaneAdv k, (∀ j, (a.frames j).R.det = 1) ∧ outE prog S a C i = o := by
  obtain ⟨D, ⟨F, hF, h1⟩, h2⟩ := h
  obtain ⟨τ, hτ⟩ := exists_travel h2
  obtain ⟨e1, e2⟩ := Prod.mk.inj h1
  refine ⟨⟨fun _ => F, fun _ => τ⟩, fun _ => hF, Prod.ext e1.symm ?_⟩
  exact (congrArg (fun z => stopPoint (C i).1 z τ 1) e2.symm).trans hτ

/-- The engine's *Compute* and *Move* lead to `outE`. -/
theorem engine_out (st : planeState axesLA.memory) (a : PlaneAdv k) (cf : Snap k prog.c)
    (i : Fin k) :
    ((PlaneAlgo.algorithm axesLA (prog.at S)).compute st ((Sys prog S).look a cf i)).2.1 =
      (outE prog S a cf i).1 ∧
    (Sys prog S).move a cf i
      ((PlaneAlgo.algorithm axesLA (prog.at S)).compute st ((Sys prog S).look a cf i)).2.2 =
      (outE prog S a cf i).2 := by
  have h := (view_eq (s := .async) (m := .nonRigid 1) (prog.at S) a cf i).trans
    (viewOf_eq (a.frames i) cf i)
  exact ⟨congrArg (fun v => (prog.compute S v).2.1) h,
    congrArg (fun v => stopPoint (cf i).1 ((a.frames i).toGlobal (prog.compute S v).2.2)
      (a.travel i) 1) h⟩

/-- The abstract phase of a phase of the engine. -/
def absPh (j : Fin k) : Phase (Sys prog S) → Ph k prog.c
  | .idle => .idle
  | .looked a cf => .looked cf (outE prog S a cf j).1 (outE prog S a cf j).2
  | .moving y => .moving y

/-- The abstract state of a state of the engine. -/
def absS (s : ESt prog S) : GS k prog.c :=
  ⟨fun j => (s.conf j).1.1, fun j => (s.conf j).1.2, fun j => absPh prog S j (s.phase j)⟩

variable {prog S}

theorem absPh_idle {j : Fin k} {p : Phase (Sys prog S)} (h : absPh prog S j p = .idle) :
    p = .idle := by cases p <;> first | rfl | cases h

theorem absPh_moving {j : Fin k} {p : Phase (Sys prog S)} {y : P}
    (h : absPh prog S j p = .moving y) : p = .moving y := by
  cases p with
  | moving z => cases h; rfl
  | idle => cases h
  | looked a cf => cases h

theorem absPh_looked {j : Fin k} {p : Phase (Sys prog S)} {cf : Snap k prog.c} {l : Fin prog.c}
    {y : P} (h : absPh prog S j p = .looked cf l y) :
    ∃ a, p = .looked a cf ∧ outE prog S a cf j = (l, y) := by
  cases p with
  | looked a cf' => cases h; exact ⟨a, rfl, rfl⟩
  | idle => cases h
  | moving z => cases h

private theorem upd_proj {α β : Type} (f : Fin k → α) (π : α → β) (i j : Fin k) (v : α) :
    π (Function.update f i v j) = Function.update (fun j => π (f j)) i (π v) j := by
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

private theorem upd_keep {α β : Type} (f : Fin k → α) (π : α → β) (i j : Fin k) (v : α)
    (hv : π v = π (f i)) : π (Function.update f i v j) = π (f j) := by
  by_cases h : j = i
  · subst h; simpa using hv
  · simp [Function.update_of_ne h]

theorem abs_look {s : ESt prog S} {i : Fin k} (a : PlaneAdv k) (h : s.phase i = .idle) :
    absS prog S (estep prog S s a (.look i)) =
      { absS prog S s with ph := Function.update (absS prog S s).ph i (.looked (cur (absS prog S s))
          (outE prog S a (cur (absS prog S s)) i).1 (outE prog S a (cur (absS prog S s)) i).2) } := by
  simp only [estep, EState.run, h]
  refine GS.ext' rfl rfl (funext fun j => ?_)
  by_cases hj : j = i
  · subst hj
    simp only [absS, Function.update_self]
    rfl
  · simp only [absS, Function.update_of_ne hj]

theorem abs_compute {s : ESt prog S} {i : Fin k} (a : PlaneAdv k) {a' : PlaneAdv k}
    {cf : Snap k prog.c} (h : s.phase i = .looked a' cf) :
    absS prog S (estep prog S s a (.compute i)) =
      { absS prog S s with
        lt := Function.update (absS prog S s).lt i (outE prog S a' cf i).1
        ph := Function.update (absS prog S s).ph i (.moving (outE prog S a' cf i).2) } := by
  obtain ⟨h1, h2⟩ := engine_out prog S (s.conf i).2 a' cf i
  simp only [estep, EState.run, h]
  refine GS.ext' (funext fun j => ?_) (funext fun j => ?_) (funext fun j => ?_)
  · exact upd_keep s.conf (fun z => z.1.1) i j _ rfl
  · exact (upd_proj s.conf (fun z => z.1.2) i j _).trans
      (congrArg (fun z => Function.update (fun j => (s.conf j).1.2) i z j) h1)
  · by_cases hj : j = i
    · subst hj
      simp only [absS, Function.update_self]
      exact congrArg Ph.moving h2
    · simp only [absS, Function.update_of_ne hj]

theorem abs_progress {s : ESt prog S} {i : Fin k} (a : PlaneAdv k) {y q : P}
    (h : s.phase i = .moving y) (hq : q ∈ segment ℝ ((absS prog S s).pos i) y) :
    absS prog S (estep prog S s a (.progress i q)) =
      { absS prog S s with pos := Function.update (absS prog S s).pos i q } := by
  have hq' : (planePaths axesLA (prog.at S)).on (s.conf i).1.1 y q := hq
  simp only [estep, EState.run, h, hq', ite_true]
  exact GS.ext' (funext fun j => upd_proj s.conf (fun z => z.1.1) i j _)
    (funext fun j => upd_keep s.conf (fun z => z.1.2) i j _ rfl) rfl

theorem abs_arrive {s : ESt prog S} {i : Fin k} (a : PlaneAdv k) {y : P}
    (h : s.phase i = .moving y) :
    absS prog S (estep prog S s a (.arrive i)) =
      { absS prog S s with
        pos := Function.update (absS prog S s).pos i y
        ph := Function.update (absS prog S s).ph i .idle } := by
  simp only [estep, EState.run, h]
  refine GS.ext' (funext fun j => upd_proj s.conf (fun z => z.1.1) i j _)
    (funext fun j => upd_keep s.conf (fun z => z.1.2) i j _ rfl) (funext fun j => ?_)
  by_cases hj : j = i
  · subst hj; simp only [absS, Function.update_self, absPh]
  · simp only [absS, Function.update_of_ne hj]

/-- **One event of the engine is one abstract step** of the rule of the program. -/
theorem engine_step (s : ESt prog S) (a : PlaneAdv k) (ha : ∀ i, (a.frames i).R.det = 1)
    (e : Ev k P) : Step (ruleOf prog S) (absS prog S s) (absS prog S (estep prog S s a e)) := by
  rcases e with _ | i | i | ⟨i, q⟩ | i
  · exact .stay
  · cases h : s.phase i with
    | idle =>
      rw [abs_look a h]
      exact .look i _ _ (by simp only [absS, h, absPh]) (outE_mem prog S (ha i) _)
    | looked | moving => simp only [estep, EState.run, h]; exact .stay
  · cases h : s.phase i with
    | looked a' cf =>
      rw [abs_compute a h]
      exact .compute i cf _ _ (congrArg (absPh prog S i) h)
    | idle | moving => simp only [estep, EState.run, h]; exact .stay
  · cases h : s.phase i with
    | moving y =>
      by_cases hq : q ∈ segment ℝ ((absS prog S s).pos i) y
      · rw [abs_progress a h hq]
        exact .slide i y q (by simp only [absS, h, absPh]) hq
      · have hq' : ¬ (planePaths axesLA (prog.at S)).on (s.conf i).1.1 y q := hq
        simp only [estep, EState.run, h, hq', ite_false]
        exact .stay
    | idle | looked => simp only [estep, EState.run, h]; exact .stay
  · cases h : s.phase i with
    | moving y =>
      rw [abs_arrive a h]
      exact .arrive i y (by simp only [absS, h, absPh])
    | idle | looked => simp only [estep, EState.run, h]; exact .stay

/-- **Every abstract step is one event of the engine**, with choices that depend only on the
abstract states. -/
theorem exists_engine_step {g g' : GS k prog.c} (h : Step (ruleOf prog S) g g') :
    ∃ (a : PlaneAdv k) (e : Ev k P), (∀ i, (a.frames i).R.det = 1) ∧
      ∀ s : ESt prog S, absS prog S s = g → absS prog S (estep prog S s a e) = g' := by
  have hd : ∀ i : Fin k, ((adv0 k).frames i).R.det = 1 := fun _ => by simp [adv0, compassFrame]
  cases h with
  | stay => exact ⟨adv0 k, .idle, hd, fun s hs => hs⟩
  | look i l y h1 h2 =>
    obtain ⟨a, ha, ho⟩ := exists_outE prog S (C := cur g) (i := i) h2
    refine ⟨a, .look i, ha, ?_⟩
    rintro s rfl
    rw [abs_look a (absPh_idle h1), ho]
  | compute i cf l y h1 =>
    refine ⟨adv0 k, .compute i, hd, ?_⟩
    rintro s rfl
    obtain ⟨a', hp, ho⟩ := absPh_looked h1
    rw [abs_compute _ hp, ho]
  | slide i y q h1 h2 =>
    refine ⟨adv0 k, .progress i q, hd, ?_⟩
    rintro s rfl
    exact abs_progress _ (absPh_moving h1) h2
  | arrive i y h1 =>
    refine ⟨adv0 k, .arrive i, hd, ?_⟩
    rintro s rfl
    exact abs_arrive _ (absPh_moving h1)

/-! ## Runs of the engine as abstract runs -/

/-- The abstract states of an event run. -/
def absRun (r : PlaneEventRun axesLA (prog.at S)) : ℕ → GS k prog.c :=
  fun t => absS prog S (r.state t)

/-- The positions of the abstract states are the positions of the run. -/
theorem absRun_pos (r : PlaneEventRun axesLA (prog.at S)) :
    (fun t => (absRun r t).pos) = r.posAt := rfl

theorem looks_iff (r : PlaneEventRun axesLA (prog.at S)) (t : ℕ) (i : Fin k) :
    Looks (absRun r) t i ↔ r.Looks t i := by
  constructor
  · rintro ⟨h, l, y, h'⟩
    have hp := absPh_idle h
    obtain ⟨a, ha, -⟩ := absPh_looked h'
    refine ⟨?_, hp⟩
    change ((r.state t).run _ _ (r.adv t) (r.ev t)).phase i = _ at ha
    rcases he : r.ev t with _ | j | j | ⟨j, q⟩ | j
    · rw [he] at ha; simp only [EState.run] at ha; rw [hp] at ha; cases ha
    · by_cases hj : i = j
      · rw [hj]
      · rw [he] at ha
        simp only [EState.run] at ha
        split at ha <;> simp only [Function.update_of_ne hj, hp] at ha <;> cases ha
    all_goals
      exfalso
      rw [he] at ha
      simp only [EState.run] at ha
      by_cases hj : i = j
      · subst hj; rw [hp] at ha; simp only [hp] at ha; cases ha
      · split at ha <;> (try split_ifs at ha) <;>
          simp only [Function.update_of_ne hj, hp] at ha <;> cases ha
  · rintro ⟨he, hp⟩
    refine ⟨by simp only [absRun, absS, hp, absPh], ?_⟩
    have h : absRun r (t + 1) = _ := (congrArg (fun e => absS prog S
      (estep prog S (r.state t) (r.adv t) e)) he).trans (abs_look (r.adv t) hp)
    rw [h]
    exact ⟨_, _, Function.update_self _ _ _⟩

theorem completes_iff (r : PlaneEventRun axesLA (prog.at S)) (t : ℕ) (i : Fin k) :
    Completes (absRun r) t i ↔ r.Completes t i := by
  constructor
  · rintro ⟨⟨y, h⟩, h'⟩
    have hp := absPh_moving h
    have ha := absPh_idle h'
    refine ⟨?_, y, hp⟩
    change ((r.state t).run _ _ (r.adv t) (r.ev t)).phase i = _ at ha
    rcases he : r.ev t with _ | j | j | ⟨j, q⟩ | j
    · rw [he] at ha; simp only [EState.run] at ha; rw [hp] at ha; cases ha
    all_goals
      by_cases hj : i = j
      · first
          | (exfalso; subst hj; rw [he] at ha; simp only [EState.run, hp] at ha
             first
              | cases ha
              | (split_ifs at ha <;> simp only [hp] at ha <;> cases ha))
          | rw [hj]
      · exfalso
        rw [he] at ha
        simp only [EState.run] at ha
        split at ha <;> (try split_ifs at ha) <;>
          simp only [Function.update_of_ne hj, hp] at ha <;> cases ha
  · rintro ⟨he, y, hp⟩
    refine ⟨⟨y, by simp only [absRun, absS, hp, absPh]⟩, ?_⟩
    have h : absRun r (t + 1) = _ := (congrArg (fun e => absS prog S
      (estep prog S (r.state t) (r.adv t) e)) he).trans (abs_arrive (r.adv t) hp)
    rw [h]
    exact Function.update_self _ _ _

/-- The epochs of the engine are the abstract epochs. -/
theorem epochs_iff (r : PlaneEventRun axesLA (prog.at S)) :
    ∀ m s t, Epochs (absRun r) m s t ↔ r.EpochsOn Set.univ m s t := by
  intro m s t
  rw [PlaneEventRun.epochsOn_iff (PlaneAlgo.noHalt_of_axes _ rfl)]
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    simp only [Epochs, ERun.EpochsOn, ERun.EpochOn, Epoch, ih, looks_iff, completes_iff,
      Set.mem_univ, true_implies]

/-- The initial configuration of the program at the points `p`. -/
abbrev conf₀ (prog : SeqProgram axesLA k) (S : SeqData) (p : Config k) :
    Configuration (Sys prog S) (planeState axesLA.memory) :=
  PlaneInstance.initialConf axesLA (prog.at S) rfl (⟨p, 0⟩ : PlaneInstance k)

/-- **An admitted event run is a fair abstract run** of the rule of the program. -/
theorem abs_of_admitted {p : Config k} {r : PlaneEventRun axesLA (prog.at S)}
    {d : PlaneEventCrash r} (h : partsLA.eventAdmitted axesLA (conf₀ prog S p) r d) :
    Run (ruleOf prog S) (absRun r) ∧ Fair (absRun r) ∧
      absRun r 0 = start p prog.initLight := by
  obtain ⟨h0, hfr, hcr, hfair, -⟩ := h
  have hdet : ∀ t i, ((show PlaneAdv k from r.adv t).frames i).R.det = 1 := fun t i =>
    mem_chiralityFrames_similarity.1 (PlaneUnit.withUnit.left hfr t i)
  have hcr' : d.crashed = ∅ := (Set.ncard_eq_zero hcr.1).1 (Nat.le_zero.1 hcr.2)
  refine ⟨fun t => engine_step (r.state t) (r.adv t) (hdet t) (r.ev t), fun i T => ?_, ?_⟩
  · obtain ⟨t, ht, hc⟩ := hfair i (by rw [hcr']; exact Set.notMem_empty i)
      (PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ rfl) r i) T
    exact ⟨t, ht, (completes_iff r t i).2 hc⟩
  · show absS prog S ⟨r.c₀, fun _ => .idle⟩ = _
    rw [h0]; rfl

/-- **Every fair abstract run of the rule of a program is an admitted event run.** -/
theorem exists_admitted {p : Config k} {g : ℕ → GS k prog.c} (hg : Run (ruleOf prog S) g)
    (hf : Fair g) (h0 : g 0 = start p prog.initLight) :
    ∃ (r : PlaneEventRun axesLA (prog.at S)) (d : PlaneEventCrash r),
      partsLA.eventAdmitted axesLA (conf₀ prog S p) r d ∧ absRun r = g := by
  choose a e hdet hstep using fun t => exists_engine_step (hg t)
  let r : PlaneEventRun axesLA (prog.at S) := ⟨conf₀ prog S p, e, a⟩
  have hr : absRun r = g := by
    funext t
    induction t with
    | zero => rw [h0]; rfl
    | succ t ih => exact hstep t _ ih
  refine ⟨r, ⟨∅, fun _ => 0, fun i hi => absurd hi (Set.notMem_empty i)⟩,
    ⟨rfl, ?_, AtMostFaulty.empty _, fun i _ _ T => ?_, ?_⟩, hr⟩
  · exact PlaneUnit.withUnit_intro
      (fun t i => mem_chiralityFrames_similarity.2 (hdet t i)) trivial
  · obtain ⟨t, ht, hc⟩ := hf i T
    exact ⟨t, ht, (completes_iff r t i).1 (hr ▸ hc)⟩
  · intro i t h
    exact absurd h.1 (by decide)

end Prog

/-- **`SeqSolves` in abstract terms**: a program solves an instance exactly when its rule does. -/
theorem solves_iff_abs (w : SeqWorld) (prog : SeqProgram axesLA w.1) :
    SeqSolves axesLA goalLA partsLA .direct prog w ↔
      SolvesAbs (ruleOf prog w.2.2.data) prog.initLight w := by
  constructor
  · intro h g hg hf h0
    have h' := h rfl
    rw [ite_eq_left events_LA] at h'
    obtain ⟨r, d, hd, rfl⟩ := exists_admitted hg hf h0
    exact h' r d hd
  · intro h hk
    rw [ite_eq_left events_LA]
    intro r d hd
    obtain ⟨h1, h2, h3⟩ := abs_of_admitted hd
    exact h _ h1 h2 h3

/-- **The time bound in abstract terms**: the epochs are the same. -/
theorem timeBd_iff_abs (w : SeqWorld) (prog : SeqProgram axesLA w.1) (B : ℕ) :
    TimeBd w prog B ↔ TimeBdAbs (ruleOf prog w.2.2.data) prog.initLight w B := by
  constructor
  · intro h g hg hf h0 T hT
    obtain ⟨r, d, hd, rfl⟩ := exists_admitted hg hf h0
    exact h r d hd T ((epochs_iff r _ _ _).1 hT)
  · intro h r d hd T hT
    obtain ⟨h1, h2, h3⟩ := abs_of_admitted hd
    exact h _ h1 h2 h3 T ((epochs_iff r _ _ _).2 hT)

/-! ## From a rule to a team-free program -/

/-- An answer of the rule, chosen in the coordinates in which the arguments are given. -/
def RuleProg.pick (A : RuleProg) (C : Obs A.c) (x : P) (l : Fin A.c) : Fin A.c × P :=
  (A.total C x l).some

/-- **The program of a rule**, for every team: the robot reads its view in its own coordinates and
gives an allowed answer. -/
def progOf (A : RuleProg) : SeqProgram axesLA 0 where
  c := A.c
  init := fun _ => false
  initLight := A.off
  compute := fun _ v => (fun _ => false,
    A.pick (show LightView .weak (Fin A.c) 0 from v).othersLights
      (show LightView .weak (Fin A.c) 0 from v).own
      ((show LightView .weak (Fin A.c) 0 from v).ownLight.getD A.off))

/-- **The program of a rule gives only answers that the rule allows**, in every frame. -/
theorem ruleOf_progOf (A : RuleProg) (S : SeqData) (C : Obs A.c) (x : P) (l : Fin A.c) :
    ruleOf (progOf A) S C x l ⊆ A.R C x l := by
  rintro o ⟨F, hF, rfl⟩
  have h : A.pick (mapObs F.toLocal C) (F.toLocal x) l ∈
      A.R (mapObs F.toLocal C) (F.toLocal x) l := (A.total _ _ _).some_mem
  refine (A.equivariant.frame_iff F hF).1 ?_
  rw [Frame.toLocal_toGlobal]
  exact h

/-- The program of a rule is admitted for every team. -/
def progU (A : RuleProg) : Uniform :=
  ⟨progOf A, fun _ => ⟨lightConstraint_both _, by intro S s s' v; rfl⟩⟩

/-- **A rule that solves an instance gives a team-free program that solves it**, with the same
palette. -/
theorem solves_of_rule (A : RuleProg) (w : SeqWorld) (h : SolvesAbs A.R A.off w) :
    SeqSolves axesLA goalLA partsLA .direct (run (progU A).1 w.1) w :=
  (solves_iff_abs w _).2 (h.anti (ruleOf_progOf A w.2.2.data))

/-- The time bound of a rule holds for its program. -/
theorem timeBd_of_rule (A : RuleProg) (w : SeqWorld) {B : ℕ} (h : TimeBdAbs A.R A.off w B) :
    TimeBd w (run (progU A).1 w.1) B :=
  (timeBd_iff_abs w _ B).2 fun g hg hf h0 =>
    h g (fun t => (hg t).mono (ruleOf_progOf A w.2.2.data)) hf h0

/-- **Theorem 17 is a statement about rules**: nothing is lost by working with abstract steps. -/
theorem theorem17_iff_rule : Theorem17 ↔
    ∃ A : SeqData → RuleProg, ∀ w, Feasible w →
      SolvesAbs (A w.2.2.data).R (A w.2.2.data).off w := by
  constructor
  · rintro ⟨A, h⟩
    exact ⟨fun S => ruleProg (A S).1 S, fun w hw => (solves_iff_abs w _).1 (h w hw)⟩
  · rintro ⟨A, h⟩
    exact ⟨fun S => progU (A S), fun w hw => solves_of_rule _ w (h w hw)⟩

/-- **The colour bound is a statement about rules.** -/
theorem theorem17Colours_iff_rule : Theorem17Colours ↔
    ∃ K, ∀ w, Feasible w → ∃ A : RuleProg,
      A.c ≤ max (alpha (startSet w)) (alphaS w.2.2.seq) + muS w.2.2.seq + K ∧
        SolvesAbs A.R A.off w := by
  constructor
  · rintro ⟨K, h⟩
    refine ⟨K, fun w hw => ?_⟩
    obtain ⟨u, hc, hs⟩ := h w hw
    exact ⟨ruleProg u.1 w.2.2.data, hc, (solves_iff_abs w _).1 hs⟩
  · rintro ⟨K, h⟩
    refine ⟨K, fun w hw => ?_⟩
    obtain ⟨A, hc, hs⟩ := h w hw
    exact ⟨progU A, hc, solves_of_rule A w hs⟩

/-- **Fair abstract runs exist** from every start, so `SolvesAbs` is not empty. -/
theorem exists_fair_run (A : RuleProg) (hn : 0 < n) (p : Config n) :
    ∃ g : ℕ → GS n A.c, Run A.R g ∧ Fair g ∧ g 0 = start p A.off := by
  let S : SeqData := ⟨0, Fin.elim0⟩
  obtain ⟨r, d, -, hd, -⟩ := sync_summary hn ((run (progOf A) n).at S)
    (conf₀ (run (progOf A) n) S p)
  obtain ⟨h1, h2, h3⟩ := abs_of_admitted hd
  exact ⟨absRun r, fun t => (h1 t).mono (ruleOf_progOf A S), h2, h3⟩

end

/-- A non-rigid move from `x` towards `x` ends at `x` (hub tasks #6912/#6913; the segment
from `x` to `x` is `{x}`; shared lemma, formerly `Shared/MoveSelf.move_self`). -/
theorem move_self {x y : P} (h : NonRigidMove 1 x x y) : y = x := by
  have hseg := h.1
  rw [segment_same] at hseg
  exact hseg

end MobilityMatters.Survey.PatternSequences.Lights.EventSteps
