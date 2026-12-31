module

public import MobilityMatters.Variants.Gathering.TwoColourSnapshot

@[expose] public section

/-!
# The native two-colour view implements source local-unawareness

The native full-light engine reports all coloured positions. The program's
`observedPairs` erases other lights at its own position, retaining its own
colour, as in the local-unaware convention of Terai2023Gathering, Section 2
and footnote 4 (PDF pp. 7, 9). The erasure uses only anonymous local data.

The endpoint identifies the native rule with the global analytical rule in
the observer's own local coordinates. It makes no claim that arbitrary
classical choices of ordered LDS endpoints commute with frame changes.
Singleton-A phases have a unique destination and do not need that stronger,
generally false, endpoint-ordering identity.
-/

namespace MobilityMatters.Survey.Gathering.TwoColourNativeSnapshot

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Variants.Gathering.TwoColourProgram

variable {n : ℕ}

/-- Analytical configuration represented in one observer's frame. This is
proof data, not information passed to the anonymous program. -/
noncomputable def localConfig (F : Frame) (cfg : Variants.Gathering.TwoColourProgram.Config n) : Variants.Gathering.TwoColourProgram.Config n :=
  fun j => (F.toLocal (cfg j).1, (cfg j).2)

/-- Actual anonymous view used by the native two-colour program. The look
operation does not depend on the chosen non-rigid minimum distance. -/
noncomputable def actualView (adv : PlaneAdv n) (cfg : Variants.Gathering.TwoColourProgram.Config n)
    (i : Fin n) : LightView2 n :=
  planeSnapshot.view .both
    ((planeLightSystem n .none .unlimited (.nonRigid 1) .both 2).look adv cfg i)

@[simp] theorem actual_ownLight (adv : PlaneAdv n) (cfg : Variants.Gathering.TwoColourProgram.Config n)
    (i : Fin n) : (actualView adv cfg i).ownLight = some (cfg i).2 := rfl

@[simp] theorem actual_own (adv : PlaneAdv n) (cfg : Variants.Gathering.TwoColourProgram.Config n)
    (i : Fin n) : (actualView adv cfg i).own = (adv.frames i).toLocal (cfg i).1 := rfl

/-- The engine's raw full-light support contains every coloured position,
including coincident robots. The source erasure is applied after this look. -/
theorem actual_lights (adv : PlaneAdv n) (cfg : Variants.Gathering.TwoColourProgram.Config n) (i : Fin n) :
    (actualView adv cfg i).othersLights =
      Finset.univ.image (localConfig (adv.frames i) cfg) := by
  ext q
  change q ∈ Multiplicity.observe .none _ ↔ _
  rw [Multiplicity.observe_none_mem]
  simp only [Multiset.mem_cons, visibleColoredRobots, Multiset.mem_map,
    Finset.mem_val, visibleRobots, Finset.mem_filter, Finset.mem_univ,
    Visibility.Sees, SeesUnlimited, and_true, true_and, Finset.mem_image]
  constructor
  · rintro (h | ⟨j, hj, h⟩)
    · exact ⟨i, h.symm⟩
    · exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    by_cases hj : j = i
    · subst j
      exact Or.inl h.symm
    · exact Or.inr ⟨j, hj, h⟩

/-- Uncoloured positions are the complete local support; colour erasure does
not remove the observer's position or any distinct occupied position. -/
theorem actual_seen (adv : PlaneAdv n) (cfg : Variants.Gathering.TwoColourProgram.Config n) (i : Fin n) :
    (actualView adv cfg i).seen =
      Finset.univ.image (fun j => (localConfig (adv.frames i) cfg j).1) := by
  ext p
  change p ∈ Multiplicity.observe .none _ ↔ _
  rw [Multiplicity.observe_none_mem]
  simp only [visiblePositions, Multiset.mem_cons, Multiset.mem_map,
    Finset.mem_val, visibleRobots, Finset.mem_filter, Finset.mem_univ,
    Visibility.Sees, SeesUnlimited, and_true, true_and, Finset.mem_image]
  constructor
  · rintro (h | ⟨j, hj, h⟩)
    · exact ⟨i, h.symm⟩
    · exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    by_cases hj : j = i
    · subst j
      exact Or.inl h.symm
    · exact Or.inr ⟨j, hj, h⟩

/-- The local program's erased view is exactly the source snapshot of the
configuration in the observer's local coordinates. -/
theorem observedPairs_actual (adv : PlaneAdv n) (cfg : Variants.Gathering.TwoColourProgram.Config n) (i : Fin n) :
    observedPairs (actualView adv cfg i) =
      globalObservedPairs (localConfig (adv.frames i) cfg) i := by
  unfold observedPairs globalObservedPairs
  rw [actual_lights]
  rfl

/-- For each colour `c`, the points of colour `c` that the program extracts from the view
`actualView adv cfg i` are the source snapshot support of colour `c` for robot `i`, computed on the
configuration in its own frame. Used in `pointsOf_actual_image` and `fullLightRule_actual`. -/
theorem pointsOf_actual (adv : PlaneAdv n) (cfg : Variants.Gathering.TwoColourProgram.Config n) (i : Fin n) (c : Fin 2) :
    pointsOf (actualView adv cfg i) c =
      snapshotSupport (localConfig (adv.frames i) cfg) i c := by
  unfold pointsOf snapshotSupport
  rw [observedPairs_actual]

/-- Global colour supports transform pointwise into each observer's frame. -/
theorem support_localConfig (F : Frame) (cfg : Variants.Gathering.TwoColourProgram.Config n) (c : Fin 2) :
    support (localConfig F cfg) c = (support cfg c).image F.toLocal := by
  simp only [support, localConfig, Finset.image_image, Function.comp_def]
  congr 1

private theorem toLocal_injective (F : Frame) : Function.Injective F.toLocal := by
  intro x y h
  have hg := congrArg F.toGlobal h
  simpa only [Frame.toGlobal_toLocal] using hg

/-- Source local-unaware erasure commutes with a change of the observer's
frame, including mixed-colour towers at its own position. -/
theorem snapshotSupport_localConfig (F : Frame) (cfg : Variants.Gathering.TwoColourProgram.Config n) (i : Fin n) (c : Fin 2) :
    snapshotSupport (localConfig F cfg) i c =
      (snapshotSupport cfg i c).image F.toLocal := by
  ext y
  rw [mem_snapshotSupport_iff]
  simp only [localConfig]
  constructor
  · rintro (⟨hc, hy⟩ | ⟨hne, hy⟩)
    · refine Finset.mem_image.mpr ⟨(cfg i).1, ?_, hy.symm⟩
      exact (mem_snapshotSupport_iff cfg i c _).mpr (Or.inl ⟨hc, rfl⟩)
    · rw [support_localConfig] at hy
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
      refine Finset.mem_image.mpr ⟨x, ?_, hxy⟩
      apply (mem_snapshotSupport_iff cfg i c x).mpr
      refine Or.inr ⟨?_, hx⟩
      intro he
      exact hne (by rw [← hxy, he])
  · intro hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
    rcases (mem_snapshotSupport_iff cfg i c x).mp hx with ⟨hc, hx⟩ | ⟨hne, hx⟩
    · exact Or.inl ⟨hc, by rw [← hxy, hx]⟩
    · refine Or.inr ⟨?_, ?_⟩
      · intro he
        apply hne
        exact toLocal_injective F (hxy.trans he)
      · rw [support_localConfig]
        exact Finset.mem_image.mpr ⟨x, hx, hxy⟩

/-- For each colour `c`, the points of colour `c` that the program extracts from the view
`actualView adv cfg i` are the image, under the frame map `(adv.frames i).toLocal`, of the snapshot
support of colour `c` for robot `i` in the global configuration `cfg`. -/
theorem pointsOf_actual_image (adv : PlaneAdv n) (cfg : Variants.Gathering.TwoColourProgram.Config n)
    (i : Fin n) (c : Fin 2) :
    pointsOf (actualView adv cfg i) c =
      (snapshotSupport cfg i c).image (adv.frames i).toLocal := by
  rw [pointsOf_actual, snapshotSupport_localConfig]

/-- Exact rule transport to the observer's local configuration. No assumed
frame-covariance certificate or choice of global LDS ordering is supplied. -/
theorem fullLightRule_actual (adv : PlaneAdv n) (cfg : Variants.Gathering.TwoColourProgram.Config n) (i : Fin n) :
    fullLightRule (actualView adv cfg i) =
      globalRule (localConfig (adv.frames i) cfg) i := by
  simp only [fullLightRule, globalRule, actual_own, actual_ownLight,
    Option.getD_some, actual_seen, pointsOf_actual, localConfig]

end MobilityMatters.Survey.Gathering.TwoColourNativeSnapshot
