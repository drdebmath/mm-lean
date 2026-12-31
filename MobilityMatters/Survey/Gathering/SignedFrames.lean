module

public import MobilityMatters.Survey.Gathering.Bridge
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Chirality

@[expose] public section

/-!
Migration: concrete model and assumption readings below use the composed parts.
Their public statements are definitionally equal to the former concrete legacy readings.
Existing proof statuses are unchanged.

# Signed frames preserve common chirality

The bridge's frames are scalar signed identity maps.  Their determinant is one,
so every round of the bridge adversary is admitted by the common-chirality axis.
-/

namespace MobilityMatters.Survey.Gathering.Bridge

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Schedule MobilityMatters.Formalization MobilityMatters.Plane
  MobilityMatters.Survey.Gathering.Models MobilityMatters.Variants.Gathering

/-- For a sign `r` (`r * r = 1`) and any point `p`, the similarity of the frame `sframe r hr p` lies
in the frame group of the common-chirality axis: its linear part is `r` times the identity of the
plane, with determinant `r ^ 2 = 1`. Used in `advNM_chirality_frame`, `ByzantineBridge` and
`TwoColourNativeLift`. -/
theorem sframe_chirality (r : ℝ) (hr : r * r = 1) (p : P) :
    (sframe r hr p).similarity ∈ Assumptions.Model.Frames.Chirality.meaning.group.frames := by
  change (sframe r hr p).similarity ∈ MobilityMatters.Common.Plane.chiralityFrames
  rw [Plane.mem_chiralityFrames_similarity]
  change (r • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 1
  rw [Matrix.det_smul]
  simp only [Fintype.card_fin]
  simpa [pow_two] using hr

/-- For signs `s i` (`s i * s i = 1` for every robot) and any configuration `c`, the frame that the
bridge adversary `advNM s hs c` gives to each robot `i` lies in the frame group of the
common-chirality axis. Used in `OneColourAdversary`. -/
theorem advNM_chirality_frame (m : ℕ) (s : Fin (m + 2) → ℝ)
    (hs : ∀ i, s i * s i = 1) (c : NoMultiplicity.Config (m + 2))
    (i : Fin (m + 2)) :
    ((advNM s hs c).frames i).similarity ∈ Assumptions.Model.Frames.Chirality.meaning.group.frames :=
  sframe_chirality (s i) (hs i) (toP (c i))

end MobilityMatters.Survey.Gathering.Bridge
