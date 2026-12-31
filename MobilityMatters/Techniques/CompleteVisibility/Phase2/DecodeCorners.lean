module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2Contract
public import MobilityMatters.Techniques.CompleteVisibility.Sight
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.Round2.Cross
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.Round2.Inside
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.Round2.Flank
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.Round2.Line
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.Round2.Hidden
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.Round2.ScoutUnique
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.Round2.Assemble

@[expose] public section

/-!
# Phase 2, round 2: the scout view determines the original corners

| Source | Lean | Status |
| --- | --- | --- |
| Sharma et al. (2016), pp. 332, 339–342 (Phase 2 corner recovery) | `dc_corners_decode` | PROVED |
| Sharma et al. (2016), pp. 332, 339–342 (Phase 2 corner recovery) | `phase2_view_corners` | PROVED |

Both are lemmas of the library's Phase 2 construction (hub #1945/#1961), not numbered theorems of
the paper; they use only standard axioms (subtasks #2076–#2082 all done).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

/-! Status (hub task #2073): `phase2_view_corners` is PROVED from `dc_corners_decode`, which is
PROVED from `dc_cross`, `dc_inside`, `dc_flank`, `dc_line`, `dc_hidden`, `dc_scout_unique` and
`dc_assemble` (subtasks #2076–#2082, Phase2/Round2/*.lean). The corner set is an explicit
function of the view (`dcCorners`): the seen colour-`0` positions, together with the hidden
endpoint of the scout's side, found where the line through the two colour-`2` scouts of that side
meets the side line, the unique supporting line through two seen stationary robots that the scout
violates. Equal views therefore give equal corner images. -/

/-- The decoder `dcCorners` returns the local image of the original corners. -/
theorem dc_corners_decode {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (F : Frame) (i : Fin k)
    (hi : D.scout i) :
    dcCorners (viewOf F (D.state 2) i) = F.toLocal '' D.cornerPoints := by
  have hcross := fun m (hm : D.scout m) => dc_cross D m hm
  have hin := fun m m' (hm : D.scout m) (hm' : D.scout m') h => dc_inside D hcross m m' hm hm' h
  obtain ⟨j1, j2, h1, hs1, h2, hs2, hc1, hc2, hne, hz1, hz2, hfl⟩ := dc_flank D hcross hin i hi
  obtain ⟨Q1, Q2, hne', hl, Q3⟩ :=
    dc_line D i (dc_cross D i hi).1 j1 j2 h1 hs1 h2 hs2 hc1 hc2 hne hz1 hz2 hfl
  exact dc_assemble D F i hi ⟨Q1, Q2⟩ ⟨j1, j2, h1, hs1, h2, hs2, hc1, hc2, hne', hl⟩ Q3
    (fun c hc hn => dc_hidden D hcross hin i hi c hc hn)
    (fun j j' hj hj' hc hc' hs hs' => dc_scout_unique D hcross hin i hi j j' hj hj' hc hc' hs hs')

/-- Two scout views in round 2 that coincide carry the same original corners in the local frame. -/
theorem phase2_view_corners {k k' : ℕ} {p : Fin k → P} {p' : Fin k' → P}
    (D : Phase2Layout p) (D' : Phase2Layout p') (F F' : Frame) (i : Fin k) (i' : Fin k')
    (hi : D.scout i) (hi' : D'.scout i')
    (hv : viewOf F (D.state 2) i = viewOf F' (D'.state 2) i') :
    F.toLocal '' D.cornerPoints = F'.toLocal '' D'.cornerPoints := by
  rw [← dc_corners_decode D F i hi, ← dc_corners_decode D' F' i' hi', hv]

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
