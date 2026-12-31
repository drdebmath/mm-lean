module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2Contract
public import MobilityMatters.Techniques.CompleteVisibility.Sight
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.DecodeCorners
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.DecodeEnds
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.Align

@[expose] public section

/-!
# Phase 2 of complete visibility: recover the original corners from a scout view

| Source | Lean | Status |
| --- | --- | --- |
| Sharma et al. (2016), pp. 332, 339–342 | `phase2_decode` | PROVED (parabolic construction; from `phase2_view_corners`, `phase2_view_ends`, #2073, #2074) |
| Sharma et al. (2016), pp. 339–340 | `phase2_align` | PROVED (parabolic construction; from `phase2_align_of_decode`, #2075) |

The decoder is defined by choice: a view is answered by the corners and endpoints of any
layout, frame and scout producing it. The two subtask lemmas say that this answer does not
depend on the choice.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

/-- The answers a scout view `v` can carry: the local corners and endpoints of some layout,
frame and scout producing `v`. -/
def Phase2Answer (v : CView 4) (a : Set P × Set P) : Prop :=
  ∃ (k : ℕ) (p : Fin k → P) (D : Phase2Layout p) (F : Frame) (i : Fin k),
    D.scout i ∧ viewOf F (D.state 2) i = v ∧
      a = (F.toLocal '' D.cornerPoints,
        {F.toLocal (p (D.sideEdge i).a), F.toLocal (p (D.sideEdge i).b)})

open Classical in
/-- The round-2 scout decoder: any answer the view can carry (all agree, by
`phase2_view_corners` and `phase2_view_ends`). -/
noncomputable def phase2Decode (v : CView 4) : Set P × Set P :=
  if h : ∃ a, Phase2Answer v a then h.choose else (∅, ∅)

/-- Existence of a round-2 scout decoder: there is a function `decode` from scout views to (local corners, local side endpoints) satisfying `Phase2Decodes`, i.e. on every scout view of every `Phase2Layout` and frame it returns the layout's corners and side endpoints in that frame. The witness is `phase2Decode`; well-definedness follows from `phase2_view_corners` and `phase2_view_ends`. -/
theorem phase2_decode : ∃ decode, Phase2Decodes decode := by
  refine ⟨phase2Decode, fun {k p} D F i hi => ?_⟩
  have hex : ∃ a, Phase2Answer (viewOf F (D.state 2) i) a := ⟨_, ⟨k, p, D, F, i, hi, rfl, rfl⟩⟩
  unfold phase2Decode
  simp only [hex, dite_true]
  obtain ⟨k', p', D', F', i', hi', hv, ha⟩ := hex.choose_spec
  rw [ha, phase2_view_corners D' D F' F i' i hi' hi hv,
    phase2_view_ends D' D F' F i' i hi' hi hv]

/-- Any decoder satisfying `Phase2Decodes` yields a round-2 rule realizing the phase-2 alignment: for `decode` with `h : Phase2Decodes decode`, there is a `rule` with `Phase2Realizes 2 rule`. This is `phase2_align_of_decode` applied to `decode` and `h`. -/
theorem phase2_align (decode : CView 4 → Set P × Set P) (h : Phase2Decodes decode) :
    ∃ rule, Phase2Realizes 2 rule :=
  phase2_align_of_decode decode h

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
