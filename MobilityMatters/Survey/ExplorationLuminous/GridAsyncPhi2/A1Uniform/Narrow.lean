module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Uniform.Wide
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Uniform.RakeRun
public import MobilityMatters.Survey.ExplorationLuminous.Shared.DupW4FrameRight

@[expose] public section

/-!
# The rake: four robots on grids with a side of exactly four (hub task #3117)

A rule of the hub's own (not the paper's special rules of §4.1, footnote 4) that runs next to a
tower. On a grid with a side four every node lies on the outer ring (a wall at distance one) or on
the inner ring (all four neighbours are nodes). Each ring is followed with the wall on the right,
as in `a1ThinWidth4` (hub task #609): the ring direction `d` is the unit step whose probe (one step
on the outer ring, two on the inner ring) is a node while the probe to its right is not.

The rake is a tower of three robots `O` on the outer ring and one robot `I` on the inner ring:
* a robot of the outer ring moves along `d` if a robot is on `d`; else it stays if a robot is on a
  neighbouring node of the outer ring (it is the front of a split tower); else it moves if a robot
  is on a neighbouring node (`I`), or if its node is a corner; else it stays;
* the robot of the inner ring moves along `d` if a robot is on `d + right d` and no robot is on a
  neighbouring node; else it stays.
Every robot sees a tower in every configuration of the run (four robots on at most three nodes,
the tower of `O` or its larger half within distance two), so `withTowers rakeRule` runs `rakeRule`.

Simulation (hub task #3117, exhaustive over all activation sets, fairness checked on the strongly
connected components that miss a node): from `rakeStart` on the grids 4 × 4, 4 × 5, 4 × 8, 5 × 4,
8 × 4, 4 × 13, 13 × 4 every reachable configuration shows a tower to every robot, the ring
direction is unique, and every fair run visits every node infinitely often.

| Source | Lean name | Status |
| --- | --- | --- |
| Grids with a side four, the hub's rake rule guarded by towers | `A1U.rake_explores` | PROVED (from the global run `A1U.rake_run`, subtask #3121) |
| the robot's round is the global rake step (oriented frames, unique ring direction) | `A1U.rk_move` | PROVED (helper) |
| a global tower within distance two is seen | `A1U.rk_tower` | PROVED (helper) |

Proof: `rk_move` reads every test of `rakeRule` through the robot's oriented frame as the same
test in global coordinates (`gRake`, RakeRun.lean); the ring direction is unique on every node of
a grid with both sides at least four (`rk_cand_unique`), so the frame's choice is the global one.
With a tower in view, `withTowers rakeRule` is `rakeRule` (`rk_tower`), so the global positions of
an execution follow the abstract run of `rake_run`, which gives the towers and the coverage. The
scheduler is the hub model's fair atomic rounds (GR-async), as for `a1Wide`.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

namespace A1U

open MobilityMatters.Common MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo

/-- A robot is on the node at local offset `δ`. -/
def occ (v : HopView (ℤ × ℤ) (Fin 1)) (δ : ℤ × ℤ) : Prop :=
  v.colours δ ≠ 0

/-- The robot's node is on the inner ring: its four neighbours are nodes. -/
def innerV (v : HopView (ℤ × ℤ) (Fin 1)) : Prop :=
  ∀ d : ℤ × ℤ, mNorm d = 1 → d ∈ v.visible

open Classical in
/-- `d` is the ring direction: on the outer ring `d` is a node and its right `qRotInv d` is not;
on the inner ring the same holds two steps away. -/
def ringCand (v : HopView (ℤ × ℤ) (Fin 1)) (d : ℤ × ℤ) : Prop :=
  mNorm d = 1 ∧
    if innerV v then d + d ∈ v.visible ∧ qRotInv d + qRotInv d ∉ v.visible
    else d ∈ v.visible ∧ qRotInv d ∉ v.visible

/-- The neighbouring node `u` is on the outer ring: one of its neighbours is not a node. -/
def onOuter (v : HopView (ℤ × ℤ) (Fin 1)) (u : ℤ × ℤ) : Prop :=
  u ∈ v.visible ∧ ∃ e : ℤ × ℤ, mNorm e = 1 ∧ u + e ∉ v.visible

/-- The robot's node is a corner of the grid. -/
def cornerV (v : HopView (ℤ × ℤ) (Fin 1)) : Prop :=
  ∃ d : ℤ × ℤ, mNorm d = 1 ∧ d ∉ v.visible ∧ qRot d ∉ v.visible

open Classical in
/-- **The rake rule** (see the module docstring). -/
noncomputable def rakeRule : Rule 1 := fun v =>
  (0, if h : ∃ d, ringCand v d then
      if innerV v then
        (if occ v (Classical.choose h + qRotInv (Classical.choose h)) ∧
            ¬ ∃ u : ℤ × ℤ, mNorm u = 1 ∧ occ v u
          then .step (Classical.choose h) else .stay)
      else if occ v (Classical.choose h) then .step (Classical.choose h)
      else if ∃ u : ℤ × ℤ, mNorm u = 1 ∧ occ v u ∧ onOuter v u then .stay
      else if (∃ u : ℤ × ℤ, mNorm u = 1 ∧ occ v u) ∨ cornerV v then .step (Classical.choose h)
      else .stay
    else .stay)

/-- The designated start of the rake: the tower `O` on `(1, 0)`, the robot `I` on `(1, 1)`. -/
def rakeStart (a b : ℕ) (ha : 4 ≤ a) (hb : 4 ≤ b) (i : Fin 4) : Fin a × Fin b :=
  if i = 3 then (⟨1, by omega⟩, ⟨1, by omega⟩) else (⟨1, by omega⟩, ⟨0, by omega⟩)

/-! ## Helpers: the rule read in global coordinates -/

/-- A unit step (`mNorm d = 1`) is one of the four unit vectors `(1, 0)`, `(0, 1)`, `(-1, 0)`,
`(0, -1)` (read off `A1W.mem_dirs4`). It splits the case analyses of `rk_norm_add` and
`rk_cand_unique` into the four directions. -/
theorem rk_units {d : ℤ × ℤ} (hd : mNorm d = 1) :
    d = (1, 0) ∨ d = (0, 1) ∨ d = (-1, 0) ∨ d = (0, -1) := by
  have h := A1W.mem_dirs4.mpr hd
  simpa only [A1W.dirs4, List.mem_cons, List.mem_nil_iff, or_false] using h

/-- The sum of two unit steps `d` and `e` is at distance at most two: `mNorm (d + e) ≤ 2`. So the
probes of the rake rule two steps away (`d + d` on the inner ring, the diagonal `d + qRotInv d`, a
neighbour of a neighbour `u + e`) lie in the view of radius two, where `rk_visible` and `rk_occ`
apply. -/
theorem rk_norm_add {d e : ℤ × ℤ} (hd : mNorm d = 1) (he : mNorm e = 1) : mNorm (d + e) ≤ 2 := by
  rcases rk_units hd with rfl | rfl | rfl | rfl <;> rcases rk_units he with rfl | rfl | rfl | rfl <;>
    decide

/-- The quarter turn to the right `qRotInv` keeps the norm: `mNorm (qRotInv d) = mNorm d`; so the
right of a unit step is a unit step. -/
theorem rk_norm_rinv (d : ℤ × ℤ) : mNorm (qRotInv d) = mNorm d := by
  simp [qRotInv, mNorm, Nat.add_comm]

/-- The quarter turn to the left `qRot` keeps the norm: `mNorm (qRot d) = mNorm d`; so the
corner test `qRot d` of a unit step is a unit step (used by `rk_corner`). -/
theorem rk_norm_rot (d : ℤ × ℤ) : mNorm (qRot d) = mNorm d := by
  simp [qRot, mNorm, Nat.add_comm]

/-- An oriented frame commutes with the quarter turn `qRotInv` to the right;
shared proof `dupW4_frame_right` in `Shared/DupW4FrameRight.lean`. -/
theorem rk_frame_right (f : GFrame) (hf : f.Oriented) (d : ℤ × ℤ) :
    qRotInv (f.fwd d) = f.fwd (qRotInv d) :=
  dupW4_frame_right f hf d

/-- An oriented frame (no mirror) commutes with the quarter turn `qRot`:
`qRot (f.fwd d) = f.fwd (qRot d)`, from `rk_frame_right` applied to `qRot d`. Used by `rk_corner`. -/
theorem rk_frame_rot (f : GFrame) (hf : f.Oriented) (d : ℤ × ℤ) :
    qRot (f.fwd d) = f.fwd (qRot d) := by
  have h := rk_frame_right f hf (qRot d)
  rw [GFrame.qRotInv_qRot] at h
  rw [← h, GFrame.qRot_qRotInv]

/-- The visible offsets of the view of radius two; shared proof `dupW4_visible`
in `Shared/DupW4FrameRight.lean`. -/
theorem rk_visible {a b : ℕ} (adv : Fin 4 → GFrame)
    (c : Fin 4 → (Fin a × Fin b) × Fin 1) (i : Fin 4) (d : ℤ × ℤ) (hd : mNorm d ≤ 2) :
    (adv i).fwd d ∈ (egoView a b 2 adv c i).visible ↔ A1W.inG a b (gAx (c i).1 + d) :=
  dupW4_visible adv c i d hd

/-- For a global offset `d` with `mNorm d ≤ 2`, the robot `i` sees a robot at the local offset
`(adv i).fwd d` (`occ`) iff some robot is on the global node `gAx (c i).1 + d` (`gOcc`). Any frame,
mirrored or not: the colours of the view are counted through the injective `(adv i).fwd`. -/
theorem rk_occ {a b : ℕ} (adv : Fin 4 → GFrame)
    (c : Fin 4 → (Fin a × Fin b) × Fin 1) (i : Fin 4) (d : ℤ × ℤ) (hd : mNorm d ≤ 2) :
    occ (egoView a b 2 adv c i) ((adv i).fwd d) ↔
      gOcc (fun j => gAx (c j).1) (gAx (c i).1 + d) := by
  classical
  simp only [occ, gOcc, egoView, (adv i).fwd_injective.eq_iff, ne_eq, Multiset.map_eq_zero,
    Finset.val_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, not_forall,
    not_not]
  constructor
  · rintro ⟨j, -, hj⟩
    exact ⟨j, by rw [← hj]; abel⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, by rw [hj]; simpa using hd, by rw [hj]; abel⟩

/-- The robot `i` reads its node as on the inner ring (`innerV`: its four local unit steps are
visible) iff its global node is on the inner ring (`gInner a b`). No orientation is needed: the
frame `adv i` maps the four unit steps onto the four unit steps (`GFrame.mNorm_fwd`,
`GFrame.fwd_bwd`). -/
theorem rk_inner {a b : ℕ} (adv : Fin 4 → GFrame)
    (c : Fin 4 → (Fin a × Fin b) × Fin 1) (i : Fin 4) :
    innerV (egoView a b 2 adv c i) ↔ gInner a b (gAx (c i).1) := by
  constructor
  · intro h d hd
    exact (rk_visible adv c i d (by omega)).1 (h _ (by rw [GFrame.mNorm_fwd, hd]))
  · intro h δ hδ
    have he : mNorm ((adv i).bwd δ) = 1 := by rw [← (adv i).mNorm_fwd, (adv i).fwd_bwd, hδ]
    rw [← (adv i).fwd_bwd δ]
    exact (rk_visible adv c i _ (by omega)).2 (h _ he)

/-- Under an oriented frame of the robot `i` (`hf`), the local step `(adv i).fwd d` is a ring
direction of its view (`ringCand`) iff `d` is the ring direction at its global node
(`gRingCand a b (gAx (c i).1) d`). Orientation is needed because the test on the right uses
`qRotInv`, which commutes with the frame only without a mirror (`rk_frame_right`); the inner and
outer cases agree by `rk_inner`, and every probe is within distance two (`rk_norm_add`). -/
theorem rk_ringCand {a b : ℕ} (adv : Fin 4 → GFrame)
    (c : Fin 4 → (Fin a × Fin b) × Fin 1) (i : Fin 4) (hf : (adv i).Oriented) (d : ℤ × ℤ) :
    ringCand (egoView a b 2 adv c i) ((adv i).fwd d) ↔ gRingCand a b (gAx (c i).1) d := by
  unfold ringCand gRingCand
  rw [GFrame.mNorm_fwd]
  by_cases hd : mNorm d = 1
  · have hr : mNorm (qRotInv d) = 1 := by rw [rk_norm_rinv]; exact hd
    have e1 : (adv i).fwd d + (adv i).fwd d = (adv i).fwd (d + d) := ((adv i).fwd_add d d).symm
    have e2 : qRotInv ((adv i).fwd d) + qRotInv ((adv i).fwd d) =
        (adv i).fwd (qRotInv d + qRotInv d) := by
      rw [rk_frame_right _ hf, GFrame.fwd_add]
    have e3 : qRotInv ((adv i).fwd d) = (adv i).fwd (qRotInv d) := rk_frame_right _ hf d
    rw [e1, e2, e3, rk_visible adv c i (d + d) (rk_norm_add hd hd),
      rk_visible adv c i (qRotInv d + qRotInv d) (rk_norm_add hr hr),
      rk_visible adv c i d (by omega), rk_visible adv c i (qRotInv d) (by omega)]
    by_cases hin : gInner a b (gAx (c i).1)
    · have hin' := (rk_inner adv c i).2 hin
      simp only [hin, hin', ↓reduceIte]
    · have hin' : ¬ innerV (egoView a b 2 adv c i) := fun h => hin ((rk_inner adv c i).1 h)
      simp only [hin, hin', ↓reduceIte]
  · simp [hd]

/-- For a unit step `u`, the robot `i` reads the neighbouring node at local offset `(adv i).fwd u`
as on the outer ring (`onOuter`) iff the global node `gAx (c i).1 + u` is on the outer ring
(`gOnOuter a b`). The missing neighbour `u + e` is within distance two (`rk_norm_add`); any frame. -/
theorem rk_onOuter {a b : ℕ} (adv : Fin 4 → GFrame)
    (c : Fin 4 → (Fin a × Fin b) × Fin 1) (i : Fin 4) {u : ℤ × ℤ} (hu : mNorm u = 1) :
    onOuter (egoView a b 2 adv c i) ((adv i).fwd u) ↔ gOnOuter a b (gAx (c i).1 + u) := by
  unfold onOuter gOnOuter
  rw [rk_visible adv c i u (by omega)]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨e, he, hn⟩
    have he' : mNorm ((adv i).bwd e) = 1 := by rw [← (adv i).mNorm_fwd, (adv i).fwd_bwd, he]
    refine ⟨(adv i).bwd e, he', fun h => hn ?_⟩
    have := (rk_visible adv c i (u + (adv i).bwd e) (rk_norm_add hu he')).2
      (by rwa [← add_assoc])
    rwa [GFrame.fwd_add, (adv i).fwd_bwd] at this
  · rintro ⟨e, he, hn⟩
    refine ⟨(adv i).fwd e, by rw [GFrame.mNorm_fwd, he], fun h => hn ?_⟩
    rw [← GFrame.fwd_add] at h
    have := (rk_visible adv c i (u + e) (rk_norm_add hu he)).1 h
    rwa [← add_assoc] at this

/-- Under an oriented frame of the robot `i` (`hf`), the robot reads its node as a corner (`cornerV`)
iff its global node is a corner of the grid (`gCorner a b`). Orientation is needed because the
corner test pairs a unit step `d` with `qRot d` (`rk_frame_rot`). -/
theorem rk_corner {a b : ℕ} (adv : Fin 4 → GFrame)
    (c : Fin 4 → (Fin a × Fin b) × Fin 1) (i : Fin 4) (hf : (adv i).Oriented) :
    cornerV (egoView a b 2 adv c i) ↔ gCorner a b (gAx (c i).1) := by
  unfold cornerV gCorner
  constructor
  · rintro ⟨δ, hδ, h1, h2⟩
    have hd : mNorm ((adv i).bwd δ) = 1 := by rw [← (adv i).mNorm_fwd, (adv i).fwd_bwd, hδ]
    have hr : mNorm (qRot ((adv i).bwd δ)) = 1 := by rw [rk_norm_rot]; exact hd
    refine ⟨(adv i).bwd δ, hd, fun h => h1 ?_, fun h => h2 ?_⟩
    · have := (rk_visible adv c i ((adv i).bwd δ) (by omega)).2 h
      rwa [(adv i).fwd_bwd] at this
    · have := (rk_visible adv c i (qRot ((adv i).bwd δ)) (by omega)).2 h
      rwa [← rk_frame_rot _ hf, (adv i).fwd_bwd] at this
  · rintro ⟨d, hd, h1, h2⟩
    have hr : mNorm (qRot d) = 1 := by rw [rk_norm_rot]; exact hd
    refine ⟨(adv i).fwd d, by rw [GFrame.mNorm_fwd, hd], fun h => h1 ?_, fun h => h2 ?_⟩
    · exact (rk_visible adv c i d (by omega)).1 h
    · rw [rk_frame_rot _ hf] at h
      exact (rk_visible adv c i (qRot d) (by omega)).1 h

/-- The ring direction is unique on every node of a grid with both sides at least four. -/
theorem rk_cand_unique {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) {p d d' : ℤ × ℤ}
    (hp : A1W.inG a b p) (h : gRingCand a b p d) (h' : gRingCand a b p d') : d = d' := by
  obtain ⟨x, y⟩ := p
  have hu := rk_units h.1
  have hu' := rk_units h'.1
  unfold gRingCand at h h'
  by_cases hin : gInner a b (x, y)
  · have h1 := hin (1, 0) (by decide)
    have h2 := hin (-1, 0) (by decide)
    have h3 := hin (0, 1) (by decide)
    have h4 := hin (0, -1) (by decide)
    simp only [hin, ↓reduceIte] at h h'
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hu' with rfl | rfl | rfl | rfl <;>
      simp only [A1W.inG, qRotInv, Prod.mk_add_mk, Prod.mk.injEq] at h h' h1 h2 h3 h4 hp ⊢ <;>
      omega
  · simp only [hin, ↓reduceIte] at h h'
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hu' with rfl | rfl | rfl | rfl <;>
      simp only [A1W.inG, qRotInv, Prod.mk_add_mk, Prod.mk.injEq] at h h' hp ⊢ <;>
      omega

/-- **The robot's move is the global rake step**: under an oriented frame, the move that
`rakeRule` makes the robot `i` take is the displacement `gRake`. -/
theorem rk_move {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b)
    (adv : Fin 4 → GFrame) (c : Fin 4 → (Fin a × Fin b) × Fin 1) (i : Fin 4)
    (hf : (adv i).Oriented) :
    gAx ((egoSystem a b 2 (Fin 1) 4).move adv c i (rakeRule (egoView a b 2 adv c i)).2) =
      gAx (c i).1 + gRake a b (fun j => gAx (c j).1) i := by
  classical
  have hp : A1W.inG a b (gAx (c i).1) := by
    simp only [A1W.inG, gAx]
    have := (c i).1.1.isLt
    have := (c i).1.2.isLt
    omega
  have hstay : gAx ((egoSystem a b 2 (Fin 1) 4).move adv c i RobotAct.stay) =
      gAx (c i).1 + 0 := by
    rw [add_zero]; rfl
  by_cases hg : ∃ d, gRingCand a b (gAx (c i).1) d
  · obtain ⟨D, hDdef⟩ : ∃ D, Classical.choose hg = D := ⟨_, rfl⟩
    have hD : gRingCand a b (gAx (c i).1) D := hDdef ▸ Classical.choose_spec hg
    have hD1 : mNorm D = 1 := hD.1
    have hDr : mNorm (qRotInv D) = 1 := by rw [rk_norm_rinv]; exact hD1
    have hexv : ∃ δ, ringCand (egoView a b 2 adv c i) δ :=
      ⟨(adv i).fwd D, (rk_ringCand adv c i hf D).2 hD⟩
    have hchoose : Classical.choose hexv = (adv i).fwd D := by
      have hs := Classical.choose_spec hexv
      rw [← (adv i).fwd_bwd (Classical.choose hexv)] at hs ⊢
      rw [rk_ringCand adv c i hf] at hs
      rw [rk_cand_unique ha hb hp hs hD]
    have hin : A1W.inG a b (gAx (c i).1 + D) := by
      have h2 := hD.2
      by_cases hI' : gInner a b (gAx (c i).1)
      · exact hI' D hD1
      · simp only [hI', ↓reduceIte] at h2
        exact h2.1
    obtain ⟨q, hq⟩ := A1W.exists_node _ hin
    have hstep : gAx ((egoSystem a b 2 (Fin 1) 4).move adv c i (.step ((adv i).fwd D))) =
        gAx (c i).1 + D := by
      rw [A1W.ego_move_step' (φ := 2) (C := Fin 1) adv c i D q
        (by rw [hq, add_sub_cancel_left]) hD1, hq]
    have hI := rk_inner adv c i
    have hO1 : occ (egoView a b 2 adv c i) ((adv i).fwd D + qRotInv ((adv i).fwd D)) ↔
        gOcc (fun j => gAx (c j).1) (gAx (c i).1 + (D + qRotInv D)) := by
      rw [rk_frame_right _ hf, ← GFrame.fwd_add]
      exact rk_occ adv c i _ (rk_norm_add hD1 hDr)
    have hO2 : occ (egoView a b 2 adv c i) ((adv i).fwd D) ↔
        gOcc (fun j => gAx (c j).1) (gAx (c i).1 + D) := rk_occ adv c i D (by omega)
    have hN : (∃ u : ℤ × ℤ, mNorm u = 1 ∧ occ (egoView a b 2 adv c i) u) ↔
        ∃ u : ℤ × ℤ, mNorm u = 1 ∧ gOcc (fun j => gAx (c j).1) (gAx (c i).1 + u) := by
      constructor
      · rintro ⟨u, hu, ho⟩
        have hu' : mNorm ((adv i).bwd u) = 1 := by
          rw [← (adv i).mNorm_fwd, (adv i).fwd_bwd, hu]
        refine ⟨(adv i).bwd u, hu', ?_⟩
        rw [← rk_occ adv c i ((adv i).bwd u) (by omega), (adv i).fwd_bwd]
        exact ho
      · rintro ⟨u, hu, ho⟩
        exact ⟨(adv i).fwd u, by rw [GFrame.mNorm_fwd, hu], (rk_occ adv c i u (by omega)).2 ho⟩
    have hNO : (∃ u : ℤ × ℤ, mNorm u = 1 ∧ occ (egoView a b 2 adv c i) u ∧
          onOuter (egoView a b 2 adv c i) u) ↔
        ∃ u : ℤ × ℤ, mNorm u = 1 ∧ gOcc (fun j => gAx (c j).1) (gAx (c i).1 + u) ∧
          gOnOuter a b (gAx (c i).1 + u) := by
      constructor
      · rintro ⟨u, hu, ho, hon⟩
        have hu' : mNorm ((adv i).bwd u) = 1 := by
          rw [← (adv i).mNorm_fwd, (adv i).fwd_bwd, hu]
        refine ⟨(adv i).bwd u, hu', ?_, ?_⟩
        · rw [← rk_occ adv c i ((adv i).bwd u) (by omega), (adv i).fwd_bwd]
          exact ho
        · rw [← rk_onOuter adv c i hu', (adv i).fwd_bwd]
          exact hon
      · rintro ⟨u, hu, ho, hon⟩
        exact ⟨(adv i).fwd u, by rw [GFrame.mNorm_fwd, hu], (rk_occ adv c i u (by omega)).2 ho,
          (rk_onOuter adv c i hu).2 hon⟩
    have hC := rk_corner adv c i hf
    simp only [rakeRule, gRake, dite_eq_left_of_eq_true (eq_true hexv), dite_eq_left_of_eq_true (eq_true hg), hchoose, hDdef, hI, hO1, hN, hO2,
      hNO, hC]
    split_ifs <;> first | exact hstep | exact hstay
  · have hexv : ¬ ∃ δ, ringCand (egoView a b 2 adv c i) δ := by
      rintro ⟨δ, hδ⟩
      apply hg
      refine ⟨(adv i).bwd δ, ?_⟩
      rw [← rk_ringCand adv c i hf, (adv i).fwd_bwd]
      exact hδ
    simp only [rakeRule, gRake, dite_eq_right_of_eq_false (eq_false hexv), dite_eq_right_of_eq_false (eq_false hg)]
    exact hstay

/-- A tower within distance two in global coordinates is a tower of the view. -/
theorem rk_tower {a b : ℕ} (adv : Fin 4 → GFrame)
    (c : Fin 4 → (Fin a × Fin b) × Fin 1) (i : Fin 4)
    (h : gTowerAt (fun j => gAx (c j).1) i) : towerSeen (egoView a b 2 adv c i) := by
  classical
  obtain ⟨j, k, hjk, hpos, hd⟩ := h
  have hpos' : gAx (c k).1 = gAx (c j).1 := hpos.symm
  have hd' : mNorm (gAx (c j).1 - gAx (c i).1) ≤ 2 := hd
  refine ⟨(adv i).fwd (gAx (c j).1 - gAx (c i).1), ?_⟩
  simp only [egoView, Multiset.card_map, Finset.card_val]
  apply Nat.succ_le_of_lt
  refine Finset.one_lt_card.2 ⟨j, ?_, k, ?_, hjk⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    exact hd'
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpos', and_true]
    exact hd'

/-- **The tower-guarded rake explores every grid with a side four** (and the other side at least
four) from `rakeStart`, under every fair atomic scheduler and every choice of oriented frames. -/
theorem rake_explores (a b : ℕ) (ha : 4 ≤ a) (hb : 4 ≤ b) (h4 : a = 4 ∨ b = 4) :
    Explores (fun _ => 0) 0 (rakeStart a b ha hb) (withTowers rakeRule) := by
  classical
  intro e h0 hfair hor v T
  have hstepX : ∀ t, (∀ i, gTowerAt (fun j => gAx (e.conf t j).1.1) i) →
      (fun j => gAx (e.conf (t + 1) j).1.1) = fun i => if i ∈ e.sched t then
        gAx (e.conf t i).1.1 + gRake a b (fun j => gAx (e.conf t j).1.1) i
        else gAx (e.conf t i).1.1 := by
    intro t htw
    funext i
    rw [e.step_eq t]
    by_cases hi : i ∈ e.sched t
    · simp only [hi, ↓reduceIte]
      rw [step_active_position _ _ _ _ _ hi]
      have hw : withTowers rakeRule (egoView a b 2 (e.adv t) (fun j => (e.conf t j).1) i) =
          rakeRule (egoView a b 2 (e.adv t) (fun j => (e.conf t j).1) i) := by
        simp only [withTowers, rk_tower (e.adv t) (fun j => (e.conf t j).1) i (htw i),
          ↓reduceIte]
      have hm := rk_move ha hb (e.adv t) (fun j => (e.conf t j).1) i (hor t i)
      rw [← hw] at hm
      exact hm
    · simp only [step, hi, ↓reduceIte]
  have h0X : (fun j => gAx (e.conf 0 j).1.1) =
      fun i => if i = 3 then ((1 : ℤ), (1 : ℤ)) else ((1 : ℤ), (0 : ℤ)) := by
    funext i
    rw [h0]
    by_cases h3 : i = 3 <;> simp [rakeStart, gAx, h3]
  obtain ⟨-, hcov⟩ := rake_run a b ha hb h4 (fun t j => gAx (e.conf t j).1.1) e.sched hfair
    h0X hstepX
  have hvG : A1W.inG a b (gAx v) := by
    simp only [A1W.inG, gAx]
    have := v.1.isLt
    have := v.2.isLt
    omega
  obtain ⟨t, ht, i, hi⟩ := hcov _ hvG T
  have hi' : gAx (e.conf t i).1.1 = gAx v := hi
  exact ⟨t, ht, i, gAx_injective a b hi'⟩

end A1U

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
