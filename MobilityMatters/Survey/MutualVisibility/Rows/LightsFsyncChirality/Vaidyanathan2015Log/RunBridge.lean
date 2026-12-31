module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsFsyncChirality.Vaidyanathan2015Log.Program
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.Boundary
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.Support
public import MobilityMatters.Survey.MutualVisibility.Shared.CornersNonempty

@[expose] public section


/-!
# Run bridge of the 12-colour program

Stub of hub task #1741 (split).  Status: STATED ONLY until proved.

Every admitted run of `Program.prog R` (rules meeting the phase contracts of hub task #1886) from an injective start of at
least three robots never collides, stands still from round 8 on, and is in strictly convex position at round 8
([Sharma2016Complete] Theorem 4 p. 342, FSYNC, 8 rounds), given the two geometric pieces `Inj2Stmt` and
`AnchorSightStmt`.

Proof (hub task #4003).  In an admitted run (FSYNC: every robot active each round; no faults) the
engine's Look is `viewOf` of the coloured configuration (`rb_engine_step`).  Round by round
(`rb_core`): round 0 runs Phase 0 (all colours 0, so no nonzero colour is seen), rounds 1-2 run
Phase 1 (colours 1, then 2/3 decoded by `dec2`); the clocked runs of `R.phase0` and `R.phase1`
are built from the model run, so `R.Good.ph0`, `p1mid`, `p1` give `Spread`, injectivity after
the first Phase-1 round and `OnBoundary`.  Rounds 3-7 follow `Phase2Layout.state 1..5` of the
layout `D` of `phase2_layout`, with the colours `enc1`..`enc4` (decoded back by `decScout`,
`decAlign`, `decAnchor`, `decFinish`); robots of colour 5 and 11 stay as the states require; in
round 7 a parked anchor (colour 0) sees a robot of nonzero colour (`AnchorSightStmt`) and stays.
From round 8 the positions are `state 5` (`phase2_strict`, strictly convex), every robot shows 5,
11 or 0, and a robot of colour 0 sees a corner (colour 5) by convex position, so all stay.
Injectivity: start, `Spread`, `p1mid`, `OnBoundary`, then `Program.state_injective` (`Inj2Stmt`).

| source | Lean name | status |
|---|---|---|
| run bridge of the 12-colour schedule ([Sharma2016Complete] Thm 4 p. 342 phases, as in #1886) | `run_stmt` (`Program.RunStmt`) | PROVED (its hypotheses `R.Good`, `Inj2Stmt`, `AnchorSightStmt` are part of the stated theorem; #4001, #4002 and `Solver.theRules_good` discharge them) |
| one FSYNC round of an admitted run is `Program.step` on `viewOf` | `rb_engine_step`, `rb_engine_init` | PROVED |
| the eight rounds and the stillness after them, on an abstract run | `rb_core` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsFsyncChirality.Vaidyanathan2015Log.RunBridge

open MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Survey.MutualVisibility.Models MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- One FSYNC round of an admitted engine run: the configuration at round `t + 1` is
`Program.step` of the abstract view of the round-`t` frames. Role in the eight-round complete
visibility proof: it lets `rb_core` read the real engine run round by round as one application of
the abstract program, so the round-by-round analysis applies to the actual run. -/
theorem rb_engine_step (R : Program.Rules) {k : ℕ} (w : PlaneInstance k)
    (e : PlaneRun axes_lights_fsync_chirality (((Program.prog R).run k).at w.pattern))
    (hadm : Compose.Admitted (parts_lights_fsync_chirality.readings axes_lights_fsync_chirality
      goal_lights_fsync_chirality) _ rfl w e) (t : ℕ) (i : Fin k) :
    (show P × Fin 12 from (e.conf (t + 1) i).1) =
      (((e.adv t).frames i).toGlobal (Program.step R (viewOf ((e.adv t).frames i)
          (fun j => (show P × Fin 12 from (e.conf t j).1)) i)).1,
        (Program.step R (viewOf ((e.adv t).frames i)
          (fun j => (show P × Fin 12 from (e.conf t j).1)) i)).2) := by
  classical
  have hs : Schedule.IsFSync e.sched := hadm.2.1
  have hf : Common.NoFaults e := hadm.2.2.2
  have hi : i ∈ e.sched t := hs t ▸ Set.mem_univ i
  have h := hf t i
  unfold Common.RelaxedExecution.FollowsStep Common.step at h
  rw [ite_eq_left hi] at h
  exact congrArg Prod.fst h

open MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Survey.MutualVisibility.Models MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- At round 0 an admitted run is in its start configuration: every robot is at its start
position with colour 0. Role in the eight-round proof: it anchors the induction in `rb_core`
(the hypothesis `hx0`), so round 0 can be started from the given injective start. -/
theorem rb_engine_init (R : Program.Rules) {k : ℕ} (w : PlaneInstance k)
    (e : PlaneRun axes_lights_fsync_chirality (((Program.prog R).run k).at w.pattern))
    (hadm : Compose.Admitted (parts_lights_fsync_chirality.readings axes_lights_fsync_chirality
      goal_lights_fsync_chirality) _ rfl w e) (i : Fin k) :
    (show P × Fin 12 from (e.conf 0 i).1) = (w.start i, 0) :=
  congrArg (fun x => (x i).1) hadm.1

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- A robot of colour 0 that sees a nonzero colour stays in place with colour 0. Role in the
eight-round proof: the stillness half after round 8 — every robot of colour 0 sees a corner of
colour 5 by convex position, so all such robots stay. -/
theorem rb_stay0 (R : Program.Rules) (v : CView 12) (h : v.ownLight = some 0)
    (hz : ∃ z ∈ v.othersLights, z.2 ≠ 0) : Program.step R v = (v.own, 0) := by
  unfold Program.step; rw [h]; dsimp only; rw [ite_eq_left rfl, ite_eq_left hz]

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- A robot of colour 0 that sees no nonzero colour runs Phase 0 and moves to colour 1. Role in
the eight-round proof: round 0 — every robot starts at colour 0 with no nonzero colour visible,
so everyone runs `R.ph0` and becomes colour 1. -/
theorem rb_go0 (R : Program.Rules) (v : CView 12) (h : v.ownLight = some 0)
    (hz : ¬ ∃ z ∈ v.othersLights, z.2 ≠ 0) :
    Program.step R v = ((R.ph0 (v.mapColour Program.zero1)).1, 1) := by
  unfold Program.step; rw [h]; dsimp only; rw [ite_eq_left rfl, ite_eq_right hz]

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- A robot whose own light is `l` with `l = 5 ∨ l = 11` stays in place and keeps its colour: `Program.step R v = (v.own, l)`. Here `v : CView 12` is the robot's view and `h : v.ownLight = some l` records its own colour. Role: colours `5` (corner) and `11` (parked scout) are terminal in `Program.step`; used for the stillness half of the eight-round proof. -/
theorem rb_stay (R : Program.Rules) (v : CView 12) (l : Fin 12) (h : v.ownLight = some l)
    (hl : l = 5 ∨ l = 11) : Program.step R v = (v.own, l) := by
  rcases hl with rfl | rfl <;> simp [Program.step, h]

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- A robot whose own light is `1` runs the first Phase 1 rule `R.p1a` on the view with all seen colours recoded by `Program.zero2` (to `Fin 2`), moving to the first component of the result and taking colour `3` when its second component is `1`, and colour `2` otherwise. The hypothesis is `h : v.ownLight = some 1`, so this is the round-1 case of the 12-colour schedule. -/
theorem rb_one (R : Program.Rules) (v : CView 12) (h : v.ownLight = some 1) :
    Program.step R v = ((R.p1a (v.mapColour Program.zero2)).1,
      if (R.p1a (v.mapColour Program.zero2)).2 = 1 then 3 else 2) := by
  simp [Program.step, h]

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- A robot whose own light is `l` with `l = 2 ∨ l = 3` runs the second Phase 1 rule `R.p1b` on the view recoded by `Program.dec2` (colour `3` decodes to `1`, every other colour to `0`), moving to the first component of the result and taking colour `4`. The hypothesis is `h : v.ownLight = some l`; this is the round-2 case of the 12-colour schedule. -/
theorem rb_23 (R : Program.Rules) (v : CView 12) (l : Fin 12) (h : v.ownLight = some l)
    (hl : l = 2 ∨ l = 3) : Program.step R v = ((R.p1b (v.mapColour Program.dec2)).1, 4) := by
  rcases hl with rfl | rfl <;> simp [Program.step, h]

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- A robot whose own light is `4` runs the Phase 2 label rule `R.label` on the view with all seen colours recoded by `Program.zero4` (to `Fin 4`), moving to the first component of the result and taking colour `5` when its second component is `0` (a corner) and colour `6` otherwise (a side robot). The hypothesis is `h : v.ownLight = some 4`, the round-3 case of the 12-colour schedule. -/
theorem rb_four (R : Program.Rules) (v : CView 12) (h : v.ownLight = some 4) :
    Program.step R v = ((R.label (v.mapColour Program.zero4)).1,
      if (R.label (v.mapColour Program.zero4)).2 = 0 then 5 else 6) := by
  simp [Program.step, h]

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- A robot whose own light is `6` runs the Phase 2 scout rule `R.scout` on the view recoded by `Program.decScout` (colour `6` decodes to `1`, every other colour to `0`), moving to the first component of the result and taking colour `10` when its second component is `2` (a scout) and colour `7` otherwise (waiting). The hypothesis is `h : v.ownLight = some 6`, the round-4 case of the 12-colour schedule. -/
theorem rb_six (R : Program.Rules) (v : CView 12) (h : v.ownLight = some 6) :
    Program.step R v = ((R.scout (v.mapColour Program.decScout)).1,
      if (R.scout (v.mapColour Program.decScout)).2 = 2 then 10 else 7) := by
  simp [Program.step, h]

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- A robot whose own light is `l` with `l = 7 ∨ l = 10` runs the Phase 2 align rule `R.align` on the view recoded by `Program.decAlign` (colour `7` decodes to `1`, colour `10` to `2`, every other colour to `0`), moving to the first component of the result and taking colour `11` when its second component is `2` (a parked scout) and colour `8` otherwise (waiting). The hypothesis is `h : v.ownLight = some l`; this is the round-5 case of the 12-colour schedule. -/
theorem rb_7_10 (R : Program.Rules) (v : CView 12) (l : Fin 12) (h : v.ownLight = some l)
    (hl : l = 7 ∨ l = 10) : Program.step R v = ((R.align (v.mapColour Program.decAlign)).1,
      if (R.align (v.mapColour Program.decAlign)).2 = 2 then 11 else 8) := by
  rcases hl with rfl | rfl <;> simp [Program.step, h]

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- A robot whose own light is `8` runs the Phase 2 anchor rule `R.anchor` on the view recoded by `Program.decAnchor` (colour `8` decodes to `1`, colour `11` to `2`, every other colour to `0`), moving to the first component of the result and taking colour `0` when its second component is `3` (a parked anchor) and colour `9` otherwise (waiting). The hypothesis is `h : v.ownLight = some 8`, the round-6 case of the 12-colour schedule. -/
theorem rb_eight (R : Program.Rules) (v : CView 12) (h : v.ownLight = some 8) :
    Program.step R v = ((R.anchor (v.mapColour Program.decAnchor)).1,
      if (R.anchor (v.mapColour Program.decAnchor)).2 = 3 then 0 else 9) := by
  simp [Program.step, h]

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- A robot whose own light is `9` runs the Phase 2 finish rule `R.finish` on the view recoded by `Program.decFinish` (colour `9` decodes to `1`, colour `11` to `2`, colour `0` to `3`, every other colour to `0`), moving to the first component of the result and taking colour `5`. The hypothesis is `h : v.ownLight = some 9`, the round-7 case of the 12-colour schedule. -/
theorem rb_nine (R : Program.Rules) (v : CView 12) (h : v.ownLight = some 9) :
    Program.step R v = ((R.finish (v.mapColour Program.decFinish)).1, 5) := by
  simp [Program.step, h]

open MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- Characterises membership in `(viewOf F x i).othersLights` for a configuration `x : Fin k → P × Fin c` seen from robot `i` in frame `F`: a coloured local position `w` occurs either as the robot's own local position and colour `(F.toLocal (x i).1, (x i).2)`, or as `(F.toLocal (x j).1, (x j).2)` for some `j ≠ i` with `SeesOpaque (fun l => (x l).1) i j`. Used to transfer sight facts between a configuration and the view a robot actually computes from. -/
theorem rb_mem_others {c k : ℕ} (F : Frame) (x : Fin k → P × Fin c) (i : Fin k)
    (w : P × Fin c) :
    w ∈ (viewOf F x i).othersLights ↔
      w = (F.toLocal (x i).1, (x i).2) ∨
        ∃ j, j ≠ i ∧ SeesOpaque (fun l => (x l).1) i j ∧
          (F.toLocal (x j).1, (x j).2) = w := by
  classical
  have hmem : ∀ j, j ∈ sightRobots PlaneVisibility.unlimited.visibility
      (fun c i j => PlaneBody.sight PlaneBody.point c i j)
      (fun l => (x l).1) i ↔ j ≠ i ∧ SeesOpaque (fun l => (x l).1) i j := by
    intro j
    unfold sightRobots visibleRobots
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨-, hne, -⟩, hs⟩
      exact ⟨hne, hs⟩
    · rintro ⟨hne, hs⟩
      exact ⟨⟨Finset.mem_univ _, hne, trivial⟩, hs⟩
  simp only [viewOf]
  rw [Common.Multiplicity.observe_none_mem, Multiset.mem_cons]
  unfold sightColoredRobots
  rw [Multiset.mem_map]
  constructor
  · rintro (h | ⟨j, hj, h⟩)
    · exact Or.inl h
    · obtain ⟨hne, hs⟩ := (hmem j).1 hj
      exact Or.inr ⟨j, hne, hs, h⟩
  · rintro (h | ⟨j, hne, hs, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, (hmem j).2 ⟨hne, hs⟩, h⟩

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- With every robot of colour 0 a robot sees no nonzero colour. -/
theorem rb_all_zero {k : ℕ} (F : Frame) (x : Fin k → P × Fin 12) (i : Fin k)
    (h : ∀ j, (x j).2 = 0) : ¬ ∃ z ∈ (viewOf F x i).othersLights, z.2 ≠ 0 := by
  rintro ⟨z, hz, hne⟩
  rcases (rb_mem_others F x i z).1 hz with rfl | ⟨j, -, -, rfl⟩
  · exact hne (h i)
  · exact hne (h j)

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- A robot that stays: colour 5, 11, or 0 seeing a robot of nonzero colour. -/
theorem rb_stays (R : Program.Rules) {k : ℕ} (F : Frame) (x : Fin k → P × Fin 12) (i : Fin k)
    (h : (x i).2 = 5 ∨ (x i).2 = 11 ∨
      ((x i).2 = 0 ∧ ∃ j, j ≠ i ∧ SeesOpaque (fun l => (x l).1) i j ∧ (x j).2 ≠ 0)) :
    (F.toGlobal (Program.step R (viewOf F x i)).1, (Program.step R (viewOf F x i)).2) = x i := by
  rcases h with h | h | ⟨h0, j, hji, hs, hj⟩
  · rw [rb_stay R _ (x i).2 rfl (Or.inl h)]
    exact Prod.ext (Frame.toGlobal_toLocal F _) rfl
  · rw [rb_stay R _ (x i).2 rfl (Or.inr h)]
    exact Prod.ext (Frame.toGlobal_toLocal F _) rfl
  · have hz : ∃ z ∈ (viewOf F x i).othersLights, z.2 ≠ 0 :=
      ⟨(F.toLocal (x j).1, (x j).2), (rb_mem_others F x i _).2 (Or.inr ⟨j, hji, hs, rfl⟩), hj⟩
    rw [rb_stay0 R _ (by rw [← h0]; rfl) hz]
    exact Prod.ext (Frame.toGlobal_toLocal F _) h0.symm

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- A Phase-2 rule run on the decoded view yields the next prescribed state. -/
theorem rb_run_rule {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {r : ℕ}
    {rule : CView 4 → P × Fin 4} (hreal : Phase2Realizes r rule) (dec : Fin 12 → Fin 4)
    (g : Fin 4 → Fin 12) (y : Fin k → P × Fin 12)
    (hy : (fun j => ((y j).1, dec (y j).2)) = D.state r) (F : Frame) (i : Fin k) :
    (F.toGlobal (rule ((viewOf F y i).mapColour dec)).1,
      g (rule ((viewOf F y i).mapColour dec)).2) = ((D.state (r + 1) i).1, g (D.state (r + 1) i).2) := by
  rw [viewOf_mapColour, hy]
  have h := hreal D F i
  dsimp only at h
  rw [← h]

/-- Colours after the label round. -/
def enc1 (s : Fin 4) : Fin 12 := if s = 0 then 5 else 6
/-- Colours after the scout round. -/
def enc2 (s : Fin 4) : Fin 12 := if s = 0 then 5 else if s = 2 then 10 else 7
/-- Colours after the align round. -/
def enc3 (s : Fin 4) : Fin 12 := if s = 0 then 5 else if s = 2 then 11 else 8
/-- Colours after the anchor round. -/
def enc4 (s : Fin 4) : Fin 12 := if s = 0 then 5 else if s = 2 then 11 else if s = 3 then 0 else 9
/-- Colours after the finish round, read off the state-4 colour. -/
def fin8 (s : Fin 4) : Fin 12 := if s = 0 then 5 else if s = 2 then 11 else if s = 3 then 0 else 5

/-- Decoding check for the label round: for every `s : Fin 4` with `s = 0 ∨ s = 1`, `Program.decScout (enc1 s) = s`. That is, `enc1` sends `0` to `5` and `1` to `6`, and `decScout` sends those colours back to the `Fin 4` state. -/
theorem rb_dec1 : ∀ s : Fin 4, (s = 0 ∨ s = 1) → Program.decScout (enc1 s) = s := by decide
/-- Decoding check for the scout round: for every `s : Fin 4` with `s ≠ 3`, `Program.decAlign (enc2 s) = s`. That is, `enc2` sends `0` to `5`, `2` to `10` and `1` to `7`, and `decAlign` sends those colours back to the `Fin 4` state; state `3` is excluded because `enc2` does not encode it. -/
theorem rb_dec2 : ∀ s : Fin 4, s ≠ 3 → Program.decAlign (enc2 s) = s := by decide
/-- Decoding check for the align round: for every `s : Fin 4` with `s ≠ 3`, `Program.decAnchor (enc3 s) = s`. That is, `enc3` sends `0` to `5`, `2` to `11` and `1` to `8`, and `decAnchor` sends those colours back to the `Fin 4` state; state `3` is excluded because `enc3` does not encode it. -/
theorem rb_dec3 : ∀ s : Fin 4, s ≠ 3 → Program.decAnchor (enc3 s) = s := by decide
theorem rb_dec4 : ∀ s : Fin 4, Program.decFinish (enc4 s) = s := by decide
theorem rb_dec2p : ∀ b : Fin 2, Program.dec2 (if b = 1 then 3 else 2) = b := by decide
theorem rb_enc4_nz : ∀ s : Fin 4, s ≠ 3 → enc4 s ≠ 0 := by decide
theorem rb_enc4_stay : ∀ s : Fin 4, s ≠ 1 → s ≠ 3 → enc4 s = 5 ∨ enc4 s = 11 := by decide
theorem rb_enc4_fin8 : ∀ s : Fin 4, s ≠ 1 → enc4 s = fin8 s := by decide
theorem rb_fin8 : ∀ s : Fin 4, fin8 s = 5 ∨ fin8 s = 11 ∨ (fin8 s = 0 ∧ s = 3) := by decide

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
theorem rb_corner {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {i : Fin k} (hc : i ∈ D.corners) :
    D.state 1 i = (p i, 0) ∧ D.state 2 i = (p i, 0) ∧ D.state 3 i = (p i, 0) ∧
      D.state 4 i = (p i, 0) ∧ (D.state 5 i).1 = p i := by
  classical
  simp [Phase2Layout.state, hc]

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
theorem rb_noncorner {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {i : Fin k} (hc : i ∉ D.corners) :
    (D.state 1 i).2 ≠ 0 ∧ (D.state 2 i).2 ≠ 0 ∧ (D.state 3 i).2 ≠ 0 ∧ (D.state 4 i).2 ≠ 0 := by
  classical
  by_cases hs : D.scout i <;> by_cases ha : D.anchor i <;> simp [Phase2Layout.state, hc, hs, ha]

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
theorem rb_reach {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (i : Fin k) :
    ((D.state 1 i).2 = 0 ∨ (D.state 1 i).2 = 1) ∧ (D.state 2 i).2 ≠ 3 ∧ (D.state 3 i).2 ≠ 3 := by
  classical
  by_cases hc : i ∈ D.corners <;> by_cases hs : D.scout i <;> simp [Phase2Layout.state, hc, hs]

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
theorem rb_34 {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (i : Fin k) :
    ((D.state 3 i).2 = 2 → D.state 4 i = D.state 3 i) ∧
    ((D.state 3 i).2 ≠ 0 → (D.state 3 i).2 ≠ 2 → (D.state 4 i).2 ≠ 0 ∧ (D.state 4 i).2 ≠ 2) ∧
    ((D.state 4 i).2 ≠ 1 → (D.state 5 i).1 = (D.state 4 i).1) ∧
    ((D.state 4 i).2 = 3 → i ∉ D.corners) := by
  classical
  by_cases hc : i ∈ D.corners <;> by_cases hs : D.scout i <;> by_cases ha : D.anchor i <;>
    simp [Phase2Layout.state, hc, hs, ha]

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
theorem rb_zero_corner {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {i : Fin k}
    {r : ℕ} (hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) (h : (D.state r i).2 = 0) : i ∈ D.corners := by
  by_contra hc
  obtain ⟨h1, h2, h3, h4⟩ := rb_noncorner D hc
  rcases hr with rfl | rfl | rfl | rfl
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- Opaque point robots in strictly convex position see each other. -/
theorem rb_convex_sees {k : ℕ} {cfg : Fin k → P} (h : ConvexIndependent ℝ cfg)
    (i j : Fin k) : SeesOpaque cfg i j := by
  intro l hli hlj hseg
  let s : Set (Fin k) := {a | a ≠ l}
  have hi : cfg i ∈ cfg '' s := ⟨i, Ne.symm hli, rfl⟩
  have hj : cfg j ∈ cfg '' s := ⟨j, Ne.symm hlj, rfl⟩
  exact (h s l (segment_subset_convexHull hi hj
    (openSegment_subset_segment ℝ _ _ hseg))) rfl

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- There is a corner: the diameter of the corner points is positive, and `sSup ∅ = 0`. -/
theorem rb_corners_nonempty {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) : D.corners.Nonempty :=
  D.corners_nonempty

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- **The run of the program, read round by round** (abstract form: positions and colours `x`,
frames `F`, one FSYNC round of `Program.step` per time). -/
theorem rb_core (R : Program.Rules) (hR : R.Good) (h2 : Program.Inj2Stmt)
    (h4 : Program.AnchorSightStmt) {k : ℕ} (hk : 3 ≤ k) (s : Fin k → P)
    (hs : Function.Injective s) (x : ℕ → Fin k → P × Fin 12) (F : ℕ → Fin k → Frame)
    (hx0 : ∀ i, x 0 i = (s i, 0))
    (hstep : ∀ t i, x (t + 1) i =
      ((F t i).toGlobal (Program.step R (viewOf (F t i) (x t) i)).1,
        (Program.step R (viewOf (F t i) (x t) i)).2)) :
    (∀ t, Function.Injective (fun i => (x t i).1)) ∧
    (∀ t, 8 ≤ t → ∀ i, (x t i).1 = (x 8 i).1) ∧
    ConvexIndependent ℝ (fun i => (x 8 i).1) := by
  classical
  -- Round 0: Phase 0.
  let y0 : Fin k → P × Fin 1 := fun j => (s j, 0)
  let q1 : Fin k → P := fun j => (F 0 j).toGlobal (R.ph0 (viewOf (F 0 j) y0 j)).1
  have hx1 : ∀ i, x 1 i = (q1 i, 1) := by
    intro i
    have hz := rb_all_zero (F 0 i) (x 0) i (fun j => by rw [hx0 j])
    rw [hstep 0 i, rb_go0 R _ (by show some (x 0 i).2 = some 0; rw [hx0 i]) hz,
      viewOf_mapColour, show x 0 = fun j => (s j, 0) from funext hx0]
    rfl
  let r0 : ClockedRun R.phase0 k :=
    { conf := fun t => match t with
        | 0 => y0
        | _ + 1 => fun j => (q1 j, (R.ph0 (viewOf (F 0 j) y0 j)).2)
      frames := F
      follows := by
        intro t ht j
        have ht' : t = 0 := by change t < 1 at ht; omega
        subst ht'
        rfl }
  have hsp1 : Spread k q1 := hR.ph0 k r0 (fun _ => rfl) ⟨hs, hk⟩
  -- Round 1: Phase 1, first round.
  let y1 : Fin k → P × Fin 2 := fun j => (q1 j, 0)
  let b : Fin k → Fin 2 := fun j => (R.p1a (viewOf (F 1 j) y1 j)).2
  let q2 : Fin k → P := fun j => (F 1 j).toGlobal (R.p1a (viewOf (F 1 j) y1 j)).1
  have hx2 : ∀ i, x 2 i = (q2 i, if b i = 1 then 3 else 2) := by
    intro i
    rw [hstep 1 i, rb_one R _ (by show some (x 1 i).2 = some 1; rw [hx1 i]),
      viewOf_mapColour, show x 1 = fun j => (q1 j, 1) from funext hx1]
    rfl
  -- Round 2: Phase 1, second round.
  let y2 : Fin k → P × Fin 2 := fun j => (q2 j, b j)
  let q3 : Fin k → P := fun j => (F 2 j).toGlobal (R.p1b (viewOf (F 2 j) y2 j)).1
  have hdec2 : (fun j => ((x 2 j).1, Program.dec2 (x 2 j).2)) = y2 := by
    funext j
    rw [hx2 j]
    exact Prod.ext rfl (rb_dec2p (b j))
  have hx3 : ∀ i, x 3 i = (q3 i, 4) := by
    intro i
    have hl : (x 2 i).2 = 2 ∨ (x 2 i).2 = 3 := by
      rw [hx2 i]; dsimp only; split_ifs <;> simp
    rw [hstep 2 i, rb_23 R _ _ rfl hl, viewOf_mapColour, hdec2]
  let y3 : Fin k → P × Fin 2 := fun j => (q3 j, (R.p1b (viewOf (F 2 j) y2 j)).2)
  let r1 : ClockedRun R.phase1 k :=
    { conf := fun t => match t with
        | 0 => y1
        | 1 => y2
        | _ + 2 => y3
      frames := fun t => F (t + 1)
      follows := by
        intro t ht j
        change t < 2 at ht
        match t, ht with
        | 0, _ => rfl
        | 1, _ => rfl }
  have hinj2 : Function.Injective q2 := hR.p1mid k r1 (fun _ => rfl) hsp1
  have hob : OnBoundary k q3 := hR.p1 k r1 (fun _ => rfl) hsp1
  -- Phase 2.
  obtain ⟨D⟩ := phase2_layout q3 hob
  -- Round 3: label.
  have hx4 : ∀ i, x 4 i = ((D.state 1 i).1, enc1 (D.state 1 i).2) := by
    intro i
    have hd : (fun j => ((x 3 j).1, Program.zero4 (x 3 j).2)) = D.state 0 := by
      funext j; rw [hx3 j]; rfl
    rw [hstep 3 i, rb_four R _ (by show some (x 3 i).2 = some 4; rw [hx3 i])]
    exact rb_run_rule D hR.label Program.zero4 enc1 (x 3) hd (F 3 i) i
  -- Round 4: scout.
  have hd1 : (fun j => ((x 4 j).1, Program.decScout (x 4 j).2)) = D.state 1 := by
    funext j; rw [hx4 j]; exact Prod.ext rfl (rb_dec1 _ (rb_reach D j).1)
  have hx5 : ∀ i, x 5 i = ((D.state 2 i).1, enc2 (D.state 2 i).2) := by
    intro i
    rw [hstep 4 i]
    by_cases h0 : (D.state 1 i).2 = 0
    · have hc := rb_zero_corner D (Or.inl rfl) h0
      obtain ⟨e1, e2, -⟩ := rb_corner D hc
      rw [rb_stays R (F 4 i) (x 4) i (Or.inl (by rw [hx4 i, h0]; rfl)), hx4 i, e1, e2]
      rfl
    · have hc : i ∉ D.corners := fun hc => h0 (by rw [(rb_corner D hc).1])
      have hn := (rb_noncorner D hc).2.1
      rw [rb_six R _ (by show some (x 4 i).2 = some 6; rw [hx4 i]; simp [enc1, h0])]
      refine (rb_run_rule D hR.scout Program.decScout (fun s => if s = 2 then 10 else 7)
        (x 4) hd1 (F 4 i) i).trans ?_
      simp [enc2, hn]
  -- Round 5: align.
  have hd2 : (fun j => ((x 5 j).1, Program.decAlign (x 5 j).2)) = D.state 2 := by
    funext j; rw [hx5 j]; exact Prod.ext rfl (rb_dec2 _ (rb_reach D j).2.1)
  have hx6 : ∀ i, x 6 i = ((D.state 3 i).1, enc3 (D.state 3 i).2) := by
    intro i
    rw [hstep 5 i]
    by_cases h0 : (D.state 2 i).2 = 0
    · have hc := rb_zero_corner D (Or.inr (Or.inl rfl)) h0
      obtain ⟨-, e2, e3, -⟩ := rb_corner D hc
      rw [rb_stays R (F 5 i) (x 5) i (Or.inl (by rw [hx5 i, h0]; rfl)), hx5 i, e2, e3]
      rfl
    · have hc : i ∉ D.corners := fun hc => h0 (by rw [(rb_corner D hc).2.1])
      have hn := (rb_noncorner D hc).2.2.1
      have hl : (x 5 i).2 = 7 ∨ (x 5 i).2 = 10 := by
        rw [hx5 i]; simp only [enc2, h0, ite_false]; split_ifs <;> simp
      rw [rb_7_10 R _ _ rfl hl]
      refine (rb_run_rule D hR.align Program.decAlign (fun s => if s = 2 then 11 else 8)
        (x 5) hd2 (F 5 i) i).trans ?_
      simp [enc3, hn]
  -- Round 6: anchor.
  have hd3 : (fun j => ((x 6 j).1, Program.decAnchor (x 6 j).2)) = D.state 3 := by
    funext j; rw [hx6 j]; exact Prod.ext rfl (rb_dec3 _ (rb_reach D j).2.2)
  have hx7 : ∀ i, x 7 i = ((D.state 4 i).1, enc4 (D.state 4 i).2) := by
    intro i
    rw [hstep 6 i]
    obtain ⟨h34a, h34b, -, -⟩ := rb_34 D i
    by_cases h0 : (D.state 3 i).2 = 0
    · have hc := rb_zero_corner D (Or.inr (Or.inr (Or.inl rfl))) h0
      obtain ⟨-, -, e3, e4, -⟩ := rb_corner D hc
      rw [rb_stays R (F 6 i) (x 6) i (Or.inl (by rw [hx6 i, h0]; rfl)), hx6 i, e3, e4]
      rfl
    · by_cases h2' : (D.state 3 i).2 = 2
      · rw [rb_stays R (F 6 i) (x 6) i (Or.inr (Or.inl (by rw [hx6 i, h2']; rfl))), hx6 i,
          h34a h2', h2']
        rfl
      · obtain ⟨n0, n2⟩ := h34b h0 h2'
        rw [rb_eight R _ (by show some (x 6 i).2 = some 8; rw [hx6 i]; simp [enc3, h0, h2'])]
        refine (rb_run_rule D hR.anchor Program.decAnchor (fun s => if s = 3 then 0 else 9)
          (x 6) hd3 (F 6 i) i).trans ?_
        simp [enc4, n0, n2]
  -- Round 7: finish.
  have hd4 : (fun j => ((x 7 j).1, Program.decFinish (x 7 j).2)) = D.state 4 := by
    funext j; rw [hx7 j]; exact Prod.ext rfl (rb_dec4 _)
  have hpos7 : (fun l => (x 7 l).1) = fun l => (D.state 4 l).1 := by
    funext l; rw [hx7 l]
  have hx8 : ∀ i, x 8 i = ((D.state 5 i).1, fin8 (D.state 4 i).2) := by
    intro i
    rw [hstep 7 i]
    obtain ⟨-, -, h45, h43⟩ := rb_34 D i
    by_cases h1 : (D.state 4 i).2 = 1
    · rw [rb_nine R _ (by show some (x 7 i).2 = some 9; rw [hx7 i, h1]; rfl)]
      refine (rb_run_rule D hR.finish Program.decFinish (fun _ => 5)
        (x 7) hd4 (F 7 i) i).trans ?_
      rw [h1]; rfl
    · have hstay : (x 7 i).2 = 5 ∨ (x 7 i).2 = 11 ∨
          ((x 7 i).2 = 0 ∧ ∃ j, j ≠ i ∧ SeesOpaque (fun l => (x 7 l).1) i j ∧ (x 7 j).2 ≠ 0) := by
        rw [hx7 i]
        by_cases h3 : (D.state 4 i).2 = 3
        · obtain ⟨j, hji, hj3, hsee⟩ := h4 D i h3
          refine Or.inr (Or.inr ⟨by rw [h3]; rfl, j, hji, by rw [hpos7]; exact hsee, ?_⟩)
          rw [hx7 j]; exact rb_enc4_nz _ hj3
        · rcases rb_enc4_stay _ h1 h3 with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
      rw [rb_stays R (F 7 i) (x 7) i hstay, hx7 i, h45 h1]
      exact Prod.ext rfl (rb_enc4_fin8 _ h1)
  -- Rounds ≥ 8: every robot stays.
  have hconv : ConvexIndependent ℝ (fun i => (x 8 i).1) := by
    have hf : (fun i => (x 8 i).1) = fun i => (D.state 5 i).1 := by funext i; rw [hx8 i]
    rw [hf]; exact phase2_strict D
  have hall : ∀ u i, x (8 + u) i = x 8 i := by
    intro u
    induction u with
    | zero => intro i; rfl
    | succ u ih =>
      intro i
      have hxu : x (8 + u) = x 8 := funext ih
      rw [show 8 + (u + 1) = (8 + u) + 1 by omega, hstep (8 + u) i, hxu]
      apply rb_stays R (F (8 + u) i) (x 8) i
      rw [hx8 i]
      rcases rb_fin8 (D.state 4 i).2 with h | h | ⟨h0, h3⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ⟨h0, ?_⟩)
        have hci : i ∉ D.corners := (rb_34 D i).2.2.2 h3
        obtain ⟨c, hc⟩ := rb_corners_nonempty D
        refine ⟨c, fun h => hci (h ▸ hc), rb_convex_sees hconv i c, ?_⟩
        rw [hx8 c, (rb_corner D hc).2.2.2.1]
        exact (by decide : fin8 0 ≠ 0)
  refine ⟨?_, ?_, hconv⟩
  · intro t
    match t with
    | 0 =>
      have hf : (fun i => (x 0 i).1) = s := by funext i; rw [hx0 i]
      rw [hf]; exact hs
    | 1 =>
      have hf : (fun i => (x 1 i).1) = q1 := by funext i; rw [hx1 i]
      rw [hf]; exact hsp1.1.1
    | 2 =>
      have hf : (fun i => (x 2 i).1) = q2 := by funext i; rw [hx2 i]
      rw [hf]; exact hinj2
    | 3 =>
      have hf : (fun i => (x 3 i).1) = q3 := by funext i; rw [hx3 i]
      rw [hf]; exact hob.1.1.1
    | 4 =>
      have hf : (fun i => (x 4 i).1) = fun i => (D.state 1 i).1 := by funext i; rw [hx4 i]
      rw [hf]; exact Program.state_injective h2 D 1 le_rfl
    | 5 =>
      have hf : (fun i => (x 5 i).1) = fun i => (D.state 2 i).1 := by funext i; rw [hx5 i]
      rw [hf]; exact Program.state_injective h2 D 2 (by norm_num)
    | 6 =>
      have hf : (fun i => (x 6 i).1) = fun i => (D.state 3 i).1 := by funext i; rw [hx6 i]
      rw [hf]; exact Program.state_injective h2 D 3 (by norm_num)
    | 7 =>
      have hf : (fun i => (x 7 i).1) = fun i => (D.state 4 i).1 := by funext i; rw [hx7 i]
      rw [hf]; exact Program.state_injective h2 D 4 (by norm_num)
    | u + 8 =>
      have hf : (fun i => (x (u + 8) i).1) = fun i => (D.state 5 i).1 := by
        funext i; rw [show u + 8 = 8 + u by omega, hall u i, hx8 i]
      rw [hf]; exact phase2_injective D
  · intro t ht i
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [hall u i]

open MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Survey.MutualVisibility.Models MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- The proof of `Program.RunStmt`. -/
theorem run_stmt_aux (R : Program.Rules) (hR : R.Good) (h2 : Program.Inj2Stmt)
    (h4 : Program.AnchorSightStmt) : Program.RunStmt R := by
  intro k hk w hw e hadm
  exact rb_core R hR h2 h4 hk w.start hw (fun t i => (show P × Fin 12 from (e.conf t i).1))
    (fun t i => (e.adv t).frames i) (rb_engine_init R w e hadm) (rb_engine_step R w e hadm)

/-- **Run bridge** (`Program.RunStmt`): the 12-colour schedule simulates the eight phase rounds of #1886 and then stays. -/
theorem run_stmt (R : Program.Rules) (hR : R.Good) (h2 : Program.Inj2Stmt)
    (h4 : Program.AnchorSightStmt) : Program.RunStmt R :=
  run_stmt_aux R hR h2 h4


end MobilityMatters.Survey.MutualVisibility.LightsFsyncChirality.Vaidyanathan2015Log.RunBridge
