module

public import MobilityMatters.Assemble.Plane.FatEventAbs

@[expose] public section

/-!
# [Bose2020Fat] Algorithm 1: the ten colours, the dispatcher, Phase 1 and the phase boundaries

Piece of hub task 2991 ([Bose2020Fat] Thm 1, sufficiency, on the fat abstraction
`Assemble/Plane/FatEventAbs`); split by lane 1 on 7 Dec 2026.  Everything here is defined or proved;
the phase pieces (`PhaseOneUnique`, `PhaseOneTwo`, `PhaseOneMany`, `PhaseTwo`, `StageTwo`) state
their contracts over these definitions.  Coordinates: coordinate `1` is the agreed axis (the paper's
`X`-axis: *left* is smaller), coordinate `0` is the paper's vertical (`Y`) direction, whose sign the
frames do not fix.  The paper's unit is the diameter of a robot, so one paper unit is `2` here:
the paper's `(n+3)/2` units are `gapD F = n + 3`, its `2` units are `4`.

| Source | Lean declarations | Status |
| --- | --- | --- |
| Bose2020Fat §3 p.4, ten colours (off, terminal, interior, failed, symmetry, ready, move, switch off, leader, done) | `off` .. `done` | DEFINED |
| Bose2020Fat Algorithm 1 p.4 | `stageTwoRoute`, `phaseTwoRoute`, `dispatch`, `runRule`, `program` | DEFINED (Phase 2 and Stage 2 are the parameters `p2`, `s2`; a robot that holds or sees `leader`/`done` runs Stage 2) |
| Bose2020Fat Algorithm 2 p.5 (Phase 1) | `phaseOne` | DEFINED |
| Bose2020Fat Thm 3 proof p.11 (BecomeLeader of a unique leftmost robot) | `becomeLeaderOne` | DEFINED (adapted: the vertical direction is chosen from the view, not from the local frame, because frames are re-chosen at every Look) |
| Bose2020Fat §3.1 p.4 and App. A p.11 (leader configuration) | `LeaderConfig`, `LeaderBoundary` | DEFINED |
| Bose2020Fat Thms 4, 5 pp.11-13 (end of Phase 1) | `TwoTerminalConfig`, `TwoBoundary` | DEFINED |
| Bose2020Fat Thm 1 class | `MirrorPaired`, `mirrorPairedStart_iff` | DEFINED |
| run shift | `isRun_shift`, `oneAxisUnit_shift`, `safeUpTo_append` | PROVED |
-/

namespace MobilityMatters.Survey.PatternFormation.BoseFat

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs MobilityMatters.Assemble.Plane.FatEventAbs
open Classical

noncomputable section

/-- The `off` colour: index `0` of `Fin 10`. It is the initial light and the light a robot keeps or returns to when it is not in a Phase 1 or Phase 2 role. -/
abbrev off : Fin 10 := 0
/-- The `terminal` colour: index `1` of `Fin 10`. In Phase 1 it marks a robot that is terminal in its batch (see `isTerminal`); two `terminal` robots form the first batch at the end of Phase 1. -/
abbrev terminal : Fin 10 := 1
/-- The `interior` colour: index `2` of `Fin 10`. In Phase 1 it marks a first-batch robot that is not terminal in its batch (see `isTerminal`). -/
abbrev interior : Fin 10 := 2
/-- The `failed` colour: index `3` of `Fin 10`. One of the Phase 2 colours (see `phaseTwoColour`): a robot holding or seeing it satisfies `phaseTwoRoute` (Phase 2, unless `stageTwoRoute` also holds). -/
abbrev failed : Fin 10 := 3
/-- The `symmetry` colour: index `4` of `Fin 10`. One of the Phase 2 colours (see `phaseTwoColour`): a robot holding or seeing it satisfies `phaseTwoRoute` (Phase 2, unless `stageTwoRoute` also holds). -/
abbrev symmetry : Fin 10 := 4
/-- The `ready` colour: index `5` of `Fin 10`. One of the Phase 2 colours (see `phaseTwoColour`): a robot holding or seeing it satisfies `phaseTwoRoute` (Phase 2, unless `stageTwoRoute` also holds). -/
abbrev ready : Fin 10 := 5
/-- The `move` colour: index `6` of `Fin 10`. One of the Phase 2 colours (see `phaseTwoColour`): a robot holding or seeing it satisfies `phaseTwoRoute` (Phase 2, unless `stageTwoRoute` also holds). -/
abbrev move : Fin 10 := 6
/-- The `switchOff` colour: index `7` of `Fin 10`. One of the Phase 2 colours (see `phaseTwoColour`): a robot holding or seeing it satisfies `phaseTwoRoute` (Phase 2, unless `stageTwoRoute` also holds). -/
abbrev switchOff : Fin 10 := 7
/-- The `leader` colour: index `8` of `Fin 10`. It marks the unique leader robot (see `LeaderConfig`); a robot holding or seeing it satisfies `stageTwoRoute` and is routed to Stage 2. -/
abbrev leader : Fin 10 := 8
/-- The `done` colour: index `9` of `Fin 10`. A robot holding or seeing it satisfies `stageTwoRoute` and is routed to Stage 2. -/
abbrev done : Fin 10 := 9

/-- A robot view for `n` robots in the ten-colour protocol: a `LightView` whose light type is `Fin 10`. The own light is read by `light`, and the other robots in sight by `lights`. -/
abbrev FView (n : ℕ) := LightView .none (Fin 10) n
/-- A rule for `n` robots in the ten-colour protocol: from a view `v : FView n` it returns the new light (a `Fin 10`) and the target point (a `P`) for that robot. -/
abbrev Rule (n : ℕ) := FView n → Fin 10 × P
abbrev PatternRule := Multiset P → Rule 0

/-- The point with vertical coordinate `y` (coordinate `0`) and horizontal coordinate `x`
(coordinate `1`, the agreed axis). -/
def pt2 (y x : ℝ) : P := !₂[y, x]

/-- The paper's `(n+3)/2` units: `n + 3` here. -/
def gapD (F : Multiset P) : ℝ := (F.card : ℝ) + 3

/-- The robot's own light. -/
def light {n : ℕ} (v : FView n) : Fin 10 := v.ownLight.getD off

def stay {n : ℕ} (v : FView n) : Fin 10 × P := (light v, v.own)

/-- The other robots in sight, with their lights. -/
def lights {n : ℕ} (v : FView n) : Finset (P × Fin 10) :=
  (show Finset (P × Fin 10) from v.othersLights).filter fun q => q.1 ≠ v.own

/-- All robots in sight, the robot itself included. -/
def allLights {n : ℕ} (v : FView n) : Finset (P × Fin 10) :=
  insert (v.own, light v) (lights v)

def sees {n : ℕ} (v : FView n) (c : Fin 10) : Prop := ∃ q ∈ lights v, q.2 = c

/-! ## Phase 1 (Algorithm 2) -/

def firstBatch {n : ℕ} (v : FView n) : Prop := ∀ q ∈ lights v, v.own 1 ≤ q.1 1

def aloneInBatch {n : ℕ} (v : FView n) : Prop := ∀ q ∈ lights v, q.1 1 ≠ v.own 1

/-- Terminal in its batch (no robot of its vertical line on one side). -/
def isTerminal {n : ℕ} (v : FView n) : Prop :=
  (∀ q ∈ lights v, q.1 1 = v.own 1 → q.1 0 < v.own 0) ∨
    (∀ q ∈ lights v, q.1 1 = v.own 1 → v.own 0 < q.1 0)

def onLineWith {n : ℕ} (v : FView n) (c : Fin 10) : Prop :=
  ∃ q ∈ lights v, q.1 1 = v.own 1 ∧ q.2 = c

def leftOf {n : ℕ} (v : FView n) : Finset (P × Fin 10) :=
  (lights v).filter fun q => q.1 1 < v.own 1

def rightOf {n : ℕ} (v : FView n) : Finset (P × Fin 10) :=
  (lights v).filter fun q => v.own 1 < q.1 1

/-- The horizontal distance to the leftmost robot in sight on the right (`dflt` if none). -/
def gapRight {n : ℕ} (v : FView n) (dflt : ℝ) : ℝ :=
  if h : (rightOf v).Nonempty then (rightOf v).inf' h (fun q => q.1 1) - v.own 1 else dflt

/-- The horizontal distance to the nearest robot with light `terminal` on the left. -/
def gapLeftTerminal {n : ℕ} (v : FView n) : ℝ :=
  let T := (leftOf v).filter fun q => q.2 = terminal
  if h : T.Nonempty then v.own 1 - T.sup' h (fun q => q.1 1) else 0

/-- The point `d` to the left. -/
def leftBy {n : ℕ} (v : FView n) (d : ℝ) : P := pt2 (v.own 0) (v.own 1 - d)

def topY {n : ℕ} (v : FView n) : ℝ :=
  if h : (lights v).Nonempty then (lights v).sup' h (fun q => q.1 0) else v.own 0

def bottomY {n : ℕ} (v : FView n) : ℝ :=
  if h : (lights v).Nonempty then (lights v).inf' h (fun q => q.1 0) else v.own 0

def minX {n : ℕ} (v : FView n) : ℝ :=
  if h : (lights v).Nonempty then (lights v).inf' h (fun q => q.1 1) else v.own 1

def meanY {n : ℕ} (v : FView n) : ℝ :=
  (∑ q ∈ lights v, q.1 0) / ((lights v).card : ℝ)

/-- **BecomeLeader of a unique leftmost robot** ([Bose2020Fat] Thm 3 proof, p.11): turn
`leader` once every robot in sight is at vertical distance at least `4` (two paper units) on one
side; otherwise move vertically past all robots in sight (to the free side; when both sides are
free, away from the robots, by the mean of their heights; on a tie, local *down*), and when
both vertical directions are obstructed first move left until they are free. -/
def becomeLeaderOne {n : ℕ} (v : FView n) : Fin 10 × P :=
  let L := lights v
  if (∀ q ∈ L, v.own 0 + 4 ≤ q.1 0) ∨ (∀ q ∈ L, q.1 0 + 4 ≤ v.own 0) then (leader, v.own)
  else
    let up : Fin 10 × P := (off, pt2 (topY v + 4) (v.own 1))
    let down : Fin 10 × P := (off, pt2 (bottomY v - 4) (v.own 1))
    let freeUp := ∀ q ∈ L, v.own 0 < q.1 0 → v.own 1 + 2 ≤ q.1 1
    let freeDown := ∀ q ∈ L, q.1 0 < v.own 0 → v.own 1 + 2 ≤ q.1 1
    if freeUp ∧ freeDown then
      if ∀ q ∈ L, q.1 0 < v.own 0 then up
      else if ∀ q ∈ L, v.own 0 < q.1 0 then down
      else if meanY v < v.own 0 then up
      else down
    else if freeUp then up
    else if freeDown then down
    else (off, pt2 (v.own 0) (minX v - 2))

/-- **Phase 1** ([Bose2020Fat] Algorithm 2, p.5). -/
def phaseOne (F : Multiset P) {n : ℕ} (v : FView n) : Fin 10 × P :=
  let D := gapD F
  if light v = off then
    if firstBatch v ∧ aloneInBatch v then becomeLeaderOne v
    else if firstBatch v then (if isTerminal v then (terminal, v.own) else (interior, v.own))
    else if onLineWith v interior then
      if ¬ isTerminal v then (interior, v.own)
      else if (leftOf v).card = 1 ∧ ∀ q ∈ leftOf v, q.2 = terminal then (terminal, leftBy v D)
      else stay v
    else stay v
  else if light v = terminal then
    if onLineWith v interior then (terminal, leftBy v D)
    else if onLineWith v terminal then
      (if gapRight v D < D then (terminal, leftBy v (D - gapRight v D)) else stay v)
    else if ∃ q ∈ leftOf v, q.2 = terminal then (terminal, leftBy v (gapLeftTerminal v))
    else stay v
  else stay v

/-! ## Algorithm 1: the dispatcher -/

def phaseTwoColour (c : Fin 10) : Prop :=
  c = failed ∨ c = symmetry ∨ c = ready ∨ c = move ∨ c = switchOff

/-- Stage 2: the robot holds or sees `leader` or `done`. -/
def stageTwoRoute {n : ℕ} (v : FView n) : Prop :=
  light v = leader ∨ light v = done ∨ sees v leader ∨ sees v done

/-- Algorithm 1 line 5: the first batch in sight is two robots with light `terminal`, every
other robot in sight is at least `(n+3)/2` paper units to their right, and the second batch in
sight has one colour. -/
def lineFive (F : Multiset P) {n : ℕ} (v : FView n) : Prop :=
  ∃ a ∈ allLights v, ∃ b ∈ allLights v, a ≠ b ∧ a.1 1 = b.1 1 ∧ a.2 = terminal ∧
    b.2 = terminal ∧
    (∀ q ∈ allLights v, q ≠ a → q ≠ b → a.1 1 + gapD F ≤ q.1 1) ∧
    ∀ q ∈ allLights v, ∀ q' ∈ allLights v, q ≠ a → q ≠ b → q' ≠ a → q' ≠ b →
      (∀ r ∈ allLights v, r ≠ a → r ≠ b → q.1 1 ≤ r.1 1) →
      (∀ r ∈ allLights v, r ≠ a → r ≠ b → q'.1 1 ≤ r.1 1) → q.2 = q'.2

/-- Algorithm 1 lines 5 and 7. -/
def phaseTwoRoute (F : Multiset P) {n : ℕ} (v : FView n) : Prop :=
  lineFive F v ∨ phaseTwoColour (light v) ∨ ∃ q ∈ lights v, phaseTwoColour q.2

/-- **Algorithm 1** with Phase 2 `p2` and Stage 2 `s2` as parameters. -/
def dispatch (p2 s2 : PatternRule) (F : Multiset P) : Rule 0 := fun v =>
  if stageTwoRoute v then s2 F v
  else if phaseTwoRoute F v then p2 F v
  else phaseOne F v

def runRule {n : ℕ} (p2 s2 : PatternRule) (F : Multiset P) : Rule n :=
  fun v => dispatch p2 s2 F (reindexPlaneView (a := .both) (j := 0) v)

/-- The uniform ten-colour program. -/
def program (p2 s2 : PatternRule) : PlaneUniformProgram Models.axes_fat_lights where
  c := 10
  init := idleState Models.axes_fat_lights.memory
  initLight := off
  compute := fun F v => (idleState Models.axes_fat_lights.memory,
    (dispatch p2 s2 F v).1, (dispatch p2 s2 F v).2)

/-- The rule that the uniform ten-colour `program` runs on `n` robots is `runRule`, whatever the run
length `n`: the program's compute step is the dispatcher `dispatch` applied to the view; closes by
`rfl`. -/
theorem ruleOf_program (p2 s2 : PatternRule) (n : ℕ) (F : Multiset P) :
    ruleOfF (((program p2 s2).run n).at F) = runRule p2 s2 F := rfl

/-- The uniform `program` uses exactly `10` colours (the ten lights `off` .. `done`). Used in
`BoseFat.Algorithm` to meet the colour budget of the claim. -/
theorem program_c (p2 s2 : PatternRule) : (program p2 s2).c = 10 := rfl

/-! ## Runs and phase boundaries -/

abbrev FatRun {n : ℕ} (rule : Rule n) (g : ℕ → GS n (Fin 10)) (fr : ℕ → Fin n → Frame)
    (tr : ℕ → Fin n → ℝ) (ev : ℕ → Ev n P) : Prop :=
  IsRun .unlimited (fatSight n) (.nonRigid 1) rule g fr tr ev

/-- One-axis frames of scale `1` (the hypothesis of `FatFormsOn`). -/
def OneAxisUnit {n : ℕ} (fr : ℕ → Fin n → Frame) : Prop :=
  ∀ t i, (fr t i).R 0 1 = 0 ∧ (fr t i).R 1 1 = 1 ∧ (fr t i).scale = 1

def initial {n : ℕ} (p : Config n) : GS n (Fin 10) :=
  ⟨p, fun _ => off, fun _ => .idle⟩

/-- Every held *Look* or *Move* is a no-op (the paper's *stable* robots, App. A p.11). -/
def PendingNoops {n : ℕ} (rule : Rule n) (g : GS n (Fin 10)) : Prop :=
  ∀ i, match g.ph i with
    | .idle => True
    | .moving target => target = g.pos i
    | .looked fr _ cf =>
        let out := rule (oview .unlimited (fatSight n) fr cf i)
        out.1 = g.lt i ∧ fr.toGlobal out.2 = g.pos i

/-- The discs are apart up to `T` and every step before `T` is swept collision free. -/
def SafeUpTo {n : ℕ} (g : ℕ → GS n (Fin 10)) (T : ℕ) : Prop :=
  (∀ t ≤ T, FatConfig (g t).pos) ∧
    ∀ t < T, SweptFree .touchAllowed (g t).pos (g (t + 1)).pos

/-- `MirrorPairedStart` read on a configuration. -/
def MirrorPaired {n : ℕ} (p : Config n) : Prop :=
  ∃ (c : ℝ) (σ : Equiv.Perm (Fin n)), (∀ i, σ i ≠ i) ∧ (∀ i, σ (σ i) = i) ∧
    (∀ i, p i 0 ≠ c) ∧ ∀ i, p (σ i) = Symmetry.northMirror c (p i)

/-- For a plane instance `w`, the symmetry class `Symmetry.MirrorPairedStart w` is exactly
`MirrorPaired` read on its start configuration `w.start`; the two sides unfold to the same
statement (`Iff.rfl`). -/
theorem mirrorPairedStart_iff {n : ℕ} (w : PlaneInstance n) :
    Symmetry.MirrorPairedStart w ↔ MirrorPaired w.start := Iff.rfl

/-- The number of robots of the first batch. -/
def leftmostCount {n : ℕ} (p : Config n) : ℕ :=
  (Finset.univ.filter fun i => ∀ j, p i 1 ≤ p j 1).card

/-- **Leader configuration** ([Bose2020Fat] App. A p.11): one robot with light `leader`, all
others `off`, strictly to its right, and all on one side of its horizontal line at distance at
least two paper units (`4`). -/
def LeaderConfig {n : ℕ} (g : GS n (Fin 10)) : Prop :=
  ∃ a, g.lt a = leader ∧ (∀ i, i ≠ a → g.lt i = off ∧ g.pos a 1 < g.pos i 1) ∧
    ((∀ i, i ≠ a → g.pos a 0 + 4 ≤ g.pos i 0) ∨ (∀ i, i ≠ a → g.pos i 0 + 4 ≤ g.pos a 0))

/-- **The end of Phase 1 with two terminal robots** ([Bose2020Fat] Thms 4, 5): two robots with
light `terminal` form the first batch, every other robot is at least `(n+3)/2` paper units to
their right, the second batch has one colour `col ∈ {off, interior}`, all others are `off`. -/
def TwoTerminalConfig (F : Multiset P) {n : ℕ} (g : GS n (Fin 10)) : Prop :=
  ∃ a b, a ≠ b ∧ g.pos a 1 = g.pos b 1 ∧ g.lt a = terminal ∧ g.lt b = terminal ∧
    (∀ i, i ≠ a → i ≠ b → g.pos a 1 + gapD F ≤ g.pos i 1) ∧
    ∃ col : Fin 10, (col = off ∨ col = interior) ∧ ∀ i, i ≠ a → i ≠ b →
      g.lt i = if (∀ j, j ≠ a → j ≠ b → g.pos i 1 ≤ g.pos j 1) then col else off

def LeaderBoundary {n : ℕ} (rule : Rule n) (g : GS n (Fin 10)) : Prop :=
  LeaderConfig g ∧ FatConfig g.pos ∧ PendingNoops rule g

def TwoBoundary (F : Multiset P) {n : ℕ} (rule : Rule n) (g : GS n (Fin 10)) : Prop :=
  TwoTerminalConfig F g ∧ ¬ MirrorPaired g.pos ∧ FatConfig g.pos ∧ PendingNoops rule g

/-! ## Shifting a run -/

theorem isRun_shift {n : ℕ} {rule : Rule n} {g : ℕ → GS n (Fin 10)} {fr : ℕ → Fin n → Frame}
    {tr : ℕ → Fin n → ℝ} {ev : ℕ → Ev n P} (h : FatRun rule g fr tr ev) (k : ℕ) :
    FatRun rule (fun t => g (t + k)) (fun t => fr (t + k)) (fun t => tr (t + k))
      (fun t => ev (t + k)) := by
  refine ⟨fun t => ?_, fun i T => ?_⟩
  · have := h.step (t + k)
    rwa [Nat.add_right_comm] at this
  · obtain ⟨t, ht, he, y, hy⟩ := h.fair i (T + k)
    refine ⟨t - k, by omega, ?_, y, ?_⟩
    · rwa [Nat.sub_add_cancel (by omega)]
    · rwa [Nat.sub_add_cancel (by omega)]

/-- The one-axis unit-scale frame hypothesis `OneAxisUnit` is preserved when the frame schedule is
shifted by `k` steps (`fun t => fr (t + k)`), as needed together with `isRun_shift` to restart a
run at a later time. Used in `BoseFat.Algorithm`. -/
theorem oneAxisUnit_shift {n : ℕ} {fr : ℕ → Fin n → Frame} (h : OneAxisUnit fr) (k : ℕ) :
    OneAxisUnit (fun t => fr (t + k)) := fun t i => h (t + k) i

/-- Concatenation of safe stretches: if the discs are apart and every step is swept collision free
up to `a`, and the same holds for the run shifted by `a` up to `b`, then `SafeUpTo g (a + b)`
holds. Used in `BoseFat.Algorithm` to glue a phase onto the previous one. -/
theorem safeUpTo_append {n : ℕ} {g : ℕ → GS n (Fin 10)} {a b : ℕ} (ha : SafeUpTo g a)
    (hb : SafeUpTo (fun t => g (t + a)) b) : SafeUpTo g (a + b) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · by_cases hta : t ≤ a
    · exact ha.1 t hta
    · have h1 := hb.1 (t - a) (by omega)
      have e : t - a + a = t := by omega
      simp only [e] at h1
      exact h1
  · by_cases hta : t < a
    · exact ha.2 t hta
    · have h1 := hb.2 (t - a) (by omega)
      have e : t - a + a = t := by omega
      have e' : t - a + 1 + a = t + 1 := by omega
      simp only [e, e'] at h1
      exact h1

end

end MobilityMatters.Survey.PatternFormation.BoseFat
