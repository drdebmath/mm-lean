module

public import MobilityMatters.Assemble.Plane.OpaqueEventAbs

@[expose] public section

/-!
| Source | Lean declarations | Status |
| --- | --- | --- |
| Bose2021Opaque, Algorithms 1–2 and §5.1, pp. 9–13 | `dispatch`, `phaseOne`, `Candidate`, `Leader` | DEFINED |
| Bose2021Opaque, §3.1, p. 6, and Lemma 1, p. 17 | `becomeLeader` | DEFINED (adapted to frames chosen at each Look) |
| Bose2021Opaque, Algorithm 1, six colours | `program`, `ruleOf_program`, `initial_eq` | DEFINED (`phaseTwo`, `form` are parameters, fixed by hub task 932) |
| Bose2021Opaque, Thm 7 class (§6, p. 25) | `MirrorPaired`, `mirrorPairedStart_iff` | DEFINED |
| Phase boundary of the #932 split | `Boundary`, `PendingNoops`, `Candidate`, `Leader` | DEFINED |

Coordinate 1 is the agreed axis. The cross-axis direction for BecomeLeader is
chosen away from the mean of the nearest column on the right. A step is at least
the distance to that column, so changing the frame cannot reverse progress or
make the step arbitrarily small in global coordinates.
-/

namespace MobilityMatters.Survey.PatternFormation.BoseOpaque

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs
open Classical

noncomputable section

abbrev off : Fin 6 := 0
abbrev terminal : Fin 6 := 1
abbrev candidate : Fin 6 := 2
abbrev symmetry : Fin 6 := 3
abbrev leader : Fin 6 := 4
abbrev done : Fin 6 := 5

abbrev OView (n : ℕ) := LightView .none (Fin 6) n
abbrev Rule (n : ℕ) := OView n → Fin 6 × P
abbrev PatternRule := Multiset P → Rule 0

def stay {n : ℕ} (v : OView n) : Fin 6 × P :=
  (v.ownLight.getD off, v.own)

def otherPositions {n : ℕ} (v : OView n) : Finset P :=
  (show Finset P from v.seen).erase v.own

def hasColour {n : ℕ} (v : OView n) (colour : Fin 6) : Prop :=
  ∃ q ∈ (show Finset (P × Fin 6) from v.othersLights), q.2 = colour

def usePhaseTwo {n : ℕ} (v : OView n) : Prop :=
  hasColour v symmetry ∨
    ∃ p ∈ (show Finset (P × Fin 6) from v.othersLights),
      ∃ q ∈ (show Finset (P × Fin 6) from v.othersLights),
        p.2 = candidate ∧ q.2 = candidate ∧ p.1 ≠ q.1 ∧ p.1 1 = q.1 1

def nearestRight {n : ℕ} (v : OView n) : Finset P :=
  let right := (otherPositions v).filter fun p => v.own 1 < p 1
  right.filter fun p => ∀ q ∈ right, p 1 ≤ q 1

def rightGap {n : ℕ} (v : OView n) : ℝ :=
  let column := nearestRight v
  if h : column.Nonempty then column.inf' h (fun p => p 1) - v.own 1 else 1

def becomeLeader {n : ℕ} (v : OView n) : Fin 6 × P :=
  if (∀ p ∈ otherPositions v, v.own 0 < p 0) ∨
      (∀ p ∈ otherPositions v, p 0 < v.own 0) then (leader, v.own)
  else
    let column := nearestRight v
    let centre := (∑ p ∈ column, p 0) / (column.card : ℝ)
    let step := rightGap v
    (off, !₂[(if v.own 0 ≤ centre then v.own 0 - step else v.own 0 + step), v.own 1])

def leftmostTerminal {n : ℕ} (v : OView n) : Prop :=
  let left := (show Finset (P × Fin 6) from v.othersLights).filter fun p =>
    p.1 1 < v.own 1
  let column := (otherPositions v).filter fun p => p 1 = v.own 1
  let emptyAbove := ∀ p ∈ column, p 0 ≤ v.own 0
  let emptyBelow := ∀ p ∈ column, v.own 0 ≤ p 0
  (left = ∅ ∧ (emptyAbove ∨ emptyBelow) ∧
      ¬ ((∀ p ∈ otherPositions v, v.own 1 < p 1) ∧ hasColour v candidate)) ∨
    ∃ q ∈ left, left = {q} ∧ q.2 = candidate ∧
      ((v.own 0 < q.1 0 ∧ emptyBelow) ∨ (q.1 0 < v.own 0 ∧ emptyAbove))

def phaseOne {n : ℕ} (v : OView n) : Fin 6 × P :=
  let colour := v.ownLight.getD off
  if colour = off then
    if (∀ p ∈ otherPositions v, v.own 1 < p 1) ∧
        (∀ q ∈ (show Finset (P × Fin 6) from v.othersLights), q.2 = off) then becomeLeader v
    else if leftmostTerminal v then (terminal, !₂[v.own 0, v.own 1 - rightGap v])
    else stay v
  else if colour = terminal then (candidate, v.own)
  else if colour = candidate then
    if ∃ q ∈ (show Finset (P × Fin 6) from v.othersLights),
        (q.2 = candidate ∧ v.own 1 < q.1 1) ∨ (q.2 = off ∧ q.1 1 < v.own 1) then
      (off, v.own)
    else stay v
  else stay v

/-- During the unequal-terminal reset, a unique leftmost off robot stays off
until the visible candidate has reset. The candidate can then observe a stable off light. -/
theorem phaseOne_waitForReset {n : ℕ} (v : OView n) (hoff : v.ownLight = some off)
    (hright : ∀ p ∈ otherPositions v, v.own 1 < p 1)
    (hnoLeft : ∀ q ∈ (show Finset (P × Fin 6) from v.othersLights), v.own 1 ≤ q.1 1)
    (hcandidate : hasColour v candidate) :
    phaseOne v = (off, v.own) := by
  have hnotAllOff : ¬ ∀ q ∈ (show Finset (P × Fin 6) from v.othersLights), q.2 = off := by
    intro hall
    obtain ⟨q, hq, hc⟩ := hcandidate
    rw [hall q hq] at hc
    exact (by decide : off ≠ candidate) hc
  have hnotTerminal : ¬ leftmostTerminal v := by
    unfold leftmostTerminal
    rintro (⟨_, _, hreset⟩ | ⟨q, hq, _, _, _⟩)
    · exact hreset ⟨hright, hcandidate⟩
    · obtain ⟨hmem, hleft⟩ := Finset.mem_filter.mp hq
      exact (not_lt_of_ge (hnoLeft q hmem)) hleft
  have hnotLeader : ¬ ((∀ p ∈ otherPositions v, v.own 1 < p 1) ∧
      ∀ q ∈ (show Finset (P × Fin 6) from v.othersLights), q.2 = off) :=
    fun h => hnotAllOff h.2
  unfold phaseOne
  simp only [hoff, Option.getD_some, if_true, if_neg hnotLeader, if_neg hnotTerminal, stay]

def dispatch (phaseTwo form : PatternRule) (F : Multiset P) : Rule 0 := fun v =>
  if F.card ≤ 2 ∨ v.ownLight = some done then stay v
  else if hasColour v leader then form F v
  else if usePhaseTwo v then phaseTwo F v
  else phaseOne v

def runRule {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P) : Rule n :=
  fun v => dispatch phaseTwo form F (reindexPlaneView (a := .both) (j := 0) v)

abbrev OpaqueRun {n : ℕ} (rule : Rule n)
    (g : ℕ → GS n (Fin 6)) (fr : ℕ → Fin n → Frame) (tr : ℕ → Fin n → ℝ)
    (ev : ℕ → Ev n P) : Prop :=
  IsRun .unlimited (opaqueSight n) .rigid rule g fr tr ev

def OneAxis {n : ℕ} (fr : ℕ → Fin n → Frame) : Prop :=
  ∀ t i, (fr t i).R 0 1 = 0 ∧ (fr t i).R 1 1 = 1

def initial {n : ℕ} (p : Config n) : GS n (Fin 6) :=
  ⟨p, fun _ => off, fun _ => .idle⟩

/-- Any held Look or Move at a phase boundary changes neither position nor colour. -/
def PendingNoops {n : ℕ} (rule : Rule n) (g : GS n (Fin 6)) : Prop :=
  ∀ i, match g.ph i with
    | .idle => True
    | .moving target => target = g.pos i
    | .looked fr _ cf =>
        let out := rule (oview .unlimited (opaqueSight n) fr cf i)
        out.1 = g.lt i ∧ fr.toGlobal out.2 = g.pos i

def UniqueLeftmost {n : ℕ} (p : Config n) : Prop :=
  ∃ i, ∀ j ≠ i, p i 1 < p j 1

def SameColumn {n : ℕ} (p : Config n) : Prop :=
  ∀ i j, p i 1 = p j 1

def Candidate {n : ℕ} (g : GS n (Fin 6)) : Prop :=
  Function.Injective g.pos ∧ ∃ a b, a ≠ b ∧ g.pos a 1 = g.pos b 1 ∧
    g.lt a = candidate ∧ g.lt b = candidate ∧
    ∀ i, i ≠ a → i ≠ b → g.pos a 1 < g.pos i 1 ∧ g.lt i = off

def Leader {n : ℕ} (g : GS n (Fin 6)) : Prop :=
  Function.Injective g.pos ∧ ∃ a, g.lt a = leader ∧
    (∀ i ≠ a, g.pos a 1 < g.pos i 1 ∧ g.lt i = off) ∧
    ((∀ i ≠ a, g.pos a 0 < g.pos i 0) ∨ (∀ i ≠ a, g.pos i 0 < g.pos a 0))


/-- A configuration paired with its mirror image in a line parallel to the agreed axis through
no robot: `MirrorPairedStart` read on a configuration. -/
def MirrorPaired {n : ℕ} (p : Config n) : Prop :=
  ∃ (c : ℝ) (σ : Equiv.Perm (Fin n)), (∀ i, σ i ≠ i) ∧ (∀ i, σ (σ i) = i) ∧
    (∀ i, p i 0 ≠ c) ∧ ∀ i, p (σ i) = Symmetry.northMirror c (p i)

theorem mirrorPairedStart_iff {n : ℕ} (w : PlaneInstance n) :
    Symmetry.MirrorPairedStart w ↔ MirrorPaired w.start := Iff.rfl

/-- The end of Phase 1: a leader configuration, or a candidate configuration that is not
mirror-paired, with every held Look or Move a no-op. -/
def Boundary {n : ℕ} (rule : Rule n) (g : GS n (Fin 6)) : Prop :=
  (Leader g ∨ (Candidate g ∧ ¬ MirrorPaired g.pos)) ∧ PendingNoops rule g

/-- The uniform six-colour program of the dispatcher. -/
def program (phaseTwo form : PatternRule) :
    PlaneUniformProgram Models.axes_opaque_lights where
  c := 6
  init := idleState Models.axes_opaque_lights.memory
  initLight := off
  compute := fun F v => (idleState Models.axes_opaque_lights.memory,
    (dispatch phaseTwo form F v).1, (dispatch phaseTwo form F v).2)

theorem ruleOf_program (phaseTwo form : PatternRule) (n : ℕ) (F : Multiset P) :
    ruleOf (((program phaseTwo form).run n).at F) = runRule phaseTwo form F := rfl

theorem program_c (phaseTwo form : PatternRule) : (program phaseTwo form).c = 6 := rfl

theorem initial_eq {n : ℕ} (phaseTwo form : PatternRule) (p : Config n) :
    (⟨p, fun _ => (program phaseTwo form).initLight, fun _ => .idle⟩ : GS n (Fin 6)) =
      initial p := rfl

end

end MobilityMatters.Survey.PatternFormation.BoseOpaque
