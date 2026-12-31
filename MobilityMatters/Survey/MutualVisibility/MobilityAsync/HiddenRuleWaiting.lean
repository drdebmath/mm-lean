module

public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenPair
public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleDesign

@[expose] public section

/-!
# The runs of the hidden rule cannot be cut into levels: `WaitingStmt` is false

Hub task 7121, obligation E of `HiddenRuleDesign.lean` (#7069).  Source of the survey row: [Pramanick2026Mutual],
publisher PDF, pp. 470-486; Theorem 1, p. 486; mobility faults at any time, pp. 472, 474.  **The program of #7069
is our own; the printed algorithm of [Pramanick2026Mutual] is not treated here, and nothing in this file
speaks for or against Theorem 1.  No survey row is booked.**

**The statement.**  `WaitingStmt`: in every admitted run that is off the line from `T₀` on, the time after `T₀` can be
cut into levels that obey `StableLevel`.

**The answer: it is false** (`not_waitingStmt`), already with `T₀ = 0` and without any hidden hop.

## The run (7 robots, `Fin 7`)

`c = (0,0)`, `b = (2,0)`, `z = (5,0)`, `b' = (-3,0)`, `z' = (-7,0)`, `q = (1,4)`, `q' = (-2,-8)`, numbered 0 to 6.  No robot
is the midpoint of two others, so none of E0 to E3 applies.  `c`, `z'`, `q`, `q'` are dead from time 0, `b` and `b'` from time
75; `z` is correct.  All frames are the global axes.
1. (66 events) Cycles one after the other: all go OFF, N1, N2, then `c` CM and the others NF, then `c` C0.
2. `b` and `b'` Look and see C0.  `b` computes VM and moves up to `(2,h)`.
3. `z`, still NF, Looks.  `b` hides the centre no longer, so `z` sees C0, computes VM and hops perpendicular
   to its line to `c`.
4. `b'` computes VM from its old Look, moves down and reaches `(-3,-3h/2)` at time 75: it is on the line through
   `(2,h)` and `c`.

**Why no cut works.**  Take the level that contains time 75 and begins earlier.  If it begins after `b` has moved, then
`b`, `c`, `b'` are in line at time 75 and not at its beginning, against `NoNewBlock`.  So it begins with
the start.  There `c` is balanced and `z` does not see `c`; `z` has moved, so its hop would have to be a `StableHop`.  Its
length does not come from the margin; for a stable rule with small margins it is too long.

**What is chosen.**  The stable rule is any one with all margins multiplied by a constant (`scaleRule`); the program is one
that hops up on the right and down on the left (`exists_output`).  Both are allowed by `Design`.  The selector and the
factor are arbitrary (`exists_not_waiting`).

## The gap in the table

At C`j` the robots with HU, HR, HD take the done colour at once and hop from the next `j` on.  NF and NX, robots that nobody
has yet told that they are hidden, are not in this clause (`rule_nf`): they hop in the level in which they first see
the centre.

The two facts on which the hidden hop was to rest are false, too:
* **"HD means did not move"** and the same for HR: `rule_hm` does not ask whether the robot moved.
* **"HX and HM stop later hops"**: `rule_hu`, a HU robot hops although it sees a robot that has moved, if that one
  shows HR and hides the robot with HM or HX.

Whole runs for these two (exact fractions, explicit rule for the direction, `ownscratch/lane7/7121/cex.py`; **evidence, not in
Lean**).  Run B, 11 robots: `0, 3, 7, 10, 15, -5, -8, -12, -18` on the `x`-axis, `(4,5)`, `(-8,-10)`, centre `0`.  The robots at 7, 10
and -12 Look.  10 hops and is stopped; when it Looks, 7 is on its way between it and the centre, so it shows HR.  7 goes on
until 10 hides it from 15.  15 sees HR and ZG and hops, in another direction than the one for the view at the beginning.  Then -12
ends its old hop on the line through 10 and the centre, so that no cut is possible.  Run C: three hidden robots of one ray stop
on one new line through the centre; the nearest shows HX, the next HR, the last HD, and all have moved.

**Consequences.**  `Design.goal`, `Design.row` and `row_of_stmts` keep their proofs, but `row_of_stmts` has a false hypothesis.  D, F, G
and H are not decided here; H speaks only about runs that can be cut.  No repair is proposed in this file.

## Status

| source | Lean name | status |
|---|---|---|
| own, #7069, E: waiting, the run is cut into levels | `not_waitingStmt` | REFUTED: the negation is PROVED, no hypotheses |
| own, E for one design, every selector and factor | `exists_not_waiting` | PROVED, no hypotheses (stable rule and program are chosen) |
| own, the run is admitted | `exists_run` | PROVED (hypotheses: the program starts OFF and computes `T`) |
| own, bridge: runs in the frame of the global axes are runs of `estep` | `abs_step`, `abs_run` | PROVED (hypotheses: `Computes`; all frames are the global axes) |
| own, bridge for arbitrary frames | none | NOT STATED here |
| own, clause for NF at C`j` | `rule_nf` | PROVED (hypotheses: no free colour, no CM, CZ, CE, some C`j` seen) |
| own, clauses for HM and HU | `rule_hm`, `rule_hu` | PROVED (hypotheses: the colours seen) |
| own, whole runs B and C against the two facts on HD, HR, HX, HM | none | NOT STATED here; exact simulation only |
| p. 486 Theorem 1, the row | none | NOT STATED here |
-/

namespace MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleWaiting

open MobilityMatters.Formalization MobilityMatters.Assemble MobilityMatters.Assemble.Plane
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Schedule
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayer
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedHop (Sim dirOf lin_sub)
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.SteeringForced
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenPair (IB sbtw_int sees_of_no_sbtw)
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleDesign

noncomputable section

open Classical

/-! ## Runs as a state machine on positions, colours and phases -/

section Machine

variable {k : ℕ}

/-- The view of robot `i` in a snapshot. -/
def obs (cf : Fin k → P × Col) (i : Fin k) : Obs := ((cf i).1, (cf i).2, viewOf cf i)

/-- **One event**, for a program with the output `T`; the robots of `I` cannot move. -/
def estep (I : Fin k → Prop) (T : Obs → Col × P) (s : LState k Col) : Ev k P → LState k Col
  | .idle => s
  | .look i => match s.ph i with
    | .idle => ⟨s.pos, s.col, Function.update s.ph i (.looked s.snap)⟩
    | _ => s
  | .compute i => match s.ph i with
    | .looked cf => ⟨s.pos, Function.update s.col i (T (obs cf i)).1,
        Function.update s.ph i (.moving (T (obs cf i)).2)⟩
    | _ => s
  | .progress i q => match s.ph i with
    | .moving y => if I i then s else if q ∈ segment ℝ (s.pos i) y then
        ⟨Function.update s.pos i q, s.col, s.ph⟩ else s
    | _ => s
  | .arrive i => match s.ph i with
    | .moving y => ⟨if I i then s.pos else Function.update s.pos i y, s.col,
        Function.update s.ph i .idle⟩
    | _ => s

variable {alg : PlaneAlgo axes_mobility_async k}

/-- The phase of a robot of the engine, without the frame. -/
def absPh (ι : Col ≃ Fin alg.c) :
    Phase (PlaneAlgo.system axes_mobility_async alg) → LPhase k Col
  | .idle => .idle
  | .looked _ cf => .looked fun j => ((cf j).1, ι.symm (cf j).2)
  | .moving y => .moving y

/-- A state of the engine as a state of the machine. -/
def absS (ι : Col ≃ Fin alg.c) (s : EState (PlaneAlgo.system axes_mobility_async alg)
    (planeState axes_mobility_async.memory)) : LState k Col :=
  ⟨fun i => (s.conf i).1.1, fun i => ι.symm (s.conf i).1.2, fun i => absPh ι (s.phase i)⟩

theorem upd_comp {α β : Type*} (g : α → β) (f : Fin k → α) (i : Fin k) (v : α) :
    (fun j => g (Function.update f i v j)) = Function.update (fun j => g (f j)) i (g v) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem absS_upd (ι : Col ≃ Fin alg.c)
    (c : Configuration (PlaneAlgo.system axes_mobility_async alg) (planeState axes_mobility_async.memory))
    (f : Fin k → Phase (PlaneAlgo.system axes_mobility_async alg)) (i : Fin k)
    (v : (P × Fin alg.c) × planeState axes_mobility_async.memory) :
    absS ι ⟨Function.update c i v, f⟩ = ⟨Function.update (fun i => (c i).1.1) i v.1.1,
      Function.update (fun i => ι.symm (c i).1.2) i (ι.symm v.1.2), fun i => absPh ι (f i)⟩ := by
  unfold absS
  congr 1
  · exact upd_comp (fun w : (P × Fin alg.c) × planeState axes_mobility_async.memory => w.1.1) c i v
  · exact upd_comp (fun w : (P × Fin alg.c) × planeState axes_mobility_async.memory => ι.symm w.1.2) c i v

theorem mk_congr {p p' : Fin k → P} {c c' : Fin k → Col} {f f' : Fin k → LPhase k Col} (h1 : p = p')
    (h2 : c = c') (h3 : f = f') : LState.mk p c f = ⟨p', c', f'⟩ := by rw [h1, h2, h3]

/-- The program computes `T` in the frame of the global axes. -/
def Computes (alg : PlaneAlgo axes_mobility_async k) (ι : Col ≃ Fin alg.c) (T : Obs → Col × P) : Prop :=
  ∀ (cf : Fin k → P × Fin alg.c) (i : Fin k),
    (ι.symm (outOf alg (engineView alg (Compose.compassAdv k) cf i)).1,
      (outOf alg (engineView alg (Compose.compassAdv k) cf i)).2) =
      T (obs (fun j => ((cf j).1, ι.symm (cf j).2)) i)

/-- All snapshots were taken in the frame of the global axes. -/
def Compass (s : EState (PlaneAlgo.system axes_mobility_async alg)
    (planeState axes_mobility_async.memory)) : Prop :=
  ∀ i a cf, s.phase i = .looked a cf → a = Compose.compassAdv k

theorem Compass.upd {s : EState (PlaneAlgo.system axes_mobility_async alg)
    (planeState axes_mobility_async.memory)} (h : Compass s) (c) (i : Fin k)
    (v : Phase (PlaneAlgo.system axes_mobility_async alg))
    (hv : ∀ a cf, v = .looked a cf → a = Compose.compassAdv k) :
    Compass (alg := alg) ⟨c, Function.update s.phase i v⟩ := by
  intro j a cf hj
  change Function.update s.phase i v j = _ at hj
  by_cases e : j = i
  · subst e; rw [Function.update_self] at hj; exact hv a cf hj
  · rw [Function.update_of_ne e] at hj; exact h j a cf hj

/-- **The bridge for one event**: an event of a mobility run is a step of the machine. -/
theorem abs_step {ι : Col ≃ Fin alg.c} {T : Obs → Col × P} (hT : Computes alg ι T)
    {s : EState (PlaneAlgo.system axes_mobility_async alg) (planeState axes_mobility_async.memory)}
    (hs : Compass s) (D : MobilityData k) (t : ℕ) (e : Ev k P)
    {s' : EState (PlaneAlgo.system axes_mobility_async alg) (planeState axes_mobility_async.memory)}
    (hs' : s' = s.mrun (PlaneAlgo.algorithm axes_mobility_async alg) (planePaths axes_mobility_async alg) D
        (Compose.compassAdv k) t e) :
    absS ι s' = estep (D.Immobile t) T (absS ι s) e ∧ Compass s' := by
  have phE : ∀ {i v}, s.phase i = v → (absS ι s).ph i = absPh ι v := fun h => congrArg (absPh ι) h
  have phU : ∀ i v, (fun j => absPh ι (Function.update s.phase i v j)) =
      Function.update (absS ι s).ph i (absPh ι v) := fun i v => upd_comp (absPh ι) s.phase i v
  cases e with
  | idle => obtain rfl : s' = s := hs'; exact ⟨rfl, hs⟩
  | look i =>
    cases hp : s.phase i with
    | idle =>
      have h1 : s.mrun (PlaneAlgo.algorithm axes_mobility_async alg) (planePaths axes_mobility_async alg) D
          (Compose.compassAdv k) t (.look i) =
          ⟨s.conf, Function.update s.phase i (.looked (Compose.compassAdv k) s.seen)⟩ := by
        simp only [EState.mrun, EState.run, hp]
      obtain rfl := hs'.trans h1
      refine ⟨?_, hs.upd _ i _ fun a cf h => by cases h; rfl⟩
      simp only [estep, phE hp, absPh]
      exact congrArg (LState.mk _ _) (phU i _)
    | looked a cf =>
      have h1 : s.mrun (PlaneAlgo.algorithm axes_mobility_async alg) (planePaths axes_mobility_async alg) D
          (Compose.compassAdv k) t (.look i) = s := by simp only [EState.mrun, EState.run, hp]
      obtain rfl := hs'.trans h1; exact ⟨by simp only [estep, phE hp, absPh], hs⟩
    | moving y =>
      have h1 : s.mrun (PlaneAlgo.algorithm axes_mobility_async alg) (planePaths axes_mobility_async alg) D
          (Compose.compassAdv k) t (.look i) = s := by simp only [EState.mrun, EState.run, hp]
      obtain rfl := hs'.trans h1; exact ⟨by simp only [estep, phE hp, absPh], hs⟩
  | compute i =>
    cases hp : s.phase i with
    | idle =>
      have h1 : s.mrun (PlaneAlgo.algorithm axes_mobility_async alg) (planePaths axes_mobility_async alg) D
          (Compose.compassAdv k) t (.compute i) = s := by simp only [EState.mrun, EState.run, hp]
      obtain rfl := hs'.trans h1; exact ⟨by simp only [estep, phE hp, absPh], hs⟩
    | moving y =>
      have h1 : s.mrun (PlaneAlgo.algorithm axes_mobility_async alg) (planePaths axes_mobility_async alg) D
          (Compose.compassAdv k) t (.compute i) = s := by simp only [EState.mrun, EState.run, hp]
      obtain rfl := hs'.trans h1; exact ⟨by simp only [estep, phE hp, absPh], hs⟩
    | looked a cf =>
      obtain rfl := hs i a cf hp
      have hw := planePaths_plain (alg.noKeep_of_axes (axes := axes_mobility_async) rfl)
      have h1 : s.mrun (PlaneAlgo.algorithm axes_mobility_async alg) (planePaths axes_mobility_async alg) D
          (Compose.compassAdv k) t (.compute i) =
          ⟨Function.update s.conf i
              (((s.conf i).1.1, (outOf alg (engineView alg (Compose.compassAdv k) cf i)).1),
                (alg.compute (engineView alg (Compose.compassAdv k) cf i)).1),
            Function.update s.phase i
              (.moving (compassFrame.toGlobal
                (outOf alg (engineView alg (Compose.compassAdv k) cf i)).2))⟩ := by
        simp only [EState.mrun, EState.run, hp]
        rw [hw]; rfl
      obtain rfl := hs'.trans h1
      refine ⟨?_, hs.upd _ i _ fun a cf h => by cases h⟩
      have h2 := hT cf i
      refine (absS_upd ι _ _ i _).trans ?_
      simp only [estep, phE hp]
      refine mk_congr (Function.update_eq_self i _) ?_ ((phU i _).trans ?_)
      · exact congrArg (Function.update _ i) (congrArg Prod.fst h2)
      · refine congrArg (Function.update _ i) (congrArg LPhase.moving ?_)
        exact (compassFrame_toGlobal _).trans (congrArg Prod.snd h2)
  | progress i q =>
    by_cases hI : D.Immobile t i
    · have h1 : s.mrun (PlaneAlgo.algorithm axes_mobility_async alg) (planePaths axes_mobility_async alg) D
          (Compose.compassAdv k) t (.progress i q) = s := by simp only [EState.mrun, hI, ite_true]
      obtain rfl := hs'.trans h1
      refine ⟨?_, hs⟩
      cases hp : s'.phase i <;> simp only [estep, phE hp, absPh, hI, ite_true]
    · cases hp : s.phase i with
      | idle =>
        have h1 : s.mrun (PlaneAlgo.algorithm axes_mobility_async alg) (planePaths axes_mobility_async alg) D
            (Compose.compassAdv k) t (.progress i q) = s := by
          simp only [EState.mrun, hI, ite_false, EState.run, hp]
        obtain rfl := hs'.trans h1; exact ⟨by simp only [estep, phE hp, absPh], hs⟩
      | looked a cf =>
        have h1 : s.mrun (PlaneAlgo.algorithm axes_mobility_async alg) (planePaths axes_mobility_async alg) D
            (Compose.compassAdv k) t (.progress i q) = s := by
          simp only [EState.mrun, hI, ite_false, EState.run, hp]
        obtain rfl := hs'.trans h1; exact ⟨by simp only [estep, phE hp, absPh], hs⟩
      | moving y =>
        by_cases hq : (planePaths axes_mobility_async alg).on (s.conf i).1.1 y q
        · have h1 : s.mrun (PlaneAlgo.algorithm axes_mobility_async alg) (planePaths axes_mobility_async alg) D
              (Compose.compassAdv k) t (.progress i q) =
              ⟨Function.update s.conf i ((q, (s.conf i).1.2), (s.conf i).2), s.phase⟩ := by
            simp only [EState.mrun, hI, ite_false, EState.run, hp, hq, ite_true]
          have hq' : q ∈ segment ℝ ((absS ι s).pos i) y := hq
          obtain rfl := hs'.trans h1
          refine ⟨?_, fun j a cf h => hs j a cf h⟩
          refine (absS_upd ι _ _ i _).trans ?_
          simp only [estep, phE hp, absPh, hI, ite_false, hq', ite_true]
          exact mk_congr rfl (Function.update_eq_self i _) rfl
        · have h1 : s.mrun (PlaneAlgo.algorithm axes_mobility_async alg) (planePaths axes_mobility_async alg) D
              (Compose.compassAdv k) t (.progress i q) = s := by
            simp only [EState.mrun, hI, ite_false, EState.run, hp, hq]
          have hq' : ¬ q ∈ segment ℝ ((absS ι s).pos i) y := hq
          obtain rfl := hs'.trans h1
          exact ⟨by simp only [estep, phE hp, absPh, hI, ite_false, hq'], hs⟩
  | arrive i =>
    cases hp : s.phase i with
    | idle =>
      have h1 : s.mrun (PlaneAlgo.algorithm axes_mobility_async alg) (planePaths axes_mobility_async alg) D
          (Compose.compassAdv k) t (.arrive i) = s := by
        simp only [EState.mrun, EState.run, hp, ite_self]
      obtain rfl := hs'.trans h1; exact ⟨by simp only [estep, phE hp, absPh], hs⟩
    | looked a cf =>
      have h1 : s.mrun (PlaneAlgo.algorithm axes_mobility_async alg) (planePaths axes_mobility_async alg) D
          (Compose.compassAdv k) t (.arrive i) = s := by
        simp only [EState.mrun, EState.run, hp, ite_self]
      obtain rfl := hs'.trans h1; exact ⟨by simp only [estep, phE hp, absPh], hs⟩
    | moving y =>
      by_cases hI : D.Immobile t i
      · have h1 : s.mrun (PlaneAlgo.algorithm axes_mobility_async alg) (planePaths axes_mobility_async alg) D
            (Compose.compassAdv k) t (.arrive i) = ⟨s.conf, Function.update s.phase i .idle⟩ := by
          simp only [EState.mrun, hI, ite_true, hp]
        obtain rfl := hs'.trans h1
        refine ⟨?_, hs.upd _ i _ fun a cf h => by cases h⟩
        simp only [estep, phE hp, absPh, hI, ite_true]
        exact congrArg (LState.mk _ _) (phU i _)
      · have h1 : s.mrun (PlaneAlgo.algorithm axes_mobility_async alg) (planePaths axes_mobility_async alg) D
            (Compose.compassAdv k) t (.arrive i) =
            ⟨Function.update s.conf i ((y, (s.conf i).1.2), (s.conf i).2),
              Function.update s.phase i .idle⟩ := by
          simp only [EState.mrun, hI, ite_false, EState.run, hp]
        obtain rfl := hs'.trans h1
        refine ⟨?_, hs.upd _ i _ fun a cf h => by cases h⟩
        refine (absS_upd ι _ _ i _).trans ?_
        simp only [estep, phE hp, absPh, hI, ite_false]
        exact mk_congr rfl (Function.update_eq_self i _) (phU i _)

/-- The states of the machine for the events `ev` and the faults `D`. -/
def states (D : MobilityData k) (T : Obs → Col × P) (ev : ℕ → Ev k P) (s : LState k Col) :
    ℕ → LState k Col
  | 0 => s
  | t + 1 => estep (D.Immobile t) T (states D T ev s t) (ev t)

/-- **The bridge**: a run in the frame of the global axes is a run of the machine. -/
theorem abs_run {ι : Col ≃ Fin alg.c} {T : Obs → Col × P} (hT : Computes alg ι T)
    (r : PlaneMobilityRun axes_mobility_async alg) (ha : ∀ t, r.adv t = Compose.compassAdv k) (t : ℕ) :
    absS ι (r.state t) = states r.data T r.ev (absS ι (r.state 0)) t ∧ Compass (r.state t) := by
  induction t with
  | zero => exact ⟨rfl, fun i a cf h => by cases h⟩
  | succ t ih =>
    have h1 : r.state (t + 1) = (r.state t).mrun _ _ r.data (r.adv t) t (r.ev t) := rfl
    have := abs_step hT ih.2 r.data t (r.ev t) (h1.trans (congrArg (fun a =>
      (r.state t).mrun _ _ r.data a t (r.ev t)) (ha t)))
    exact ⟨this.1.trans (by rw [ih.1]; rfl), this.2⟩

end Machine

/-! ## A program with chosen sides, and a scaled stable rule -/

/-- **A program for every function on views**, in local coordinates. -/
theorem exists_program (T : Obs → Col × P) :
    ∃ (u : PlaneUniformProgram axes_mobility_async) (ι : Col ≃ Fin u.c), u.initLight = ι .off ∧
      ∀ (F : Multiset P) (v : LightView Multiplicity.none (Fin u.c) 0) (c : Col), v.ownLight = some (ι c) →
        (ι.symm (u.compute F v).2.1, (u.compute F v).2.2) =
          T (v.own, c, Finset.image (fun a : P × Fin u.c => (a.1, ι.symm a.2)) v.othersLights) := by
  let ι : Col ≃ Fin 34 := Fintype.equivFinOfCardEq card_col
  let ob (v : LightView Multiplicity.none (Fin 34) 0) : Obs :=
    (v.own, ι.symm (v.ownLight.getD 0),
      Finset.image (fun a : P × Fin 34 => (a.1, ι.symm a.2)) v.othersLights)
  refine ⟨{ c := 34, init := fun _ => false, initLight := ι .off,
            compute := fun _ v => (fun _ => false, ι (T (ob v)).1, (T (ob v)).2) }, ι, rfl, ?_⟩
  intro F v c h1
  have e : ob v = (v.own, c,
      Finset.image (fun a : P × Fin 34 => (a.1, ι.symm a.2)) v.othersLights) := by
    simp only [ob]
    rw [h1, Option.getD_some, Equiv.symm_apply_apply]
  show (ι.symm (ι (T (ob v)).1), (T (ob v)).2) = _
  rw [Equiv.symm_apply_apply, e]

/-- The program of `exists_program` computes `T` in the frame of the global axes, for every team. -/
theorem computes_of {T : Obs → Col × P} {u : PlaneUniformProgram axes_mobility_async} {ι : Col ≃ Fin u.c}
    (h : ∀ (F : Multiset P) (v : LightView Multiplicity.none (Fin u.c) 0) (c : Col), v.ownLight = some (ι c) →
        (ι.symm (u.compute F v).2.1, (u.compute F v).2.2) =
          T (v.own, c, Finset.image (fun a : P × Fin u.c => (a.1, ι.symm a.2)) v.othersLights))
    (k : ℕ) (F : Multiset P) : Computes (k := k) ((u.run k).at F) ι T := by
  intro cf i
  have h1 := h F (reindexPlaneView (d := .none) (a := .both) (c := u.c) (k := k) (j := 0) (engineView ((u.run k).at F) (Compose.compassAdv k) cf i))
    (ι.symm (cf i).2) (congrArg some (ι.apply_symm_apply _).symm)
  refine h1.trans (congrArg T ?_)
  have e1 : (engineView ((u.run k).at F) (Compose.compassAdv k) cf i).lights = viewOf cf i := by
    rw [engineView_lights]
    ext x
    rw [mem_mapView]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have : (frameEquiv ((Compose.compassAdv k).frames i)) y.1 = y.1 := compassFrame_toLocal y.1
      rw [this]; exact hy
    · intro hx
      exact ⟨x, hx, by
        have : (frameEquiv ((Compose.compassAdv k).frames i)) x.1 = x.1 := compassFrame_toLocal x.1
        rw [this]⟩
  refine Prod.ext (compassFrame_toLocal _) (Prod.ext rfl ?_)
  change Finset.image _ (engineView ((u.run k).at F) (Compose.compassAdv k) cf i).lights = _
  rw [e1]
  ext x
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨j, hj, rfl⟩ := LayerRun.mem_view_iff hy
    exact LayerRun.mem_view (cf := fun j => ((cf j).1, ι.symm (cf j).2)) hj
  · intro h
    obtain ⟨j, hj, rfl⟩ := LayerRun.mem_view_iff (cf := fun j => ((cf j).1, ι.symm (cf j).2)) h
    exact Finset.mem_image.2 ⟨cf j, LayerRun.mem_view hj, rfl⟩

/-- The stable rule with all margins multiplied by `ε`. -/
def scaleRule (ρ : StableRule) (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) : StableRule where
  line := ρ.line
  margin := fun x => ε * ρ.margin x
  unit := ρ.unit
  neg := ρ.neg
  margin_mem := fun x => ⟨mul_nonneg h0.le (ρ.margin_mem x).1,
    (mul_le_of_le_one_left (ρ.margin_mem x).1 h1).trans (ρ.margin_mem x).2⟩
  pos := fun x h h' => ⟨mul_pos h0 (ρ.pos x h h').1, (ρ.pos x h h').2⟩
  equiv := fun g s x h => ⟨by rw [(ρ.equiv g s x h).1], (ρ.equiv g s x h).2⟩
  sep := ρ.sep
  clear := fun x v hv a ha => (ρ.clear x v hv a ha).imp_left fun h => by
    have := mul_nonneg (ρ.margin_mem x).1 (dist_nonneg (x := a) (y := x.1))
    nlinarith
  stable := fun η x y H v hv w hw => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (ρ.stable η x y H v hv w hw)
    exact min_le_min (mul_le_of_le_one_left (ρ.margin_mem x).1 h1)
      (mul_le_of_le_one_left (ρ.margin_mem y).1 h1)

/-- Up on the right half-plane, down on the other. -/
def side (x : Obs) : P := if 0 < x.1 0 then !₂[0, 1] else !₂[0, -1]

/-- The length of a perpendicular hop. -/
def hopLen {sel : Selector} (μ : Factor sel) (x : Obs) : ℝ :=
  if h : ∃ δ, IsLen (μ.val x) x (SmallHop x) δ then h.choose else 0

theorem hopLen_spec {sel : Selector} (μ : Factor sel) {x : Obs} {a : P × Col} (ha : a ∈ oth x) :
    IsLen (μ.val x) x (SmallHop x) (hopLen μ x) ∧ 0 < hopLen μ x := by
  have h : ∃ δ, IsLen (μ.val x) x (SmallHop x) δ := exists_len
    ⟨a.1, Finset.mem_image_of_mem _ (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2⟩
    (small_eventually x)
  have h1 : IsLen (μ.val x) x (SmallHop x) (hopLen μ x) := by
    unfold hopLen; rw [dite_eq_left h]; exact h.choose_spec
  refine ⟨h1, ?_⟩
  obtain ⟨r, ⟨b, hb, rfl⟩, -, n, e, -⟩ := h1
  rw [e]
  have h2 := (μ.mem x).1
  have h3 : 0 < dist x.1 b.1 := dist_pos.2 (Ne.symm (Finset.mem_filter.1 hb).2)
  have : 0 < μ.val x := by linarith
  positivity

theorem norm_side (x : Obs) : ‖side x‖ = 1 := by
  unfold side
  split_ifs <;> simp [EuclideanSpace.norm_eq]

/-- The robot sees a centre on its horizontal line. -/
def Level (x : Obs) : Prop := ∃ a ∈ oth x, IsCentre a.2 ∧ a.1 1 = x.1 1

/-- **An output of the table with a chosen side**: a robot that hops perpendicular and sees the centre on
its horizontal line goes up on the right half-plane and down on the other. -/
theorem exists_output {sel : Selector} (μ : Factor sel) (ρ : StableRule) (x : Obs) :
    ∃ out, Table μ ρ x out ∧ ((rule x).2 = some .perp → Level x →
      out = ((rule x).1, x.1 + hopLen μ x • side x)) := by
  by_cases h : (rule x).2 = some .perp ∧ Level x
  · obtain ⟨h1, a, ha, hc, he⟩ := h
    have hop : IsHop μ ρ .perp x (x.1 + hopLen μ x • side x) := by
      refine ⟨hopLen μ x, side x, norm_side x, rfl, (hopLen_spec μ ha).1, a, ha, hc, ?_⟩
      unfold side
      split_ifs <;> simp [PiLp.inner_apply, Fin.sum_univ_two, he]
    refine ⟨((rule x).1, x.1 + hopLen μ x • side x), ?_, fun _ _ => rfl⟩
    unfold Table
    rw [h1]
    exact ⟨fun _ => ⟨rfl, hop⟩, fun hn => absurd ⟨_, hop⟩ hn⟩
  · have tot : ∃ out, Table μ ρ x out := by
      unfold Table
      cases h : (rule x).2 with
      | none => exact ⟨_, rfl⟩
      | some κ =>
        by_cases hy : ∃ y, IsHop μ ρ κ x y
        · obtain ⟨y, hy'⟩ := hy
          exact ⟨((rule x).1, y), fun _ => ⟨rfl, hy'⟩, fun hn => absurd ⟨y, hy'⟩ hn⟩
        · exact ⟨_, fun h => absurd h hy, fun _ => rfl⟩
    exact tot.imp fun out ho => ⟨ho, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩

/-! ## The start, and what the robots see in it -/

/-- The start in integers: the centre `c`, `b`, `z`, `b'`, `z'`, and two robots `q`, `q'` off the line. -/
def cexInt : Fin 7 → ℤ × ℤ := ![(0, 0), (2, 0), (5, 0), (-3, 0), (-7, 0), (1, 4), (-2, -8)]

/-- The start. -/
def s0 : Config 7 := fun i => ip (cexInt i)

theorem cexInt_injective : Function.Injective cexInt := by
  have : ∀ i j, cexInt i = cexInt j → i = j := by decide +kernel
  exact fun i j => this i j

theorem s0_injective : Function.Injective s0 := ip_injective.comp cexInt_injective

theorem sees0 {i j : Fin 7} : SeesOpaque s0 i j ↔ ∀ l, ¬ IB (cexInt i) (cexInt l) (cexInt j) :=
  ⟨fun h _ hl => not_sees_of_sbtw (s := s0) (sbtw_int.2 hl) h,
    fun h => sees_of_no_sbtw s0_injective fun l hl => h l (sbtw_int.1 hl)⟩

/-- No robot of the start is the midpoint of two others. -/
theorem no_midpoint {a b c : Fin 7} (hab : a ≠ b) :
    s0 c ≠ Equiv.pointReflection (s0 b) (s0 a) := by
  have h : ∀ a b c : Fin 7, a ≠ b → ¬ ((cexInt c).1 = (cexInt b).1 + (cexInt b).1 - (cexInt a).1 ∧
      (cexInt c).2 = (cexInt b).2 + (cexInt b).2 - (cexInt a).2) := by decide +kernel
  intro e
  rw [pointReflection_eq] at e
  have e0 := congrArg (fun p : P => p 0) e
  have e1 := congrArg (fun p : P => p 1) e
  simp only [s0, ip, PiLp.sub_apply, PiLp.add_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at e0 e1
  exact h a b c hab ⟨by exact_mod_cast e0, by exact_mod_cast e1⟩

/-- **None of the excluded shapes E1, E2, E0, E3 occurs in the start**, about any robot. -/
theorem not_excluded {pos : ℕ → Config 7} (h0 : pos 0 = s0) (d : MobilityData 7) :
    ¬ MobilityExcluded pos d := by
  have half : ∀ b, ¬ HalfTurnAbout s0 b := by
    intro b h
    obtain ⟨a, ha⟩ : ∃ a : Fin 7, a ≠ b := exists_ne b
    obtain ⟨j, hj⟩ := h a
    exact no_midpoint ha hj
  rintro ⟨b, -, h⟩
  rw [h0] at h
  rcases h with ⟨h, -⟩ | ⟨h, ρ, -, θ, e⟩ | ⟨h, -⟩ |
    ⟨T, -, -, -, a, c, -, -, -, h, -, -, e, -⟩
  · omega
  · exact half b (halfTurn_of_even_polygon h (by decide) e)
  · exact half b h
  · obtain ⟨hab, t, ht, e'⟩ := sbtw_iff_opp.1 h
    have hn : 0 < ‖s0 a - s0 b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
    have h1 : t = 1 := by
      rw [dist_comm (s0 b), dist_eq_norm, dist_eq_norm, e', norm_neg, norm_smul,
        Real.norm_of_nonneg ht.le] at e
      exact mul_right_cancel₀ hn.ne' (by rw [one_mul]; exact e.symm)
    refine no_midpoint (a := a) (b := b) (c := c) (fun e => hab (by rw [e])) ?_
    rw [h1, one_smul] at e'
    rw [pointReflection_eq, sub_eq_iff_eq_add.1 e']
    abel

/-- Robot 0 is balanced in the start. -/
theorem balanced0 : Balanced s0 0 := by
  let o : Fin 7 → Fin 7 := ![0, 3, 4, 1, 2, 6, 5]
  have inv : Function.Involutive o := by
    have : ∀ i, o (o i) = i := by decide +kernel
    exact this
  have h : ∀ i, i ≠ 0 → IB (cexInt i) (cexInt 0) (cexInt (o i)) := by decide +kernel
  exact ⟨inv.toPerm o, fun i hi => sbtw_int.2 (h i hi)⟩

/-- The other robots a robot sees. -/
theorem mem_oth {k : ℕ} {cf : Fin k → P × Col} (hinj : Function.Injective fun j => (cf j).1) {i : Fin k}
    {a : P × Col} : a ∈ oth (obs cf i) ↔
      ∃ j, j ≠ i ∧ SeesOpaque (fun j => (cf j).1) i j ∧ cf j = a := by
  unfold oth obs
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨j, hj, rfl⟩ := LayerRun.mem_view_iff h1
    have hji : j ≠ i := fun e => h2 (by rw [e])
    exact ⟨j, hji, hj.resolve_left hji, rfl⟩
  · rintro ⟨j, hj, hs, rfl⟩
    exact ⟨LayerRun.mem_view (.inr hs), hinj.ne hj⟩

theorem not_sees_col {k : ℕ} {cf : Fin k → P × Col} (hinj : Function.Injective fun j => (cf j).1) {i : Fin k}
    {c : Col} (h : ∀ j, (cf j).2 ≠ c) : ¬ Sees (obs cf i) c := by
  rintro ⟨a, ha, e⟩
  obtain ⟨j, -, -, rfl⟩ := (mem_oth hinj).1 ha
  exact h j e

theorem allSeen_of {k : ℕ} {cf : Fin k → P × Col} (hinj : Function.Injective fun j => (cf j).1) {i : Fin k}
    {Q : Col → Prop} (h : ∀ j, Q (cf j).2) : AllSeen (obs cf i) Q := by
  intro a ha
  obtain ⟨j, -, -, rfl⟩ := (mem_oth hinj).1 ha
  exact h j

/-- The view of robot `i` in the start with the colours `col`. -/
def ob (col : Fin 7 → Col) (i : Fin 7) : Obs := obs (fun j => (s0 j, col j)) i

theorem mem_oth0 {col : Fin 7 → Col} {i : Fin 7} {a : P × Col} : a ∈ oth (ob col i) ↔
    ∃ j, j ≠ i ∧ (∀ l, ¬ IB (cexInt i) (cexInt l) (cexInt j)) ∧ (s0 j, col j) = a :=
  (mem_oth (cf := fun j => (s0 j, col j)) s0_injective).trans
    (exists_congr fun _ => and_congr_right fun _ => and_congr_left fun _ => sees0)

/-- No view of the start is on a line. -/
theorem not_lineView (col : Fin 7 → Col) (i : Fin 7) : ¬ LineView (ob col i) := by
  have h : ∀ i, ∃ a b, (a ≠ i ∧ ∀ l, ¬ IB (cexInt i) (cexInt l) (cexInt a)) ∧
      (b ≠ i ∧ ∀ l, ¬ IB (cexInt i) (cexInt l) (cexInt b)) ∧
      ((cexInt a).1 - (cexInt i).1) * ((cexInt b).2 - (cexInt i).2) -
        ((cexInt a).2 - (cexInt i).2) * ((cexInt b).1 - (cexInt i).1) ≠ 0 := by decide +kernel
  obtain ⟨a, b, ha, hb, hne⟩ := h i
  intro hl
  have h0 := hl _ (mem_oth0.2 ⟨a, ha.1, ha.2, rfl⟩) _ (mem_oth0.2 ⟨b, hb.1, hb.2, rfl⟩)
  refine hne ?_
  simp only [cr, wedge, ob, obs, s0, ip, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0
  exact_mod_cast h0

theorem facing0 (col : Fin 7 → Col) : FacingView (ob col 0) := by
  have h : ∀ a, a ≠ 0 → (∀ l, ¬ IB (cexInt 0) (cexInt l) (cexInt a)) →
      ∃ b, b ≠ 0 ∧ (∀ l, ¬ IB (cexInt 0) (cexInt l) (cexInt b)) ∧ IB (cexInt a) (cexInt 0) (cexInt b) := by
    decide +kernel
  intro a ha
  obtain ⟨j, hj, hs, rfl⟩ := mem_oth0.1 ha
  obtain ⟨b, h1, h2, h3⟩ := h j hj hs
  exact ⟨_, mem_oth0.2 ⟨b, h1, h2, rfl⟩, sbtw_int.2 h3⟩

theorem not_facing (col : Fin 7 → Col) {i : Fin 7} (hi : i ≠ 0) : ¬ FacingView (ob col i) := by
  have h : ∀ i : Fin 7, i ≠ 0 → ∃ a, a ≠ i ∧ (∀ l, ¬ IB (cexInt i) (cexInt l) (cexInt a)) ∧
      ∀ b, ¬ IB (cexInt a) (cexInt i) (cexInt b) := by decide +kernel
  obtain ⟨a, h1, h2, h3⟩ := h i hi
  intro hf
  obtain ⟨b, hb, hs⟩ := hf _ (mem_oth0.2 ⟨a, h1, h2, rfl⟩)
  obtain ⟨j, -, -, rfl⟩ := mem_oth0.1 hb
  exact h3 j (sbtw_int.1 hs)

/-- Robot 0 sees robot 5. -/
theorem hasOther0 (col : Fin 7 → Col) : HasOther (ob col 0) := by
  have h : ∀ l, ¬ IB (cexInt 0) (cexInt l) (cexInt 5) := by decide +kernel
  have := (mem_oth0 (col := col) (i := 0)).2 ⟨5, by decide, h, rfl⟩
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.1 this).1, (Finset.mem_filter.1 this).2⟩

/-! ## The rules used in the run -/

/-- No robot seen is in a free level. -/
def NoFree (x : Obs) : Prop := ∀ a ∈ oth x, freeRank a.2 = 0

theorem noFree_of {k : ℕ} {cf : Fin k → P × Col} (hinj : Function.Injective fun j => (cf j).1) {i : Fin k}
    (h : ∀ j, freeRank (cf j).2 = 0) : NoFree (obs cf i) := by
  intro a ha
  obtain ⟨j, -, -, rfl⟩ := (mem_oth hinj).1 ha
  exact h j

theorem NoFree.not {x : Obs} (h : NoFree x) {q : Prop} : ¬ (q ∧ ∃ a ∈ oth x, 0 < freeRank a.2) := by
  rintro ⟨-, a, ha, h0⟩
  rw [h a ha] at h0
  exact absurd h0 (lt_irrefl _)

theorem rule_off {x : Obs} (hc : x.2.1 = .off) (hf : NoFree x) (h1 : ¬ LineView x)
    (h2 : ¬ Sees x .lm) : rule x = (.n1, none) := by
  obtain ⟨p, c, O⟩ := x
  obtain rfl : c = .off := hc
  simp only [rule, ruleMain, ite_eq_right hf.not, ite_eq_right h1, ite_eq_right h2]

theorem rule_n1 {x : Obs} (hc : x.2.1 = .n1) (hf : NoFree x) (h1 : ¬ LineView x)
    (h2 : AllSeen x fun c => 1 ≤ startRank c) : rule x = (.n2, none) := by
  obtain ⟨p, c, O⟩ := x
  obtain rfl : c = .n1 := hc
  simp only [rule, ruleMain, ite_eq_right hf.not, ite_eq_right h1, ite_eq_left h2]

theorem rule_n2 {x : Obs} (hc : x.2.1 = .n2) (hf : NoFree x) (h2 : AllSeen x fun c => 2 ≤ startRank c) :
    rule x = if FacingView x then (.cm, some .centre) else (.nf, none) := by
  obtain ⟨p, c, O⟩ := x
  obtain rfl : c = .n2 := hc
  simp only [rule, ruleMain, ite_eq_right hf.not, ite_eq_left h2]

theorem rule_cm {x : Obs} (hc : x.2.1 = .cm) (hf : NoFree x) (h2 : FacingView x) :
    rule x = (.c 0, none) := by
  obtain ⟨p, c, O⟩ := x
  obtain rfl : c = .cm := hc
  simp only [rule, ruleMain, ite_eq_right hf.not, ite_eq_left h2]

/-- **The clause that breaks the level**: a robot with colour NF that sees the centre asking for a
perpendicular hop makes this hop at once, also if it did not see the centre when the level began. -/
theorem rule_nf {x : Obs} (hc : x.2.1 = .nf) (hf : NoFree x) (h1 : ¬ Sees x .cm) (h2 : ¬ Sees x .ce)
    (h3 : ¬ Sees x .cz) (h4 : ∃ j, Sees x (.c j)) : rule x = (.vm, some .perp) := by
  obtain ⟨p, c, O⟩ := x
  obtain rfl : c = .nf := hc
  have h5 : ¬ (Sees (p, Col.nf, O) .cm ∨ Sees (p, Col.nf, O) .ce) := by tauto
  have h6 : Col.nf ≠ doneCol h4.choose := by unfold doneCol; split_ifs <;> decide
  simp only [rule, ruleMain, ruleRest, ite_eq_right hf.not, ite_eq_right h5, ite_eq_right h3, dite_eq_left h4]
  rw [ite_eq_right (by decide), ite_eq_right h6]

/-- No centre colour is seen. -/
def NoCentre (x : Obs) : Prop := ¬ Sees x .cm ∧ ¬ Sees x .ce ∧ ¬ Sees x .cz ∧ ¬ ∃ j, Sees x (.c j)

/-- **HR and HD do not say that a robot has not moved.**  A robot that has hopped (HM) and sees no centre takes
HR if it sees HX or HM, and HD otherwise, also if it sees HR; the clause does not ask whether it moved. -/
theorem rule_hm {x : Obs} (hc : x.2.1 = .hm) (h : NoCentre x) :
    rule x = if Sees x .hx ∨ Sees x .hm then (.hr, none) else (.hd, none) := by
  obtain ⟨p, c, O⟩ := x
  obtain rfl : c = .hm := hc
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h5 : ¬ (Sees (p, Col.hm, O) .cm ∨ Sees (p, Col.hm, O) .ce) := by tauto
  have h6 : ¬ (¬ IsHopping .hm ∧ ∃ a ∈ oth (p, Col.hm, O), 0 < freeRank a.2) := fun h => h.1 (by simp [IsHopping])
  simp only [rule, ruleMain, ruleRest, ite_eq_right h6, ite_eq_right h5, ite_eq_right h3, dite_eq_right h4]

/-- **A HU robot that sees HR hops**, if it sees ZG or ZF and no HM, HX, VM, VA, VB and no centre: a robot
that has moved and shows HR does not stop it. -/
theorem rule_hu {x : Obs} (hc : x.2.1 = .hu) (hf : NoFree x) (h : NoCentre x) (hv : Sees x .zg ∨ Sees x .zf)
    (hb : ¬ (Sees x .vm ∨ Sees x .va ∨ Sees x .vb)) (hm : ¬ Sees x .hm) (hx : ¬ Sees x .hx) :
    rule x = (.hm, some .hidden) := by
  obtain ⟨p, c, O⟩ := x
  obtain rfl : c = .hu := hc
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h5 : ¬ (Sees (p, Col.hu, O) .cm ∨ Sees (p, Col.hu, O) .ce) := by tauto
  have h6 : ∃ c, IsVis c ∧ Sees (p, Col.hu, O) c := by
    rcases hv with h | h
    · exact ⟨_, .inr (.inr (.inr (.inl rfl))), h⟩
    · exact ⟨_, .inr (.inr (.inr (.inr rfl))), h⟩
  have h7 : ¬ ((¬ ∃ c, IsVis c ∧ Sees (p, Col.hu, O) c) ∨ (Sees (p, Col.hu, O) .vm ∨ Sees (p, Col.hu, O) .va ∨
      Sees (p, Col.hu, O) .vb) ∨ Sees (p, Col.hu, O) .hm) := by
    rintro (h | h | h)
    exacts [h h6, hb h, hm h]
  simp only [rule, ruleMain, ruleRest, ite_eq_right hf.not, ite_eq_right h5, ite_eq_right h3, dite_eq_right h4,
    ite_eq_right h7, ite_eq_right hx]

/-- The colours that never lead back to the start phase. -/
def Late (c : Col) : Prop := c ≠ .off ∧ c ≠ .lm ∧ c ≠ .de ∧ c ≠ .n1

theorem late_rest {x : Obs} (h : Late x.2.1) : Late (ruleRest x).1 := by
  obtain ⟨p, c, O⟩ := x
  change Late c at h
  have hd : ∀ j, Late (doneCol j) := fun j => by
    unfold doneCol; split_ifs <;> (unfold Late; decide)
  unfold ruleRest
  dsimp only
  split_ifs <;> first | exact h | exact hd _ | (unfold Late; decide) | skip
  all_goals split
  all_goals first
    | exact h
    | (unfold Late; decide)

theorem late_rule {x : Obs} (h : Late x.2.1) : Late (rule x).1 := by
  obtain ⟨p, c, O⟩ := x
  have hr := late_rest (x := (p, c, O)) h
  change Late c at h
  cases c <;> first
    | exact absurd rfl h.1
    | exact absurd rfl h.2.1
    | exact absurd rfl h.2.2.1
    | exact absurd rfl h.2.2.2
    | exact h
    | (simp only [rule]; simp [Late]; done)
    | (simp only [rule, ruleMain]
       split_ifs <;> first | exact h | exact hr | simp [Late])

theorem late_table {sel : Selector} {μ : Factor sel} {ρ : StableRule} {x : Obs} {out : Col × P}
    (h : Late x.2.1) (hT : Table μ ρ x out) : Late out.1 := by
  unfold Table at hT
  cases hk : (rule x).2 with
  | none => rw [hk] at hT; dsimp only at hT; rw [hT]; exact late_rule h
  | some κ =>
    rw [hk] at hT
    by_cases hy : ∃ y, IsHop μ ρ κ x y
    · rw [(hT.1 hy).1]; exact late_rule h
    · rw [hT.2 hy]; exact (by unfold Late; decide : Late .hr)

/-! ## The prefix of the run -/

section Prefix

/-- The robots that are dead from the beginning. -/
def Dead (i : Fin 7) : Prop := i = 0 ∨ i = 4 ∨ i = 5 ∨ i = 6

/-- What the outputs of the program satisfy. -/
def Outputs {sel : Selector} (μ : Factor sel) (ρ : StableRule) (T : Obs → Col × P) : Prop :=
  ∀ x, Table μ ρ x (T x) ∧ ((rule x).2 = some .perp → Level x →
    T x = ((rule x).1, x.1 + hopLen μ x • side x))

/-- A full cycle of one robot. -/
def cyc (i : Fin 7) : List (Ev 7 P) := [.look i, .compute i, .arrive i]

/-- `Q` holds along the events. -/
def Along (I : Fin 7 → Prop) (T : Obs → Col × P) (Q : LState 7 Col → Prop) :
    LState 7 Col → List (Ev 7 P) → Prop
  | s, [] => Q s
  | s, e :: L => Q s ∧ Along I T Q (estep I T s e) L

theorem Along.append {I : Fin 7 → Prop} {T : Obs → Col × P} {Q : LState 7 Col → Prop} {L₁ L₂ : List (Ev 7 P)} :
    ∀ {s}, Along I T Q s L₁ → Along I T Q (L₁.foldl (estep I T) s) L₂ → Along I T Q s (L₁ ++ L₂) := by
  induction L₁ with
  | nil => exact fun _ h => h
  | cons e L ih => exact fun h1 h2 => ⟨h1.1, ih h1.2 h2⟩

theorem Along.get {I : Fin 7 → Prop} {T : Obs → Col × P} {Q : LState 7 Col → Prop} {L : List (Ev 7 P)} :
    ∀ {s}, Along I T Q s L → ∀ t, Q ((L.take t).foldl (estep I T) s) := by
  induction L with
  | nil => intro s h t; rw [List.take_nil]; exact h
  | cons e L ih =>
    intro s h t
    cases t with
    | zero => exact h.1
    | succ t => exact ih h.2 t

variable {I : Fin 7 → Prop} {T : Obs → Col × P}

theorem estep_look {s : LState 7 Col} {i : Fin 7} (h : s.ph i = .idle) : estep I T s (.look i) =
    ⟨s.pos, s.col, Function.update s.ph i (.looked s.snap)⟩ := by simp only [estep, h]

theorem estep_compute {s : LState 7 Col} {i : Fin 7} {cf} (h : s.ph i = .looked cf) :
    estep I T s (.compute i) = ⟨s.pos, Function.update s.col i (T (obs cf i)).1,
      Function.update s.ph i (.moving (T (obs cf i)).2)⟩ := by simp only [estep, h]

theorem estep_arrive {s : LState 7 Col} {i : Fin 7} {y} (h : s.ph i = .moving y) :
    estep I T s (.arrive i) = ⟨if I i then s.pos else Function.update s.pos i y, s.col,
      Function.update s.ph i .idle⟩ := by simp only [estep, h]

theorem estep_progress {s : LState 7 Col} {i : Fin 7} {y q} (h : s.ph i = .moving y) (hi : ¬ I i)
    (hq : q ∈ segment ℝ (s.pos i) y) :
    estep I T s (.progress i q) = ⟨Function.update s.pos i q, s.col, s.ph⟩ := by
  simp only [estep, h, ite_eq_right hi, ite_eq_left hq]

/-- All robots wait at the start with the colours `col`. -/
def rest (col : Fin 7 → Col) : LState 7 Col := ⟨s0, col, fun _ => .idle⟩

/-- **A cycle of one robot that stays**, because the table says so or because it is dead. -/
theorem cyc_rest {col : Fin 7 → Col} {i : Fin 7} {c : Col} (hc : (T (ob col i)).1 = c)
    (hs : (T (ob col i)).2 = s0 i ∨ I i) {Q : LState 7 Col → Prop}
    (h1 : ∀ f, Q ⟨s0, col, f⟩) (h2 : ∀ f, Q ⟨s0, Function.update col i c, f⟩) :
    (cyc i).foldl (estep I T) (rest col) = rest (Function.update col i c) ∧
      Along I T Q (rest col) (cyc i) := by
  have e1 : estep I T (rest col) (.look i) =
      ⟨s0, col, Function.update (fun _ => .idle) i (.looked fun j => (s0 j, col j))⟩ := estep_look rfl
  have e2 : estep I T ⟨s0, col, Function.update (fun _ => .idle) i (.looked fun j => (s0 j, col j))⟩
      (.compute i) = ⟨s0, Function.update col i c,
        Function.update (fun _ => .idle) i (.moving (T (ob col i)).2)⟩ := by
    have g : (Function.update (fun _ => .idle) i (.looked fun j => (s0 j, col j)) : Fin 7 → LPhase 7 Col) i =
      .looked fun j => (s0 j, col j) := Function.update_self _ _ _
    refine (estep_compute g).trans ?_
    rw [Function.update_idem]
    exact mk_congr rfl (congrArg _ hc) rfl
  have e3 : estep I T ⟨s0, Function.update col i c,
        Function.update (fun _ => .idle) i (.moving (T (ob col i)).2)⟩ (.arrive i) =
      rest (Function.update col i c) := by
    have g : (Function.update (fun _ => .idle) i (.moving (T (ob col i)).2) : Fin 7 → LPhase 7 Col) i =
      .moving (T (ob col i)).2 := Function.update_self _ _ _
    refine (estep_arrive g).trans ?_
    rw [Function.update_idem]
    refine mk_congr ?_ rfl (Function.update_eq_self i _)
    rcases hs with h | h
    · rw [h]
      split_ifs
      · rfl
      · exact Function.update_eq_self i _
    · rw [ite_eq_left h]
  constructor
  · simp only [cyc, List.foldl_cons, List.foldl_nil]
    rw [e1, e2, e3]
  · refine ⟨h1 _, ?_⟩
    rw [e1]
    refine ⟨h1 _, ?_⟩
    rw [e2]
    refine ⟨h2 _, ?_⟩
    rw [e3]
    exact h2 _

/-- **A stage**: every robot of the list makes one cycle and changes its colour from `old` to `new`. -/
theorem stage {old new : Fin 7 → Col} {Q : LState 7 Col → Prop}
    (hQ : ∀ col f, (∀ j, col j = old j ∨ col j = new j) → Q ⟨s0, col, f⟩)
    (h : ∀ col i, (∀ j, col j = old j ∨ col j = new j) → col i = old i →
      (T (ob col i)).1 = new i ∧ ((T (ob col i)).2 = s0 i ∨ I i)) :
    ∀ (l : List (Fin 7)), l.Nodup → ∀ col, (∀ j, col j = old j ∨ col j = new j) →
      (∀ j ∈ l, col j = old j) → ∃ col', (l.flatMap cyc).foldl (estep I T) (rest col) = rest col' ∧
        (∀ j, j ∈ l → col' j = new j) ∧ (∀ j, j ∉ l → col' j = col j) ∧
        Along I T Q (rest col) (l.flatMap cyc) := by
  intro l
  induction l with
  | nil => exact fun _ col hc _ => ⟨col, rfl, fun j hj => absurd hj (List.not_mem_nil), fun _ _ => rfl, hQ _ _ hc⟩
  | cons i l ih =>
    intro hn col hc ho
    obtain ⟨hi, hn⟩ := List.nodup_cons.1 hn
    obtain ⟨g1, g2⟩ := h col i hc (ho i List.mem_cons_self)
    have hc' : ∀ j, Function.update col i (new i) j = old j ∨ Function.update col i (new i) j = new j := by
      intro j
      by_cases e : j = i
      · subst e; right; simp
      · rw [Function.update_of_ne e]; exact hc j
    obtain ⟨k1, k2⟩ := cyc_rest (Q := Q) g1 g2 (fun f => hQ _ f hc) fun f => hQ _ f hc'
    obtain ⟨col', m1, m2, m3, m4⟩ := ih hn _ hc' fun j hj => by
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (by rw [← e]; exact hj))]; exact ho j (List.mem_cons_of_mem _ hj)
    refine ⟨col', ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_cons, List.foldl_append, k1, m1]
    · intro j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · rw [m3 _ hi, Function.update_self]
      · exact m2 j hj
    · intro j hj
      rw [List.mem_cons, not_or] at hj
      rw [m3 j hj.2, Function.update_of_ne hj.1]
    · rw [List.flatMap_cons]
      exact k2.append (by rw [k1]; exact m4)

/-- All robots. -/
def all7 : List (Fin 7) := [0, 1, 2, 3, 4, 5, 6]

/-- A stage of all robots. -/
theorem stage_all {old new : Fin 7 → Col} {Q : LState 7 Col → Prop}
    (hQ : ∀ col f, (∀ j, col j = old j ∨ col j = new j) → Q ⟨s0, col, f⟩)
    (h : ∀ col i, (∀ j, col j = old j ∨ col j = new j) → col i = old i →
      (T (ob col i)).1 = new i ∧ ((T (ob col i)).2 = s0 i ∨ I i)) :
    (all7.flatMap cyc).foldl (estep I T) (rest old) = rest new ∧
      Along I T Q (rest old) (all7.flatMap cyc) := by
  obtain ⟨col', h1, h2, -, h4⟩ := stage hQ h all7 (by decide) old (fun _ => .inl rfl) fun _ _ => rfl
  have : col' = new := funext fun j => h2 j (by revert j; decide)
  rw [this] at h1
  exact ⟨h1, h4⟩

variable {sel : Selector} {μ : Factor sel} {ρ : StableRule}

theorem Outputs.none (hT : Outputs μ ρ T) {x : Obs} {c : Col} (h : rule x = (c, none)) :
    T x = (c, x.1) := by
  have h1 := (hT x).1
  unfold Table at h1
  rw [h] at h1
  exact h1

theorem Outputs.centre (hT : Outputs μ ρ T) {x : Obs} (h : rule x = (.cm, some .centre))
    (ho : HasOther x) : (T x).1 = .cm := by
  have h1 := (hT x).1
  unfold Table at h1
  rw [h] at h1
  exact (h1.1 (exists_free_hop μ ρ ho).2).1

/-- The colours after the start phase, before the centre has looked. -/
def colM (i : Fin 7) : Col := if i = 0 then .cm else .nf

/-- The colours when the level of the first perpendicular hop begins. -/
def colN (i : Fin 7) : Col := if i = 0 then .c 0 else .nf

/-- The events up to the first perpendicular hop. -/
def evA : List (Ev 7 P) := all7.flatMap cyc ++ (all7.flatMap cyc ++ (all7.flatMap cyc ++ cyc 0))

/-- **The first part of the run**: OFF, N1, N2, then the centre CM, C0 and the others NF; nobody moves. -/
theorem partA (hT : Outputs μ ρ T) {Q : LState 7 Col → Prop}
    (hQ : ∀ col f, (∀ j, col j ≠ .lm) → Q ⟨s0, col, f⟩) :
    evA.foldl (estep Dead T) (rest fun _ => .off) = rest colN ∧
      Along Dead T Q (rest fun _ => .off) evA := by
  have inj : ∀ col : Fin 7 → Col, Function.Injective fun j => ((s0 j, col j) : P × Col).1 := fun _ => s0_injective
  obtain ⟨a1, a2⟩ := stage_all (I := Dead) (T := T) (Q := Q) (old := fun _ => .off) (new := fun _ => .n1)
    (fun col f h => hQ col f fun j => by rcases h j with e | e <;> rw [e] <;> decide) (by
      intro col i h hi
      have := hT.none (rule_off (x := ob col i) hi
        (noFree_of (inj col) fun j => by rcases h j with e | e <;> simp only [e] <;> rfl)
        (not_lineView col i)
        (not_sees_col (inj col) fun j => by rcases h j with e | e <;> simp only [e] <;> decide))
      rw [this]; exact ⟨rfl, .inl rfl⟩)
  obtain ⟨b1, b2⟩ := stage_all (I := Dead) (T := T) (Q := Q) (old := fun _ => .n1) (new := fun _ => .n2)
    (fun col f h => hQ col f fun j => by rcases h j with e | e <;> rw [e] <;> decide) (by
      intro col i h hi
      have := hT.none (rule_n1 (x := ob col i) hi
        (noFree_of (inj col) fun j => by rcases h j with e | e <;> simp only [e] <;> rfl)
        (not_lineView col i)
        (allSeen_of (inj col) fun j => by rcases h j with e | e <;> simp only [e] <;> decide))
      rw [this]; exact ⟨rfl, .inl rfl⟩)
  have hM : ∀ j, colM j = .cm ∨ colM j = .nf := by decide
  obtain ⟨c1, c2⟩ := stage_all (I := Dead) (T := T) (Q := Q) (old := fun _ => .n2) (new := colM)
    (fun col f h => hQ col f fun j => by
      rcases h j with e | e
      · rw [e]; decide
      · rw [e]; rcases hM j with e | e <;> rw [e] <;> decide) (by
      intro col i h hi
      have h' : ∀ j, col j = .n2 ∨ col j = .cm ∨ col j = .nf := fun j =>
        (h j).imp_right fun e => by rw [e]; exact hM j
      have := rule_n2 (x := ob col i) hi
        (noFree_of (inj col) fun j => by rcases h' j with e | e | e <;> simp only [e] <;> rfl)
        (allSeen_of (inj col) fun j => by rcases h' j with e | e | e <;> simp only [e] <;> decide)
      by_cases h0 : i = 0
      · subst h0
        rw [ite_eq_left (facing0 col)] at this
        exact ⟨hT.centre this (hasOther0 col), .inr (.inl rfl)⟩
      · rw [ite_eq_right (not_facing col h0)] at this
        rw [hT.none this]
        exact ⟨by simp [colM, h0], .inl rfl⟩)
  have hd := hT.none (rule_cm (x := ob colM 0) rfl
    (noFree_of (inj colM) fun j => by rcases hM j with e | e <;> simp only [e] <;> rfl) (facing0 colM))
  have hu : Function.update colM 0 (.c 0) = colN := by
    funext j; by_cases h : j = 0
    · subst h; simp [colN]
    · simp [colN, colM, h]
  have hN : ∀ j, colN j ≠ .lm := by decide
  obtain ⟨d1, d2⟩ := cyc_rest (I := Dead) (T := T) (Q := Q) (col := colM) (i := 0) (c := .c 0)
    (congrArg Prod.fst hd) (.inl (congrArg Prod.snd hd))
    (fun f => hQ _ f fun j => by rcases hM j with e | e <;> rw [e] <;> decide)
    (fun f => by rw [hu]; exact hQ _ f hN)
  rw [hu] at d1
  refine ⟨?_, a2.append (by rw [a1]; exact b2.append (by rw [b1]; exact c2.append (by rw [c1]; exact d2)))⟩
  unfold evA
  rw [List.foldl_append, a1, List.foldl_append, b1, List.foldl_append, c1, d1]

end Prefix

/-! ## The level that cannot be cut -/

section Cut

variable {sel : Selector} (μ : Factor sel)

/-- A point of the plane. -/
def pt2 (x y : ℝ) : P := !₂[x, y]

theorem s0_1 : s0 1 = pt2 2 0 := by simp [s0, ip, cexInt, pt2]
theorem s0_2 : s0 2 = pt2 5 0 := by simp [s0, ip, cexInt, pt2]
theorem s0_3 : s0 3 = pt2 (-3) 0 := by simp [s0, ip, cexInt, pt2]
theorem s0_0 : s0 0 = pt2 0 0 := by simp [s0, ip, cexInt, pt2]

/-- The first snapshot, with the centre at C0. -/
def snapN : Fin 7 → P × Col := fun j => (s0 j, colN j)

/-- How far `b` goes: so far that `b'` can reach the line through its point and the centre. -/
def hgt : ℝ := min (hopLen μ (obs snapN 1)) (2 / 3 * hopLen μ (obs snapN 3))

/-- The positions when `z` looks. -/
def posB : Config 7 := Function.update s0 1 (pt2 2 (hgt μ))

/-- The colours when `z` looks. -/
def colB : Fin 7 → Col := Function.update colN 1 .vm

/-- The snapshot of `z`. -/
def snapB : Fin 7 → P × Col := fun j => (posB μ j, colB j)

/-- The length of the hop of `z`. -/
def lenZ : ℝ := hopLen μ (obs (snapB μ) 2)

theorem level_of {cf : Fin 7 → P × Col} (hinj : Function.Injective fun j => (cf j).1) {i : Fin 7}
    (h0 : i ≠ 0) (hs : SeesOpaque (fun j => (cf j).1) i 0) (hc : (cf 0).2 = .c 0)
    (he : (cf 0).1 1 = (cf i).1 1) : Level (obs cf i) ∧ cf 0 ∈ oth (obs cf i) := by
  have := (mem_oth hinj).2 ⟨0, h0.symm, hs, rfl⟩
  exact ⟨⟨_, this, .inr (.inr (.inr ⟨0, hc⟩)), he⟩, this⟩

/-- What a robot with colour NF does that sees the centre at C0. -/
theorem nf_hop {ρ : StableRule} {T : Obs → Col × P} (hT : Outputs μ ρ T) {cf : Fin 7 → P × Col}
    (hinj : Function.Injective fun j => (cf j).1) {i : Fin 7}
    (h0 : i ≠ 0) (hs : SeesOpaque (fun j => (cf j).1) i 0) (hc : (cf 0).2 = .c 0)
    (he : (cf 0).1 1 = (cf i).1 1) (hi : (cf i).2 = .nf)
    (hcol : ∀ j, (cf j).2 = .c 0 ∨ (cf j).2 = .nf ∨ (cf j).2 = .vm) :
    T (obs cf i) = (.vm, (cf i).1 + hopLen μ (obs cf i) • side (obs cf i)) ∧
      0 < hopLen μ (obs cf i) := by
  obtain ⟨hL, hm⟩ := level_of hinj h0 hs hc he
  have hn : ∀ c, c ≠ .c 0 → c ≠ .nf → c ≠ .vm → ¬ Sees (obs cf i) c := fun c h1 h2 h3 =>
    not_sees_col hinj fun j => by
      rcases hcol j with e | e | e <;> rw [e]
      · exact h1.symm
      · exact h2.symm
      · exact h3.symm
  have hr := rule_nf (x := obs cf i) hi
    (noFree_of hinj fun j => by rcases hcol j with e | e | e <;> rw [e] <;> rfl)
    (hn _ (by decide) (by decide) (by decide)) (hn _ (by decide) (by decide) (by decide))
    (hn _ (by decide) (by decide) (by decide)) ⟨0, _, hm, hc⟩
  have := (hT (obs cf i)).2 (by rw [hr]) hL
  rw [hr] at this
  exact ⟨this, (hopLen_spec μ hm).2⟩

theorem side_pos {x : Obs} (h : 0 < x.1 0) : side x = pt2 0 1 := by unfold side; rw [ite_eq_left h]; rfl
theorem side_neg {x : Obs} (h : x.1 0 < 0) : side x = pt2 0 (-1) := by
  unfold side; rw [ite_eq_right (not_lt.2 h.le)]; rfl

theorem pt2_add (a b t s : ℝ) : pt2 a b + t • pt2 0 s = pt2 a (b + t * s) := by
  ext m; fin_cases m <;> simp [pt2]

theorem mem_seg {a t d s : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ d) (hd : 0 < d) :
    pt2 a (t * s) ∈ segment ℝ (pt2 a 0) (pt2 a (d * s)) := by
  refine ⟨1 - t / d, t / d, by rw [sub_nonneg, div_le_one hd]; exact h1, by positivity, by ring, ?_⟩
  ext m; fin_cases m
  · simp [pt2]; ring
  · simp [pt2]; field_simp

theorem snapN_inj : Function.Injective fun j => (snapN j).1 := s0_injective

theorem colN_cases (j : Fin 7) : colN j = .c 0 ∨ colN j = .nf ∨ colN j = .vm := by revert j; decide

theorem colB_cases (j : Fin 7) : colB j = .c 0 ∨ colB j = .nf ∨ colB j = .vm := by
  unfold colB
  by_cases h : j = 1
  · subst h; simp
  · rw [Function.update_of_ne h]; exact colN_cases j

theorem out_b {ρ : StableRule} {T : Obs → Col × P} (hT : Outputs μ ρ T) :
    T (obs snapN 1) = (.vm, pt2 2 (hopLen μ (obs snapN 1) * 1)) ∧ 0 < hopLen μ (obs snapN 1) := by
  have := nf_hop μ hT snapN_inj (i := 1) (by decide)
    (sees0.2 (by decide +kernel)) rfl (by simp [snapN, s0_0, s0_1, pt2]) rfl colN_cases
  refine ⟨this.1.trans ?_, this.2⟩
  have e : (snapN 1).1 = pt2 2 0 := s0_1
  rw [side_pos (by change 0 < (snapN 1).1 0; rw [e]; simp [pt2]), e, pt2_add, zero_add]

theorem out_b' {ρ : StableRule} {T : Obs → Col × P} (hT : Outputs μ ρ T) :
    T (obs snapN 3) = (.vm, pt2 (-3) (hopLen μ (obs snapN 3) * -1)) ∧ 0 < hopLen μ (obs snapN 3) := by
  have := nf_hop μ hT snapN_inj (i := 3) (by decide)
    (sees0.2 (by decide +kernel)) rfl (by simp [snapN, s0_0, s0_3, pt2]) rfl colN_cases
  refine ⟨this.1.trans ?_, this.2⟩
  have e : (snapN 3).1 = pt2 (-3) 0 := s0_3
  rw [side_neg (by change (snapN 3).1 0 < 0; rw [e]; simp [pt2]), e, pt2_add, zero_add]

theorem exists_outputs (ρ : StableRule) : ∃ T, Outputs μ ρ T := by
  choose T hT using exists_output μ ρ
  exact ⟨T, hT⟩

theorem hgt_pos : 0 < hgt μ := by
  obtain ⟨ρ⟩ := stableDirStmt
  obtain ⟨T, hT⟩ := exists_outputs μ ρ
  exact lt_min (out_b μ hT).2 (mul_pos (by norm_num) (out_b' μ hT).2)

theorem posB_1 : posB μ 1 = pt2 2 (hgt μ) := Function.update_self _ _ _
theorem posB_ne {j : Fin 7} (h : j ≠ 1) : posB μ j = s0 j := Function.update_of_ne h _ _

theorem posB_inj : Function.Injective (posB μ) := by
  have key : ∀ j, j ≠ 1 → pt2 2 (hgt μ) ≠ s0 j := by
    intro j hj e
    have h : ∀ j : Fin 7, j ≠ 1 → (cexInt j).1 ≠ 2 := by decide
    have e0 := congrArg (fun p : P => p 0) e
    simp only [pt2, s0, ip, Matrix.cons_val_zero] at e0
    exact h j hj (by exact_mod_cast e0.symm)
  intro i j h
  by_cases hi : i = 1 <;> by_cases hj : j = 1
  · rw [hi, hj]
  · subst hi; rw [posB_1, posB_ne μ hj] at h; exact absurd h (key j hj)
  · subst hj; rw [posB_1, posB_ne μ hi] at h; exact absurd h.symm (key i hi)
  · rw [posB_ne μ hi, posB_ne μ hj] at h; exact s0_injective h

/-- **`z` sees the centre once `b` has moved.** -/
theorem z_sees : SeesOpaque (posB μ) 2 0 := by
  intro l h2 h0 hm
  rw [posB_ne μ (by decide), posB_ne μ (by decide), s0_2, s0_0] at hm
  obtain ⟨x, y, hx, hy, hxy, e⟩ := hm
  have e0 := congrArg (fun p : P => p 0) e
  have e1 := congrArg (fun p : P => p 1) e
  simp only [pt2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero] at e0 e1
  by_cases h : l = 1
  · subst h
    rw [posB_1] at e1
    simp only [pt2, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e1
    exact (hgt_pos μ).ne e1
  · rw [posB_ne μ h] at e0 e1
    have g : ∀ l : Fin 7, l ≠ 0 → l ≠ 1 → l ≠ 2 → (cexInt l).2 ≠ 0 ∨ (cexInt l).1 ≤ 0 := by decide
    simp only [s0, ip, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e0 e1
    rcases g l h0 h h2 with g | g
    · exact g (by exact_mod_cast e1.symm)
    · have : ((cexInt l).1 : ℝ) ≤ 0 := by exact_mod_cast g
      linarith

/-- `z` does not see the centre at the start. -/
theorem z_hidden : ¬ SeesOpaque s0 2 0 := by
  rw [sees0]; decide +kernel

theorem out_z {ρ : StableRule} {T : Obs → Col × P} (hT : Outputs μ ρ T) :
    T (obs (snapB μ) 2) = (.vm, pt2 5 (lenZ μ * 1)) ∧ 0 < lenZ μ := by
  have e : (snapB μ 2).1 = pt2 5 0 := (posB_ne μ (by decide)).trans s0_2
  have e' : (snapB μ 0).1 = pt2 0 0 := (posB_ne μ (by decide)).trans s0_0
  have := nf_hop μ hT (cf := snapB μ) (posB_inj μ) (i := 2) (by decide)
    (z_sees μ) (by simp [snapB, colB, colN]) (by rw [e, e']; simp [pt2]) (by simp [snapB, colB, colN]) colB_cases
  refine ⟨this.1.trans ?_, this.2⟩
  rw [side_pos (by change 0 < (snapB μ 2).1 0; rw [e]; simp [pt2]), e, pt2_add, zero_add]
  rfl

/-- The point at which `b'` stands at the end, on the line through `b` and the centre. -/
def endB' : P := pt2 (-3) (3 / 2 * hgt μ * -1)

/-- The events from the first perpendicular hop on, without the last one. -/
def evB : List (Ev 7 P) := [.look 1, .look 3, .compute 1, .progress 1 (pt2 2 (hgt μ)), .look 2, .compute 2,
  .arrive 2, .compute 3]

/-- What is known before `b'` moves: nobody shows LM, and either all are at the start, or `b` has moved
and the centre and `b'` have not. -/
def Before (s : LState 7 Col) : Prop := (∀ j, s.col j ≠ .lm) ∧
  (s.pos = s0 ∨ (s.pos 0 = s0 0 ∧ s.pos 3 = s0 3 ∧ s.pos 1 = pt2 2 (hgt μ)))

/-- No robot shows a colour of the start phase, or holds a snapshot with such an own colour. -/
def LateSt (s : LState 7 Col) : Prop :=
  ∀ i, Late (s.col i) ∧ ∀ cf, s.ph i = .looked cf → Late (cf i).2

/-- **The second part of the run.** -/
theorem partB {ρ : StableRule} {T : Obs → Col × P} (hT : Outputs μ ρ T) :
    Along Dead T (Before μ) (rest colN) (evB μ) ∧
      ∃ s, (evB μ).foldl (estep Dead T) (rest colN) = s ∧ LateSt s ∧
        s.pos 0 = s0 0 ∧ s.pos 1 = pt2 2 (hgt μ) ∧ s.pos 2 = pt2 5 (lenZ μ * 1) ∧ s.pos 3 = s0 3 ∧
        s.ph 3 = .moving (pt2 (-3) (hopLen μ (obs snapN 3) * -1)) := by
  obtain ⟨o1, l1⟩ := out_b μ hT
  obtain ⟨o3, l3⟩ := out_b' μ hT
  obtain ⟨o2, l2⟩ := out_z μ hT
  have hh := hgt_pos μ
  have d1 : ¬ Dead 1 := by unfold Dead; decide
  have d2 : ¬ Dead 2 := by unfold Dead; decide
  let f0 : Fin 7 → LPhase 7 Col := fun _ => .idle
  let f1 := Function.update f0 1 (.looked snapN)
  let f2 := Function.update f1 3 (.looked snapN)
  let f3 := Function.update f2 1 (.moving (pt2 2 (hopLen μ (obs snapN 1) * 1)))
  let f5 := Function.update f3 2 (.looked (snapB μ))
  let f6 := Function.update f5 2 (.moving (pt2 5 (lenZ μ * 1)))
  let f7 := Function.update f6 2 .idle
  let f8 := Function.update f7 3 (.moving (pt2 (-3) (hopLen μ (obs snapN 3) * -1)))
  let c6 := Function.update colB 2 .vm
  let c8 := Function.update c6 3 .vm
  let p7 := Function.update (posB μ) 2 (pt2 5 (lenZ μ * 1))
  have e1 : estep Dead T (rest colN) (.look 1) = ⟨s0, colN, f1⟩ := estep_look rfl
  have e2 : estep Dead T ⟨s0, colN, f1⟩ (.look 3) = ⟨s0, colN, f2⟩ := estep_look (by simp [f1, f0])
  have e3 : estep Dead T ⟨s0, colN, f2⟩ (.compute 1) = ⟨s0, colB, f3⟩ := by
    refine (estep_compute (cf := snapN) (by simp [f2, f1])).trans ?_
    rw [o1]; rfl
  have e4 : estep Dead T ⟨s0, colB, f3⟩ (.progress 1 (pt2 2 (hgt μ))) = ⟨posB μ, colB, f3⟩ := by
    refine estep_progress (y := pt2 2 (hopLen μ (obs snapN 1) * 1)) (by simp [f3]) d1 ?_
    have := mem_seg (a := 2) (s := 1) hh.le (min_le_left (hopLen μ (obs snapN 1)) _) l1
    rw [mul_one (hgt μ)] at this
    change _ ∈ segment ℝ (s0 1) _
    rw [s0_1]; exact this
  have e5 : estep Dead T ⟨posB μ, colB, f3⟩ (.look 2) = ⟨posB μ, colB, f5⟩ :=
    estep_look (by simp [f3, f2, f1, f0])
  have e6 : estep Dead T ⟨posB μ, colB, f5⟩ (.compute 2) = ⟨posB μ, c6, f6⟩ := by
    refine (estep_compute (cf := snapB μ) (by simp [f5])).trans ?_
    rw [o2]
  have e7 : estep Dead T ⟨posB μ, c6, f6⟩ (.arrive 2) = ⟨p7, c6, f7⟩ := by
    refine (estep_arrive (y := pt2 5 (lenZ μ * 1)) (by simp [f6])).trans ?_
    rw [ite_eq_right d2]
  have e8 : estep Dead T ⟨p7, c6, f7⟩ (.compute 3) = ⟨p7, c8, f8⟩ := by
    refine (estep_compute (cf := snapN) (by simp [f7, f6, f5, f3, f2])).trans ?_
    rw [o3]
  have nN : ∀ j, colN j ≠ .lm := by decide
  have up : ∀ (c : Fin 7 → Col) i, (∀ j, c j ≠ .lm) → ∀ j, Function.update c i .vm j ≠ .lm := by
    intro c i h j
    by_cases e : j = i
    · subst e; simp
    · rw [Function.update_of_ne e]; exact h j
  have nB : ∀ j, colB j ≠ .lm := up _ _ nN
  have n6 : ∀ j, c6 j ≠ .lm := up _ _ nB
  have n8 : ∀ j, c8 j ≠ .lm := up _ _ n6
  have b1 : posB μ 0 = s0 0 ∧ posB μ 3 = s0 3 ∧ posB μ 1 = pt2 2 (hgt μ) :=
    ⟨posB_ne μ (by decide), posB_ne μ (by decide), posB_1 μ⟩
  have b2 : p7 0 = s0 0 ∧ p7 3 = s0 3 ∧ p7 1 = pt2 2 (hgt μ) :=
    ⟨(Function.update_of_ne (by decide) _ _).trans b1.1, (Function.update_of_ne (by decide) _ _).trans b1.2.1,
      (Function.update_of_ne (by decide) _ _).trans b1.2.2⟩
  constructor
  · unfold evB
    refine ⟨⟨nN, .inl rfl⟩, ?_⟩
    rw [e1]; refine ⟨⟨nN, .inl rfl⟩, ?_⟩
    rw [e2]; refine ⟨⟨nN, .inl rfl⟩, ?_⟩
    rw [e3]; refine ⟨⟨nB, .inl rfl⟩, ?_⟩
    rw [e4]; refine ⟨⟨nB, .inr b1⟩, ?_⟩
    rw [e5]; refine ⟨⟨nB, .inr b1⟩, ?_⟩
    rw [e6]; refine ⟨⟨n6, .inr b1⟩, ?_⟩
    rw [e7]; refine ⟨⟨n6, .inr b2⟩, ?_⟩
    rw [e8]; exact ⟨n8, .inr b2⟩
  · refine ⟨⟨p7, c8, f8⟩, ?_, ?_, b2.1, b2.2.2, (Function.update_self _ _ _ : p7 2 = _), b2.2.1,
      (Function.update_self _ _ _ : f8 3 = _)⟩
    · unfold evB
      simp only [List.foldl_cons, List.foldl_nil]
      rw [e1, e2, e3, e4, e5, e6, e7, e8]
    · have lN : ∀ j, Late (colN j) := by unfold Late; decide
      have lu : ∀ (c : Fin 7 → Col) i, (∀ j, Late (c j)) → ∀ j, Late (Function.update c i .vm j) := by
        intro c i h j
        by_cases e : j = i
        · subst e; rw [Function.update_self]; unfold Late; decide
        · rw [Function.update_of_ne e]; exact h j
      refine fun i => ⟨lu _ _ (lu _ _ (lu _ _ lN)) i, fun cf h => ?_⟩
      exfalso
      revert h
      fin_cases i <;> simp [f8, f7, f6, f5, f3, f2, f1, f0]

end Cut

/-! ## The run -/

section TheRun

variable {sel : Selector} (μ : Factor sel)

/-- The events after the prefix: one robot after the other makes a full cycle, for ever. -/
def evR (n : ℕ) : Ev 7 P :=
  if n % 3 = 0 then .look ⟨n / 3 % 7, Nat.mod_lt _ (by norm_num)⟩
  else if n % 3 = 1 then .compute ⟨n / 3 % 7, Nat.mod_lt _ (by norm_num)⟩
  else .arrive ⟨n / 3 % 7, Nat.mod_lt _ (by norm_num)⟩

/-- The first 75 events; in the last one `b'` reaches the line through `b` and the centre. -/
def evP : List (Ev 7 P) := (evA ++ evB μ) ++ [.progress 3 (endB' μ)]

theorem length_AB : (evA ++ evB μ).length = 74 := rfl

/-- The events of the run. -/
def evs (t : ℕ) : Ev 7 P := if h : t < 75 then (evP μ)[t]'h else evR (t - 75)

/-- The faults: all robots except `z`; `b` and `b'` from time 75 on, the others from the beginning. -/
def flt : MobilityData 7 := ⟨{2}ᶜ, fun i => if i = 1 ∨ i = 3 then 75 else 0⟩

theorem immobile_iff {t : ℕ} (ht : t < 75) : flt.Immobile t = Dead := by
  funext i
  have hd : Dead i ↔ i ≠ 2 ∧ i ≠ 1 ∧ i ≠ 3 := by revert i; unfold Dead; decide
  refine propext ⟨fun h => hd.2 ⟨h.1, ?_⟩, fun h => ⟨(hd.1 h).1, ?_⟩⟩
  · have h2 := h.2
    simp only [flt] at h2
    by_contra hn
    rw [ite_eq_left (by tauto)] at h2
    omega
  · have := hd.1 h
    simp only [flt]
    rw [ite_eq_right (by tauto)]
    exact Nat.zero_le _

/-- During the first 75 events the machine folds over the list of events. -/
theorem states_prefix (T : Obs → Col × P) (s : LState 7 Col) : ∀ t ≤ 75,
    states flt T (evs μ) s t = ((evP μ).take t).foldl (estep Dead T) s := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have h75 : t < 75 := ht
    have hl : t < (evP μ).length := h75
    rw [List.take_succ_eq_append_getElem hl, List.foldl_append, ← ih h75.le]
    have he : evs μ t = (evP μ)[t]'hl := by unfold evs; exact dite_eq_left h75
    show estep (flt.Immobile t) T _ (evs μ t) = estep Dead T _ _
    rw [immobile_iff h75, he]

/-- The late colours are kept. -/
theorem lateSt_step {ρ : StableRule} {T : Obs → Col × P} (hT : Outputs μ ρ T) {I : Fin 7 → Prop}
    {s : LState 7 Col} (h : LateSt s) (e : Ev 7 P) : LateSt (estep I T s e) := by
  have phU : ∀ (p : Config 7) (c : Fin 7 → Col) (i : Fin 7) (v : LPhase 7 Col), (∀ j, Late (c j)) →
      (∀ cf, v = .looked cf → Late (cf i).2) → LateSt ⟨p, c, Function.update s.ph i v⟩ := by
    intro p c i v hc hv j
    refine ⟨hc j, fun cf hj => ?_⟩
    change Function.update s.ph i v j = _ at hj
    by_cases e : j = i
    · subst e; rw [Function.update_self] at hj; exact hv cf hj
    · rw [Function.update_of_ne e] at hj; exact (h j).2 cf hj
  cases e with
  | idle => exact h
  | look i =>
    cases hp : s.ph i with
    | idle =>
      rw [estep_look hp]
      exact phU _ _ _ _ (fun j => (h j).1) fun cf hc => by cases hc; exact (h i).1
    | looked cf => simp only [estep, hp]; exact h
    | moving y => simp only [estep, hp]; exact h
  | compute i =>
    cases hp : s.ph i with
    | idle => simp only [estep, hp]; exact h
    | looked cf =>
      rw [estep_compute hp]
      refine phU _ _ _ _ (fun j => ?_) fun cf hc => by cases hc
      by_cases e : j = i
      · subst e; rw [Function.update_self]
        exact late_table (x := obs cf j) ((h j).2 cf hp) (hT _).1
      · rw [Function.update_of_ne e]; exact (h j).1
    | moving y => simp only [estep, hp]; exact h
  | progress i q =>
    cases hp : s.ph i with
    | idle => simp only [estep, hp]; exact h
    | looked cf => simp only [estep, hp]; exact h
    | moving y => simp only [estep, hp]; split_ifs <;> exact h
  | arrive i =>
    cases hp : s.ph i with
    | idle => simp only [estep, hp]; exact h
    | looked cf => simp only [estep, hp]; exact h
    | moving y =>
      rw [estep_arrive hp]
      exact phU _ _ _ _ (fun j => (h j).1) fun cf hc => by cases hc

/-- **The run in the machine**: until `b'` moves the state is as in `Before`; at time 75 all three robots
have moved; LM never appears. -/
theorem states_facts {ρ : StableRule} {T : Obs → Col × P} (hT : Outputs μ ρ T) :
    (∀ t < 75, Before μ (states flt T (evs μ) (rest fun _ => .off) t)) ∧
    ((states flt T (evs μ) (rest fun _ => .off) 75).pos 0 = s0 0 ∧
      (states flt T (evs μ) (rest fun _ => .off) 75).pos 1 = pt2 2 (hgt μ) ∧
      (states flt T (evs μ) (rest fun _ => .off) 75).pos 2 = pt2 5 (lenZ μ * 1) ∧
      (states flt T (evs μ) (rest fun _ => .off) 75).pos 3 = endB' μ) ∧
    ∀ t i, (states flt T (evs μ) (rest fun _ => .off) t).col i ≠ .lm := by
  obtain ⟨a1, a2⟩ := partA hT (Q := Before μ) fun col f h => ⟨h, .inl rfl⟩
  obtain ⟨b1, s, b2, b3, b4, b5, b6, b7, b8⟩ := partB μ hT
  have al : Along Dead T (Before μ) (rest fun _ => .off) (evA ++ evB μ) :=
    a2.append (by rw [a1]; exact b1)
  have h74 : (evA ++ evB μ).foldl (estep Dead T) (rest fun _ => .off) = s := by
    rw [List.foldl_append, a1, b2]
  have pre : ∀ t < 75, Before μ (states flt T (evs μ) (rest fun _ => .off) t) := by
    intro t ht
    rw [states_prefix μ T _ t ht.le]
    have e : (evP μ).take t = (evA ++ evB μ).take t :=
      List.take_append_of_le_length (by rw [length_AB]; omega)
    rw [e]
    exact al.get t
  have l3 := (out_b' μ hT).2
  have hh := hgt_pos μ
  have e75 : states flt T (evs μ) (rest fun _ => .off) 75 =
      ⟨Function.update s.pos 3 (endB' μ), s.col, s.ph⟩ := by
    rw [states_prefix μ T _ 75 le_rfl, List.take_of_length_le (l := evP μ) (i := 75) (le_of_eq rfl)]
    unfold evP
    rw [List.foldl_append, h74]
    refine estep_progress (T := T) b8 (by unfold Dead; decide) ?_
    rw [b7, s0_3]
    refine mem_seg (by linarith) ?_ l3
    have := min_le_right (hopLen μ (obs snapN 1)) (2 / 3 * hopLen μ (obs snapN 3))
    change hgt μ ≤ _ at this
    linarith
  have late : ∀ t ≥ 75, LateSt (states flt T (evs μ) (rest fun _ => .off) t) := by
    intro t ht
    induction ht with
    | refl => rw [e75]; exact b3
    | step _ ih => exact lateSt_step μ hT ih _
  refine ⟨pre, ?_, fun t i => ?_⟩
  · rw [e75]
    have w : ∀ j, j ≠ 3 → Function.update s.pos 3 (endB' μ) j = s.pos j := fun j h =>
      Function.update_of_ne h _ _
    exact ⟨(w 0 (by decide)).trans b4, (w 1 (by decide)).trans b5, (w 2 (by decide)).trans b6,
      (Function.update_self _ _ _ : Function.update s.pos 3 (endB' μ) 3 = _)⟩
  · rcases Nat.lt_or_ge t 75 with h | h
    · exact (pre t h).1 i
    · exact (late t h i).1.2.1

/-- After a Look and a Compute a robot is moving, whatever its phase was. -/
theorem moving_after {k : ℕ} {I I' : Fin k → Prop} {T : Obs → Col × P} (s : LState k Col) (i : Fin k) :
    ∃ y, (estep I' T (estep I T s (.look i)) (.compute i)).ph i = .moving y := by
  cases hp : s.ph i with
  | idle =>
    have h1 : estep I T s (.look i) = ⟨s.pos, s.col, Function.update s.ph i (.looked s.snap)⟩ := by
      simp only [estep, hp]
    rw [h1]
    simp only [estep, Function.update_self]
    exact ⟨_, rfl⟩
  | looked cf =>
    have h1 : estep I T s (.look i) = s := by simp only [estep, hp]
    rw [h1]
    simp only [estep, hp, Function.update_self]
    exact ⟨_, rfl⟩
  | moving y =>
    have h1 : estep I T s (.look i) = s := by simp only [estep, hp]
    rw [h1]
    simp only [estep, hp]
    exact ⟨_, rfl⟩

theorem evs_late (m : ℕ) (i : Fin 7) : evs μ (75 + (21 * m + 3 * i)) = .look i ∧
    evs μ (75 + (21 * m + 3 * i) + 1) = .compute i ∧ evs μ (75 + (21 * m + 3 * i) + 2) = .arrive i := by
  have hi := i.isLt
  have f : ∀ n, n / 3 % 7 = (i : ℕ) → (⟨n / 3 % 7, Nat.mod_lt _ (by norm_num)⟩ : Fin 7) = i :=
    fun n h => Fin.ext h
  refine ⟨?_, ?_, ?_⟩
  · unfold evs evR
    rw [dite_eq_right (by omega), ite_eq_left (by omega), f _ (by omega)]
  · unfold evs evR
    rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), f _ (by omega)]
  · unfold evs evR
    rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), f _ (by omega)]

/-- **The run exists in the model**: it is admitted, and its positions and colours are those of the
machine. -/
theorem exists_run {T : Obs → Col × P} {u : PlaneUniformProgram axes_mobility_async} {ι : Col ≃ Fin u.c}
    (hi : u.initLight = ι .off) (hC : Computes ((u.run 7).at 0) ι T) :
    ∃ r : PlaneMobilityRun axes_mobility_async ((u.run 7).at 0),
      MobilityAdmitted parts_mobility_async axes_mobility_async
        (PlaneInstance.initialConf axes_mobility_async ((u.run 7).at 0) rfl ⟨s0, 0⟩) r ∧
      (∀ t, r.posAt t = (states flt T (evs μ) (rest fun _ => .off) t).pos) ∧
      (∀ t i, colAt (alg := (u.run 7).at 0) ι r t i = (states flt T (evs μ) (rest fun _ => .off) t).col i) ∧
      ∀ t i, Dead i → r.posAt t i = s0 i := by
  let r : PlaneMobilityRun axes_mobility_async ((u.run 7).at 0) :=
    { c₀ := PlaneInstance.initialConf axes_mobility_async ((u.run 7).at 0) rfl ⟨s0, 0⟩
      ev := evs μ
      adv := fun _ => Compose.compassAdv 7
      data := flt }
  have h0 : absS (alg := (u.run 7).at 0) ι (r.state 0) = rest fun _ => .off := by
    refine mk_congr rfl ?_ rfl
    funext i
    show ι.symm u.initLight = .off
    rw [hi, Equiv.symm_apply_apply]
  have hS : ∀ t, absS (alg := (u.run 7).at 0) ι (r.state t) =
      states flt T (evs μ) (rest fun _ => .off) t := fun t =>
    ((abs_run hC r (fun _ => rfl) t).1).trans (by rw [h0])
  have hp : ∀ t, r.posAt t = (states flt T (evs μ) (rest fun _ => .off) t).pos := fun t =>
    congrArg LState.pos (hS t)
  have hp0 : r.posAt 0 = s0 := hp 0
  refine ⟨r, ⟨rfl, ?_, ?_, not_excluded hp0 _, ?_⟩, hp, fun t i => congrFun (congrArg LState.col (hS t)) i, ?_⟩
  · exact fun _ _ => Compose.framesOf_compassFrame_mem axes_mobility_async.frames
  · have h1 : (({2}ᶜ : Set (Fin 7))).ncard < (Set.univ : Set (Fin 7)).ncard := by
      refine Set.ncard_lt_ncard (Set.ssubset_univ_iff.2 fun e => ?_)
      have h3 : (2 : Fin 7) ∈ ({2}ᶜ : Set (Fin 7)) := e ▸ Set.mem_univ _
      simp at h3
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
    exact h1
  · intro i N
    obtain ⟨e1, e2, e3⟩ := evs_late μ N i
    refine ⟨75 + (21 * N + 3 * i) + 2, by omega, e3, ?_⟩
    obtain ⟨y, hy⟩ := moving_after (I := flt.Immobile (75 + (21 * N + 3 * i)))
      (I' := flt.Immobile (75 + (21 * N + 3 * i) + 1)) (T := T)
      (states flt T (evs μ) (rest fun _ => .off) (75 + (21 * N + 3 * i))) i
    rw [← e1, ← e2] at hy
    have h2 : absPh (alg := (u.run 7).at 0) ι ((r.state (75 + (21 * N + 3 * i) + 2)).phase i) = .moving y :=
      (congrFun (congrArg LState.ph (hS _)) i).trans hy
    cases hq : (r.state (75 + (21 * N + 3 * i) + 2)).phase i with
    | idle => rw [hq] at h2; cases h2
    | looked a cf => rw [hq] at h2; cases h2
    | moving z => exact ⟨z, rfl⟩
  · intro t i hd
    have hi : i ≠ 2 ∧ ¬ (i = 1 ∨ i = 3) := by revert hd; revert i; unfold Dead; decide
    have hf : i ∈ r.data.faulty := hi.1
    have h0' : r.data.faultAt i = 0 := by
      show (if i = 1 ∨ i = 3 then 75 else 0) = 0
      rw [ite_eq_right hi.2]
    have h1 : r.posAt t i = r.posAt (r.data.faultAt i) i :=
      MRun.immobile hf t (by rw [h0']; exact Nat.zero_le t)
    rw [h1, h0', hp0]

end TheRun

/-! ## The result -/

theorem norm_pt2 (t : ℝ) (h : 0 < t) : ‖pt2 0 t‖ = t := by
  simp [pt2, EuclideanSpace.norm_eq, Real.sqrt_sq h.le]

theorem sbtw_end (h : ℝ) : Sbtw ℝ (pt2 2 h) (pt2 0 0) (pt2 (-3) (3 / 2 * h * -1)) := by
  refine sbtw_iff_opp.2 ⟨fun e => ?_, 3 / 2, by norm_num, ?_⟩
  · have := congrArg (fun p : P => p 0) e
    simp [pt2] at this
  · ext m; fin_cases m
    · simp [pt2]
    · simp [pt2]

/-- **The statement E is false for every selector and every factor**: with a suitable stable rule and a
suitable program there is an admitted run that is off the line from time 0 on and cannot be cut into
levels. -/
theorem exists_not_waiting {sel : Selector} (μ : Factor sel) : ∃ d : Design, ¬ d.Waiting := by
  obtain ⟨ρ₀⟩ := stableDirStmt
  have hz : 0 < lenZ μ := by
    obtain ⟨T, hT⟩ := exists_outputs μ ρ₀
    exact (out_z μ hT).2
  have he : 0 < min 1 (lenZ μ) := lt_min one_pos hz
  let ρ := scaleRule ρ₀ (min 1 (lenZ μ)) he (min_le_left _ _)
  obtain ⟨T, hT⟩ := exists_outputs μ ρ
  obtain ⟨u, ι, hi, hu⟩ := exists_program T
  let d : Design := ⟨sel, μ, ρ, u, ι, hi, fun F v c hc => by
    have := (hT (v.own, c, Finset.image (fun a : P × Fin u.c => (a.1, ι.symm a.2)) v.othersLights)).1
    rw [← hu F v c hc] at this
    exact this⟩
  refine ⟨d, fun hW => ?_⟩
  obtain ⟨r, hadm, hp, hc, hdead⟩ := exists_run μ hi (computes_of hu 7 0)
  obtain ⟨g1, ⟨p0, p1, p2, p3⟩, g3⟩ := states_facts μ hT
  have hoff : OffLine (alg := (d.u.run 7).at 0) d.ι r 0 := by
    refine ⟨fun i => ?_, fun t _ => ⟨⟨0, 5, 4, ?_⟩, fun i => ?_⟩⟩
    · have : colAt (alg := (d.u.run 7).at 0) d.ι r 0 i = .off := hc 0 i
      rw [this]; decide
    · rw [hdead t 0 (.inl rfl), hdead t 5 (.inr (.inr (.inl rfl))), hdead t 4 (.inr (.inl rfl))]
      simp [cr, wedge, s0, ip, cexInt]
    · have : colAt (alg := (d.u.run 7).at 0) d.ι r t i = _ := hc t i
      rw [this]; exact g3 t i
  obtain ⟨τ, h0, hcov, hmono, hL, -⟩ := hW 7 (by norm_num) ⟨s0, 0⟩ s0_injective r hadm (by norm_num) 0 hoff
  -- the level that contains time 75 and begins earlier
  have hex : ∃ h, 75 ≤ τ (h + 1) := (hcov 75 (Nat.zero_le _)).imp fun _ h => h.2
  obtain ⟨h, hlt, hle⟩ : ∃ h, τ h < 75 ∧ 75 ≤ τ (h + 1) := by
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    cases hf : Nat.find hex with
    | zero => rw [h0]; norm_num
    | succ m => exact not_le.1 (Nat.find_min hex (by rw [hf]; exact Nat.lt_succ_self m))
  have L := hL h 75 hlt.le hle
  rw [hp, hp] at L
  have hs : Sbtw ℝ ((states flt T (evs μ) (rest fun _ => .off) 75).pos 1)
      ((states flt T (evs μ) (rest fun _ => .off) 75).pos 0)
      ((states flt T (evs μ) (rest fun _ => .off) 75).pos 3) := by
    rw [p0, p1, p3, s0_0]; exact sbtw_end (hgt μ)
  rcases (g1 _ hlt).2 with hb | ⟨b0, b3, b1⟩
  · -- the level begins with the start: `z` made a hop that is neither perpendicular in sight nor stable
    rw [hb] at L
    rcases L.centre 0 balanced0 with h1 | ⟨-, h2⟩
    · exact h1 1 3 hs
    · rcases h2 2 with h3 | ⟨h3, -⟩ | ⟨-, v, hv, δ, hδ, h3, h4⟩
      · rw [p2, s0_2] at h3
        have := congrArg (fun p : P => p 1) h3
        simp only [pt2, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one] at this
        exact hz.ne' this
      · exact z_hidden h3
      · have e1 : δ • v = pt2 0 (lenZ μ) := by
          rw [p2, s0_2] at h3
          have h5 : pt2 5 (lenZ μ * 1) = pt2 5 0 + (1 : ℝ) • pt2 0 (lenZ μ) := by
            rw [pt2_add, zero_add, one_mul, mul_one]
          rw [h5, one_smul] at h3
          exact (add_left_cancel h3).symm
        have e2 : δ = lenZ μ := by
          have := congrArg norm e1
          rwa [norm_smul, ρ.unit _ v hv, mul_one, Real.norm_of_nonneg hδ.le, norm_pt2 _ hz] at this
        have h6 := h4 1 (by decide)
        have h7 : dist (s0 2) (s0 1) = 3 := by
          rw [s0_1, s0_2, dist_eq_norm]
          have : pt2 5 0 - pt2 2 0 = pt2 3 0 := by ext m; fin_cases m <;> simp [pt2]; norm_num
          rw [this]
          simp [pt2, EuclideanSpace.norm_eq]
        have m0 := (ρ₀.margin_mem (hview s0 2)).1
        have m1 := (ρ₀.margin_mem (hview s0 2)).2
        have h8 : ρ.margin (hview s0 2) = min 1 (lenZ μ) * ρ₀.margin (hview s0 2) := rfl
        rw [h7, h8, e2] at h6
        have n1 : min 1 (lenZ μ) * ρ₀.margin (hview s0 2) ≤ min 1 (lenZ μ) := mul_le_of_le_one_right he.le m1
        have n0 : 0 ≤ min 1 (lenZ μ) * ρ₀.margin (hview s0 2) := mul_nonneg he.le m0
        have n2 : (min 1 (lenZ μ) * ρ₀.margin (hview s0 2)) ^ 2 ≤ lenZ μ := by
          have q1 : min 1 (lenZ μ) ≤ 1 := min_le_left _ _
          have q2 : min 1 (lenZ μ) ≤ lenZ μ := min_le_right _ _
          nlinarith
        linarith
  · -- the level begins after `b` has moved: `b`, the centre and `b'` are in line only at the end
    have := L.block 1 0 3 hs
    rw [b0, b1, b3, s0_0, s0_3] at this
    obtain ⟨-, t, ht, e⟩ := sbtw_iff_opp.1 this
    have e1 := congrArg (fun p : P => p 1) e
    simp only [pt2, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sub_zero] at e1
    have := mul_pos ht (hgt_pos μ)
    linarith

/-- **`WaitingStmt` is false.** -/
theorem not_waitingStmt : ¬ WaitingStmt := by
  obtain ⟨sel⟩ := exists_selector
  obtain ⟨μ⟩ := exists_factor sel
  obtain ⟨d, hd⟩ := exists_not_waiting μ
  exact fun h => hd (h d)

end

end MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleWaiting
