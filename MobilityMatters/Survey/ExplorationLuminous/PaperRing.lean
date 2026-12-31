module

public import MobilityMatters.Assemble.LuminousRing
public import MobilityMatters.Papers.Ooshita2022Ring
public import MobilityMatters.Survey.ExplorationLuminous.Models.RingFsyncPerpetual
public import MobilityMatters.Survey.ExplorationLuminous.Models.RingFsyncStop
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.RingAsyncPerpetual
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.RingFsyncStop
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.RingFsyncPerpetual

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# The ring rows of `exploration-luminous`, read in the model of the paper (sub-family)

This file discharges four obligations of the variants "Rings, FSYNC, perpetual, `φ = 1`" and
"Rings, FSYNC, terminating, `φ = 1`" of the survey's family *Exploration by luminous robots*
(24 Oct 2026).  The obligations are read in a **model of the paper** [Ooshita2022Ring]
(`paperRingModel`), whose ingredients are those of `MobilityMatters/Papers/Ooshita2022Ring.lean`:

* the instances are the rings of `n` nodes, `n` ranging over a **sub-family** `Q`
  (`3 ≤ n`, `4 ≤ n` or `6 ≤ n`, as the proof of each row needs);
* an algorithm is a team of `robots ≥ 1` robots with a light of `colours` colours, a rule
  table `rule : Algo (Fin colours)` that is well defined (a robot cannot tell its two views
  apart), and a **designated start**, `start n`, for every ring (the algorithm chooses the
  initial configuration, as in the survey's variants; towers are allowed);
* the algorithm **solves** an instance when every fully synchronous execution of the paper's
  model from the start is a perpetual (resp. terminating) exploration: `SolvesFSYNC`;
* the measures are the team (`agents`) and the number of colours (`colours`).

## Why this is not the generated model, and what the status means

The generated model `model_ring_fsync_perpetual` / `model_ring_fsync_stop` of
`MobilityMatters/Survey/ExplorationLuminous/Models.lean` is assembled by
`MobilityMatters/Assemble/GraphRobots.lean`.  Three of its features keep the paper's theorems
from transferring (`verify/survey/exploration-luminous.md`, "Triage 24 Oct"):

1. **Memory.**  The axis `memory = lights` is assembled as `LightAccess.both`, whose
   admissible programs have *any* number `K` of internal states (`GraphRobotAlgorithm.Admissible`
   constrains `K` only for oblivious robots).  A luminous robot of the survey has **no** memory
   other than its light, so the generated robots are strictly stronger: the paper's
   *impossibility* results are not results about them.
2. **Knowledge of `n`.**  `GraphRobotProgram.compute` takes the size of the ring as an argument,
   so the program may depend on `n`; the survey's robots do not know `n`.
3. **Views and frames.**  The view of the generated model is written in a frame that is an
   arbitrary automorphism of the ring graph, and the local name of the robot's own node is part
   of the view; the paper's view is the triple of multisets.  A simulation between the two is
   not in the library.

The status of the rows below is therefore **`PROVED (SUB-FAMILY: …)`**: the obligation of the
generated claim file (`Claims.exploration_luminous.…`) is discharged, **not vacuously**, in a
model of the paper over the named rings, in which algorithms meeting the goal exist
(`algorithm1Ring`, `algorithm2Ring`).  Each claim of the survey is "for every ring"; here it is
proved for the rings of the sub-family only.

The theorems depend only on `propext`, `Classical.choice` and `Quot.sound` (checked with
`#print axioms`).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.PaperRing

open MobilityMatters.Papers.Ooshita2022Ring
open MobilityMatters.Formalization

/-! ## §1. Renaming the colours -/

section Transport

variable {Col Col' : Type}

/-- The view with its colours renamed. -/
def mapView (f : Col → Col') (v : View Col) : View Col' :=
  ⟨v.left.map f, v.own.map f, v.right.map f, f v.colour⟩

/-- The algorithm with its colours renamed along an equivalence. -/
def mapAlgo (e : Col ≃ Col') (A : Algo Col) : Algo Col' := fun v =>
  (A (mapView e.symm v)).map (fun a => (e a.1, a.2))

/-- The configuration with its colours renamed. -/
def mapConf (f : Col → Col') {G : Type} {k : ℕ} (c : Config G Col k) : Config G Col' k :=
  fun i => ((c i).1, f (c i).2)

variable {G : Type} [CommRing G] [DecidableEq G] {k : ℕ}

lemma occ_map (f : Col → Col') (c : Config G Col k) (x : G) :
    occ (mapConf f c) x = (occ c x).map f := by
  unfold occ mapConf
  have h := map_sum (Multiset.mapAddMonoidHom f)
    (fun i => if (c i).1 = x then ({(c i).2} : Multiset Col) else 0) Finset.univ
  simp only [Multiset.mapAddMonoidHom_apply] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (c i).1 = x <;> simp [h]

lemma view_map (f : Col → Col') (c : Config G Col k) (i : Fin k) (o : Orient) :
    view (mapConf f c) i o = mapView f (view c i o) := by
  simp [view, occ_map, mapView, mapConf]

lemma mapView_symm (e : Col ≃ Col') (v : View Col) : mapView e.symm (mapView e v) = v := by
  cases v
  simp [mapView, Multiset.map_map]

lemma mapView_symm' (e : Col ≃ Col') (v : View Col') : mapView e (mapView e.symm v) = v := by
  cases v
  simp [mapView, Multiset.map_map]

lemma mapAlgo_symm (e : Col ≃ Col') (A : Algo Col) : mapAlgo e.symm (mapAlgo e A) = A := by
  funext v
  simp only [mapAlgo, Equiv.symm_symm, mapView_symm]
  cases h : A v <;> simp

lemma mapView_rev (f : Col → Col') (v : View Col) : mapView f v.rev = (mapView f v).rev := rfl

lemma mapAlgo_wellDefined (e : Col ≃ Col') {A : Algo Col} (hA : WellDefined A) :
    WellDefined (mapAlgo e A) := by
  intro v
  simp only [mapAlgo, mapView_rev]
  rw [hA]
  cases h : A (mapView e.symm v) with
  | none => rfl
  | some a => simp [mirrorAct]

lemma act_map (e : Col ≃ Col') (A : Algo Col) (c : Config G Col k) (i : Fin k) :
    act (mapAlgo e A) (mapConf e c) i =
      (act A c i).map (fun p => ((e p.1.1, p.1.2), p.2)) := by
  unfold act
  rw [view_map, view_map]
  have h1 : mapAlgo e A (mapView e (view c i .fwd)) = (A (view c i .fwd)).map
      (fun a => (e a.1, a.2)) := by simp [mapAlgo, mapView_symm]
  have h2 : mapAlgo e A (mapView e (view c i .bwd)) = (A (view c i .bwd)).map
      (fun a => (e a.1, a.2)) := by simp [mapAlgo, mapView_symm]
  rw [h1, h2]
  cases hf : A (view c i .fwd) with
  | some a => simp
  | none => cases hb : A (view c i .bwd) <;> simp

lemma newPos_map (e : Col ≃ Col') (A : Algo Col) (c : Config G Col k) (i : Fin k) (s : ℤ) :
    newPos (mapAlgo e A) (mapConf e c) i s =
      ((newPos A c i s).1, e (newPos A c i s).2) := by
  unfold newPos
  rw [act_map]
  cases h : act A c i with
  | none => simp [mapConf]
  | some p => simp; rfl

lemma stepS_map (e : Col ≃ Col') (A : Algo Col) (c : Config G Col k) (a : Fin k → Bool)
    (s : Fin k → ℤ) :
    stepS (mapAlgo e A) (mapConf e c) a s = mapConf e (stepS A c a s) := by
  funext i
  by_cases hi : a i = true
  · simp [stepS, hi, newPos_map, mapConf]
  · simp [stepS, hi, mapConf]

lemma mapConf_symm (e : Col ≃ Col') (c : Config G Col k) : mapConf e.symm (mapConf e c) = c := by
  funext i
  simp [mapConf]

lemma mapConf_symm' (e : Col ≃ Col') (c : Config G Col' k) : mapConf e (mapConf e.symm c) = c := by
  funext i
  simp [mapConf]

/-- A solution of the renamed problem is a solution of the original one (and conversely):
the execution is the same, with the colours renamed. -/
def mapExec (e : Col ≃ Col') {A : Algo Col} {c₀ : Config G Col k}
    (x : Execution (mapAlgo e A) (mapConf e c₀)) : Execution A c₀ where
  conf := fun t => mapConf e.symm (x.conf t)
  active := x.active
  dir := x.dir
  start := by rw [x.start, mapConf_symm]
  step := by
    intro t
    have h := stepS_map e.symm (mapAlgo e A) (x.conf t) (x.active t) (x.dir t)
    rw [mapAlgo_symm] at h
    rw [x.step t]
    exact h.symm
  dir_range := x.dir_range
  nonempty := x.nonempty
  fair := x.fair

lemma mapExec_conf_pos (e : Col ≃ Col') {A : Algo Col} {c₀ : Config G Col k}
    (x : Execution (mapAlgo e A) (mapConf e c₀)) (t : ℕ) (i : Fin k) :
    ((mapExec e x).conf t i).1 = (x.conf t i).1 := rfl

lemma noEnabled_mapExec (e : Col ≃ Col') {A : Algo Col} {c₀ : Config G Col k}
    (x : Execution (mapAlgo e A) (mapConf e c₀)) (t : ℕ) :
    NoEnabled A ((mapExec e x).conf t) ↔ NoEnabled (mapAlgo e A) (x.conf t) := by
  unfold NoEnabled
  have key : ∀ i, act A ((mapExec e x).conf t) i = (act (mapAlgo e A) (x.conf t) i).map
      (fun p => ((e.symm p.1.1, p.1.2), p.2)) := by
    intro i
    have h := act_map e.symm (mapAlgo e A) (x.conf t) i
    rw [mapAlgo_symm] at h
    exact h
  constructor
  · intro h i
    have := key i
    rw [h i] at this
    cases hh : act (mapAlgo e A) (x.conf t) i with
    | none => rfl
    | some p => rw [hh] at this; simp at this
  · intro h i
    rw [key i, h i]; rfl

/-- Renaming the colours preserves "solves perpetual exploration". -/
theorem solves_perpetual_map (e : Col ≃ Col') {A : Algo Col} {c₀ : Config G Col k}
    (h : SolvesFSYNC A c₀ ExploresPerpetually) :
    SolvesFSYNC (mapAlgo e A) (mapConf e c₀) ExploresPerpetually := by
  intro x hx
  have h0 := h (mapExec e x) hx
  intro y t
  obtain ⟨t', ht', i, hi⟩ := h0 y t
  exact ⟨t', ht', i, hi⟩

/-- Renaming the colours preserves "solves terminating exploration". -/
theorem solves_terminating_map (e : Col ≃ Col') {A : Algo Col} {c₀ : Config G Col k}
    (h : SolvesFSYNC A c₀ ExploresTerminating) :
    SolvesFSYNC (mapAlgo e A) (mapConf e c₀) ExploresTerminating := by
  intro x hx
  have h0 := h (mapExec e x) hx
  refine ⟨fun y => ?_, ?_⟩
  · obtain ⟨t, i, hi⟩ := h0.1 y
    exact ⟨t, i, hi⟩
  · obtain ⟨t₀, ht⟩ := h0.2
    exact ⟨t₀, fun t ht' => (noEnabled_mapExec e x t).mp (ht t ht')⟩

end Transport

/-! ## §2. One robot cannot explore a ring of six nodes or more -/

section OneRobot

variable {Col : Type}

/-- The bounce scheduler of [Ooshita2022Ring, §3.1] for one robot: the one robot of a ring of
`n ≥ 6` nodes has a symmetric view, and the scheduler sends it each time to the other node of
the pair `{x, x + 1}`. -/
def bounceNext {n : ℕ} (A : Algo Col) (x : ZMod n) (c : Config (ZMod n) Col 1) :
    Config (ZMod n) Col 1 :=
  fun _ => newPos A c 0 (if (c 0).1 = x then 1 else -1)

/-- The run of `bounceNext`. -/
def bounceRun {n : ℕ} (A : Algo Col) (x : ZMod n) (c₀ : Config (ZMod n) Col 1) :
    ℕ → Config (ZMod n) Col 1
  | 0 => c₀
  | t + 1 => bounceNext A x (bounceRun A x c₀ t)

lemma bounceNext_confined {n : ℕ} (h1 : (1 : ZMod n) ≠ 0) (A : Algo Col)
    (hA : WellDefined A) (x : ZMod n) (c : Config (ZMod n) Col 1)
    (hpos : (c 0).1 = x ∨ (c 0).1 = x + 1) :
    (bounceNext A x c 0).1 = x ∨ (bounceNext A x c 0).1 = x + 1 := by
  have hiso : ∀ j : Fin 1,
      (c j).1 ≠ (c 0).1 + 1 ∧ (c j).1 ≠ (c 0).1 - 1 := by
    intro j
    fin_cases j
    exact ⟨ne_add_one h1 (c 0).1, ne_sub_one h1 (c 0).1⟩
  have hm := newPos_isolated hA.respectsSymmetry hiso
    (if (c 0).1 = x then 1 else -1) (i := 0)
  rcases hpos with hp | hp
  · simpa [bounceNext, hp] using hm
  · have hneq : (c 0).1 ≠ x := by
      rw [hp]
      exact (ne_add_one h1 x).symm
    have hnot : x + 1 ≠ x := (ne_add_one h1 x).symm
    have hm' : (bounceNext A x c 0).1 = x + 1 ∨
        (bounceNext A x c 0).1 = x := by
      simpa [bounceNext, hp, hnot] using hm
    rcases hm' with hm' | hm'
    · exact Or.inr hm'
    · exact Or.inl hm'

/-- The execution against the bounce scheduler. -/
def bounceExecution {n : ℕ} (A : Algo Col) (x : ZMod n) (c₀ : Config (ZMod n) Col 1) :
    Execution A c₀ where
  conf := bounceRun A x c₀
  active := fun _ _ => true
  dir := fun t _ => if (bounceRun A x c₀ t 0).1 = x then 1 else -1
  start := rfl
  step := by
    intro t
    funext i
    fin_cases i
    rfl
  dir_range := by
    intro t i
    by_cases h : (bounceRun A x c₀ t 0).1 = x <;> simp [h]
  nonempty := by
    intro t
    exact ⟨0, rfl⟩
  fair := by
    intro i t
    exact ⟨t, le_rfl, rfl⟩

/-- **One robot misses a node** on every ring of six nodes or more: some FSYNC execution of
the paper's model never visits some node (any rule table, any colours, any start). -/
theorem one_robot_misses {n : ℕ} (hn : 6 ≤ n) (A : Algo Col) (hA : WellDefined A)
    (c₀ : Config (ZMod n) Col 1) :
    ∃ e : Execution A c₀, e.IsFSYNC ∧ ∃ y : ZMod n, ∀ t i, (e.conf t i).1 ≠ y := by
  let x : ZMod n := (c₀ 0).1
  let e := bounceExecution A x c₀
  have h1 : (1 : ZMod n) ≠ 0 := (smalls hn).1
  have hconf : ∀ t, (e.conf t 0).1 = x ∨ (e.conf t 0).1 = x + 1 := by
    intro t
    induction t with
    | zero => exact Or.inl rfl
    | succ t ih =>
        simpa [e, bounceExecution, bounceRun] using
          bounceNext_confined h1 A hA x (e.conf t) ih
  obtain ⟨y, hy⟩ := exists_not_mem_list [x, x + 1] (by simp; omega)
  have hy' : y ≠ x ∧ y ≠ x + 1 := by simpa using hy
  refine ⟨e, fun t i => rfl, y, ?_⟩
  intro t i
  fin_cases i
  rcases hconf t with h | h
  · intro hypos
    exact hy'.1 (hypos.symm.trans h)
  · intro hypos
    exact hy'.2 (hypos.symm.trans h)

end OneRobot

/-! ## §3. Two robots cannot terminate (Theorem 8), for a start chosen per ring -/

section Shift

variable {G : Type} [CommRing G] [DecidableEq G] {Col : Type} {k : ℕ}

/-- A configuration translated by `y` along the ring. -/
def shiftC (y : G) (c : Config G Col k) : Config G Col k := fun i => ((c i).1 + y, (c i).2)

lemma occ_shift (y : G) (c : Config G Col k) (x : G) : occ (shiftC y c) (x + y) = occ c x := by
  unfold occ shiftC
  apply Finset.sum_congr rfl
  intro i _
  simp

lemma view_shift (y : G) (c : Config G Col k) (i : Fin k) (o : Orient) :
    view (shiftC y c) i o = view c i o := by
  unfold view
  cases o
  · simp only [leftNode, rightNode]
    have e1 : (shiftC y c i).1 - 1 = ((c i).1 - 1) + y := by simp [shiftC]; ring
    have e2 : (shiftC y c i).1 + 1 = ((c i).1 + 1) + y := by simp [shiftC]; ring
    have e3 : (shiftC y c i).1 = (c i).1 + y := rfl
    rw [e1, e2, e3, occ_shift, occ_shift, occ_shift]; rfl
  · simp only [leftNode, rightNode]
    have e1 : (shiftC y c i).1 - 1 = ((c i).1 - 1) + y := by simp [shiftC]; ring
    have e2 : (shiftC y c i).1 + 1 = ((c i).1 + 1) + y := by simp [shiftC]; ring
    have e3 : (shiftC y c i).1 = (c i).1 + y := rfl
    rw [e1, e2, e3, occ_shift, occ_shift, occ_shift]; rfl

lemma act_shift (A : Algo Col) (y : G) (c : Config G Col k) (i : Fin k) :
    act A (shiftC y c) i = act A c i := by
  unfold act
  rw [view_shift, view_shift]

lemma target_shift (x y : G) (o : Orient) (s : ℤ) (mv : Move) :
    target (x + y) o s mv = target x o s mv + y := by
  cases mv
  · simp only [target]
  · cases o <;> simp only [target, leftNode, rightNode] <;> ring
  · cases o <;> simp only [target, leftNode, rightNode] <;> ring
  · simp only [target]
    split_ifs <;> ring

lemma newPos_shift (A : Algo Col) (y : G) (c : Config G Col k) (i : Fin k) (s : ℤ) :
    newPos A (shiftC y c) i s = ((newPos A c i s).1 + y, (newPos A c i s).2) := by
  unfold newPos
  rw [act_shift]
  cases h : act A c i with
  | none => rfl
  | some p =>
    obtain ⟨⟨col, mv⟩, o⟩ := p
    simp only [shiftC]
    rw [target_shift]

lemma stepS_shift (A : Algo Col) (y : G) (c : Config G Col k) (a : Fin k → Bool)
    (s : Fin k → ℤ) : stepS A (shiftC y c) a s = shiftC y (stepS A c a s) := by
  funext i
  by_cases hi : a i = true
  · simp [stepS, hi, newPos_shift, shiftC]
  · simp [stepS, hi, shiftC]

/-- A translated execution. -/
def shiftExec (y : G) {A : Algo Col} {c₀ : Config G Col k} (x : Execution A c₀) :
    Execution A (shiftC y c₀) where
  conf := fun t => shiftC y (x.conf t)
  active := x.active
  dir := x.dir
  start := by rw [x.start]
  step := by
    intro t
    rw [x.step t, stepS_shift]
  dir_range := x.dir_range
  nonempty := x.nonempty
  fair := x.fair

/-- **Translation invariance**: if some FSYNC execution from `c₀` is not a terminating
exploration, so is some FSYNC execution from the translated start. -/
theorem not_terminating_shift (y : G) {A : Algo Col} {c₀ : Config G Col k}
    (h : ∃ e : Execution A c₀, e.IsFSYNC ∧ ¬ ExploresTerminating e) :
    ∃ e : Execution A (shiftC y c₀), e.IsFSYNC ∧ ¬ ExploresTerminating e := by
  obtain ⟨e, he, hn⟩ := h
  refine ⟨shiftExec y e, he, ?_⟩
  rintro ⟨hall, t₀, ht⟩
  apply hn
  refine ⟨fun x => ?_, t₀, fun t ht' => ?_⟩
  · obtain ⟨t, i, hi⟩ := hall (x + y)
    exact ⟨t, i, by simpa [shiftExec, shiftC] using hi⟩
  · have := ht t ht'
    intro i
    have h2 := this i
    simpa [shiftExec, act_shift] using h2

end Shift

section TwoRobots

/-- The offset of the second robot of a connected pair: `0`, `1` or `-1`. -/
def offset : Fin 3 → ℤ := ![0, 1, -1]

/-- The pattern of a connected pair of two robots, on the line. -/
def pat {c : ℕ} (s : Fin c × Fin c × Fin 3) : Config ℤ (Fin c) 2 :=
  ![((0 : ℤ), s.1), (offset s.2.2, s.2.1)]

/-- **Two robots do not terminate**, for a start chosen per ring: for every well-defined
rule table over `c` colours and every choice of starts `start n`, some ring of six nodes or
more has an FSYNC execution that is not a terminating exploration.

The proof is Theorem 8 of [Ooshita2022Ring] for the finitely many patterns of a connected pair,
Lemma 5 for a disconnected pair, and the translation invariance of the ring. -/
theorem two_robots_not_terminate {c : ℕ} (A : Algo (Fin c)) (hA : WellDefined A)
    (start : ∀ n, Config (ZMod n) (Fin c) 2) :
    ∃ n, 6 ≤ n ∧ ¬ SolvesFSYNC A (start n) ExploresTerminating := by
  classical
  have h8 : ∀ s : Fin c × Fin c × Fin 3, ∃ N : ℕ, ∀ n, N ≤ n →
      ∃ e : Execution A (castC n (pat s)), e.IsFSYNC ∧ ¬ ExploresTerminating e :=
    fun s => theorem8 hA.respectsSymmetry (pat s)
  choose N hN using h8
  refine ⟨max 6 (Finset.univ.sup N), le_max_left _ _, ?_⟩
  set n := max 6 (Finset.univ.sup N) with hn
  have hn6 : 6 ≤ n := le_max_left _ _
  intro Hs
  by_cases hd : Disconnected (start n)
  · obtain ⟨e, he, x, hx⟩ := lemma5 hn6 hA.respectsSymmetry (start n) hd
    exact not_terminating_of_unvisited hx (Hs e he)
  · have hd' : (start n 1).1 - (start n 0).1 = 0 ∨ (start n 1).1 - (start n 0).1 = 1 ∨
        (start n 1).1 - (start n 0).1 = -1 := by
      unfold Disconnected at hd
      by_contra hcon
      push Not at hcon
      exact hd ⟨hcon.1, hcon.2.1, hcon.2.2⟩
    obtain ⟨idx, hidx⟩ : ∃ idx : Fin 3, (start n 1).1 - (start n 0).1 = ((offset idx : ℤ) : ZMod n) := by
      rcases hd' with h | h | h
      · exact ⟨0, by simp [offset, h]⟩
      · exact ⟨1, by simp [offset, h]⟩
      · exact ⟨2, by simp [offset, h]⟩
    let s : Fin c × Fin c × Fin 3 := ((start n 0).2, (start n 1).2, idx)
    have hstart : start n = shiftC (start n 0).1 (castC n (pat s)) := by
      funext i
      fin_cases i
      · simp [shiftC, castC, pat, s]
      · refine Prod.ext ?_ rfl
        show (start n 1).1 = ((offset idx : ℤ) : ZMod n) + (start n 0).1
        linear_combination hidx
    have hle : N s ≤ n := le_trans (Finset.le_sup (Finset.mem_univ s)) (le_max_right _ _)
    have h0 := hN s n hle
    have h1 := not_terminating_shift (start n 0).1 h0
    rw [← hstart] at h1
    obtain ⟨e, he, hne⟩ := h1
    exact hne (Hs e he)

end TwoRobots

/-! ## §4. The model of the paper -/

/- The algorithms, the goals and the model of the paper live in the assembler of the luminous
ring variants (`Assemble/LuminousRing.lean`), which builds the generated models of
`ring-fsync-perpetual` and `ring-fsync-stop` on them (4 Nov 2026). -/
export MobilityMatters.Assemble.LuminousRing (RingAlgo SolvesPerp SolvesTerm paperRingModel)

/-- The model of the variant "Rings, FSYNC, perpetual, `φ = 1`" over the rings with `Q n`. -/
def ringFsyncPerpetualModel (Q : ℕ → Prop) : Model :=
  paperRingModel Claims.exploration_luminous.assumptions_ring_fsync_perpetual Q SolvesPerp

/-- The model of the variant "Rings, FSYNC, terminating, `φ = 1`" over the rings with `Q n`. -/
def ringFsyncStopModel (Q : ℕ → Prop) : Model :=
  paperRingModel Claims.exploration_luminous.assumptions_ring_fsync_stop Q SolvesTerm

/-- The assumptions of the model are the survey's, for each of the two variants. -/
theorem models_assumptions (Q : ℕ → Prop) :
    (ringFsyncPerpetualModel Q).assumptions =
        Claims.exploration_luminous.assumptions_ring_fsync_perpetual ∧
      (ringFsyncStopModel Q).assumptions =
        Claims.exploration_luminous.assumptions_ring_fsync_stop := ⟨rfl, rfl⟩

/-- The two colours of the paper, as `Fin 2`. -/
def colourEquiv : Colour ≃ Fin 2 where
  toFun c := match c with | .W => 0 | .G => 1
  invFun i := if i = 0 then .W else .G
  left_inv c := by cases c <;> simp
  right_inv i := by fin_cases i <;> simp

/-- **Algorithm 1 of [Ooshita2022Ring]**: two robots, two colours, from `GW`. -/
noncomputable def algorithm1Ring : RingAlgo where
  colours := 2
  robots := 2
  robots_pos := by norm_num
  rule := mapAlgo colourEquiv algorithm1
  well := mapAlgo_wellDefined _ algorithm1_wellDefined
  start := fun n => mapConf colourEquiv (gwConf (0 : ZMod n) 1)

/-- **Algorithm 2 of [Ooshita2022Ring]**: three robots, two colours, from `GWW`. -/
noncomputable def algorithm2Ring : RingAlgo where
  colours := 2
  robots := 3
  robots_pos := by norm_num
  rule := mapAlgo colourEquiv algorithm2
  well := mapAlgo_wellDefined _ algorithm2_wellDefined
  start := fun n => mapConf colourEquiv (c2init (0 : ZMod n))

/-- Algorithm 1 solves perpetual exploration of every ring of `n ≥ 3` nodes. -/
theorem algorithm1Ring_solves {n : ℕ} (hn : 3 ≤ n) : SolvesPerp algorithm1Ring n :=
  solves_perpetual_map colourEquiv (theorem3 hn 0 1 (Or.inl rfl))

/-- Algorithm 2 solves terminating exploration of every ring of `n ≥ 4` nodes. -/
theorem algorithm2Ring_solves {n : ℕ} (hn : 4 ≤ n) : SolvesTerm algorithm2Ring n :=
  solves_terminating_map colourEquiv (theorem9 hn 0)

/-- **Non-vacuity**: the model has algorithms that meet the goal, with two and three
robots. -/
theorem models_not_degenerate :
    (∃ alg : (ringFsyncPerpetualModel (fun n => 3 ≤ n)).Algo, ∃ w, (ringFsyncPerpetualModel
        (fun n => 3 ≤ n)).Solves alg w) ∧
      ∃ alg : (ringFsyncStopModel (fun n => 4 ≤ n)).Algo, ∃ w, (ringFsyncStopModel
        (fun n => 4 ≤ n)).Solves alg w :=
  ⟨⟨algorithm1Ring, ⟨3, le_rfl⟩, algorithm1Ring_solves le_rfl⟩,
    ⟨algorithm2Ring, ⟨4, le_rfl⟩, algorithm2Ring_solves le_rfl⟩⟩

/-! ## §5. Lower halves -/

/-- No algorithm of the paper's model with **one robot** solves perpetual exploration of the
ring of `6` nodes. -/
theorem one_robot_not_perp (alg : RingAlgo) (hk : alg.robots = 1) : ¬ SolvesPerp alg 6 := by
  intro hs
  obtain ⟨c, k, hk0, A, hA, st⟩ := alg
  simp only at hk
  subst hk
  obtain ⟨e, he, y, hy⟩ := one_robot_misses (n := 6) le_rfl A hA (st 6)
  exact not_perpetual_of_unvisited hy (hs e he)

/-- No algorithm of the paper's model with **one robot** solves terminating exploration of the
ring of `6` nodes. -/
theorem one_robot_not_term (alg : RingAlgo) (hk : alg.robots = 1) : ¬ SolvesTerm alg 6 := by
  intro hs
  obtain ⟨c, k, hk0, A, hA, st⟩ := alg
  simp only at hk
  subst hk
  obtain ⟨e, he, y, hy⟩ := one_robot_misses (n := 6) le_rfl A hA (st 6)
  exact not_terminating_of_unvisited hy (hs e he)

/-- No algorithm of the paper's model with **two robots** solves terminating exploration of
every ring of six nodes or more. -/
theorem two_robots_not_term_all (alg : RingAlgo) (hk : alg.robots = 2) :
    ¬ ∀ n, 6 ≤ n → SolvesTerm alg n := by
  intro hs
  obtain ⟨c, k, hk0, A, hA, st⟩ := alg
  simp only at hk
  subst hk
  obtain ⟨n, hn, hnot⟩ := two_robots_not_terminate A hA st
  exact hnot (hs n hn)

/-! ## §5b. The SSYNC reading of the ASYNC variant (for lower bounds only) -/

/-- Renaming the colours preserves "solves perpetual exploration" under SSYNC. -/
theorem solvesSSYNC_perpetual_map {G : Type} [CommRing G] [DecidableEq G] {k : ℕ}
    {Col Col' : Type} (e : Col ≃ Col') {A : Algo Col} {c₀ : Config G Col k}
    (h : SolvesSSYNC A c₀ ExploresPerpetually) :
    SolvesSSYNC (mapAlgo e A) (mapConf e c₀) ExploresPerpetually := by
  intro x
  have h0 := h (mapExec e x)
  intro y t
  obtain ⟨t', ht', i, hi⟩ := h0 y t
  exact ⟨t', ht', i, hi⟩

/-- The algorithm solves perpetual exploration of the ring of `n` nodes under every fair
SSYNC scheduler.  The ASYNC adversary has these executions among its own, so a lower bound for
this goal is a lower bound for the ASYNC variant. -/
def SolvesPerpSsync (alg : RingAlgo) (n : ℕ) : Prop :=
  SolvesSSYNC alg.rule (alg.start n) ExploresPerpetually

/-- **Algorithm 3 of [Ooshita2022Ring]**: three robots, two colours, from `WWG`. -/
noncomputable def algorithm3Ring : RingAlgo where
  colours := 2
  robots := 3
  robots_pos := by norm_num
  rule := mapAlgo colourEquiv algorithm3
  well := mapAlgo_wellDefined _ algorithm3_wellDefined
  start := fun n => mapConf colourEquiv (sA (0 : ZMod n) 0 0 1)

theorem algorithm3Ring_solves {n : ℕ} (hn : 4 ≤ n) : SolvesPerpSsync algorithm3Ring n :=
  solvesSSYNC_perpetual_map colourEquiv (theorem13_ssync hn 0)

/-- The model of the variant "Rings, ASYNC, perpetual, `φ = 1`" whose goal is read under
SSYNC (a **weaker** goal than the variant's, so it serves lower bounds only). -/
def ringAsyncPerpetualSsyncModel (Q : ℕ → Prop) : Model :=
  paperRingModel Claims.exploration_luminous.assumptions_ring_async_perpetual Q SolvesPerpSsync

theorem ringAsyncPerpetualSsyncModel_not_degenerate :
    ∃ alg : (ringAsyncPerpetualSsyncModel (fun n => 6 ≤ n)).Algo, ∃ w,
      (ringAsyncPerpetualSsyncModel (fun n => 6 ≤ n)).Solves alg w :=
  ⟨algorithm3Ring, ⟨6, le_rfl⟩, algorithm3Ring_solves (by norm_num)⟩

/-! ## §6. The obligations -/

open MobilityMatters.Survey.ExplorationLuminous

/-- **`obligation_Ooshita2022Ring_ring_fsync_perpetual_0`** — two robots with two colours
explore the ring perpetually.  **PROVED (SUB-FAMILY: the rings of `n ≥ 3` nodes)**, in the
model of the paper, not vacuously (Algorithm 1, Theorem 3 of [Ooshita2022Ring]). -/
theorem obligation_Ooshita2022Ring_ring_fsync_perpetual_0 :
    Claims.exploration_luminous.obligation_Ooshita2022Ring_ring_fsync_perpetual_0
      (ringFsyncPerpetualModel (fun n => 3 ≤ n)) rfl := by
  refine ⟨algorithm1Ring, fun _ => le_rfl, fun _ => le_rfl, trivial, trivial, ⟨⟨6, by norm_num⟩, trivial⟩, ?_⟩
  intro w _
  exact algorithm1Ring_solves w.2

/-- **`obligation_optimal_agents_ring_fsync_perpetual`** — the agent complexity is two.
**PROVED (SUB-FAMILY: the rings of `n ≥ 6` nodes)**, in the model of the paper, not
vacuously: the upper half is Algorithm 1 (Theorem 3), the lower half is the bounce argument
of one robot (`one_robot_misses`) on the ring of six nodes. -/
theorem obligation_optimal_agents_ring_fsync_perpetual :
    Claims.exploration_luminous.obligation_optimal_agents_ring_fsync_perpetual
      (ringFsyncPerpetualModel (fun n => 6 ≤ n)) rfl := by
  refine ⟨⟨algorithm1Ring, le_rfl, ⟨⟨6, by norm_num⟩, trivial⟩, ?_⟩, ?_⟩
  · intro w _
    exact algorithm1Ring_solves (by have := w.2; omega)
  · intro alg hsol
    by_contra hlt
    have h1 : alg.robots = 1 := by
      have := alg.robots_pos
      change ¬ 2 ≤ alg.robots at hlt
      omega
    exact one_robot_not_perp alg h1 (hsol ⟨6, le_rfl⟩ trivial)

/-- **`obligation_Ooshita2022Ring_ring_fsync_stop_0`** — three robots with two colours
explore the ring and terminate.  **PROVED (SUB-FAMILY: the rings of `n ≥ 4` nodes)**, in the
model of the paper, not vacuously (Algorithm 2, Theorem 9 of [Ooshita2022Ring]). -/
theorem obligation_Ooshita2022Ring_ring_fsync_stop_0 :
    Claims.exploration_luminous.obligation_Ooshita2022Ring_ring_fsync_stop_0
      (ringFsyncStopModel (fun n => 4 ≤ n)) rfl := by
  refine ⟨algorithm2Ring, fun _ => le_rfl, fun _ => le_rfl, trivial, trivial, ⟨⟨6, by norm_num⟩, trivial⟩, ?_⟩
  intro w _
  exact algorithm2Ring_solves w.2

/-- **`obligation_optimal_agents_ring_fsync_stop`** — the agent complexity is three.
**PROVED (SUB-FAMILY: the rings of `n ≥ 6` nodes; the robots do not know `n`)**, in the
model of the paper, not vacuously: the upper half is Algorithm 2 (Theorem 9), the lower half
is the bounce argument for one robot and Theorem 8 of [Ooshita2022Ring] for two (for a start
chosen per ring: `two_robots_not_terminate`). -/
theorem obligation_optimal_agents_ring_fsync_stop :
    Claims.exploration_luminous.obligation_optimal_agents_ring_fsync_stop
      (ringFsyncStopModel (fun n => 6 ≤ n)) rfl := by
  refine ⟨⟨algorithm2Ring, le_rfl, ⟨⟨6, by norm_num⟩, trivial⟩, ?_⟩, ?_⟩
  · intro w _
    exact algorithm2Ring_solves (by have := w.2; omega)
  · intro alg hsol
    by_contra hlt
    have hpos := alg.robots_pos
    change ¬ 3 ≤ alg.robots at hlt
    have hcases : alg.robots = 1 ∨ alg.robots = 2 := by omega
    rcases hcases with h1 | h2
    · exact one_robot_not_term alg h1 (hsol ⟨6, le_rfl⟩ trivial)
    · exact two_robots_not_term_all alg h2 (fun n hn => hsol ⟨n, hn⟩ trivial)

/-- **At least two agents, per instance**, in the model of the paper on the rings of `n ≥ 6`
nodes: one robot misses a node on every ring of six nodes or more (`one_robot_misses`, the
bounce argument of [Ooshita2022Ring, §3.1]).  This is the statement the generated obligation
had before the audit of 24 Oct (the per-instance `Needs`); on the rings of six nodes or more it
is true, and it gives the uniform obligation below. -/
theorem lb_agents_ring_fsync_perpetual_perInstance :
    Needs (ringFsyncPerpetualModel (fun n => 6 ≤ n))
      (fun alg _ => (ringFsyncPerpetualModel (fun n => 6 ≤ n)).agents alg) 2 := by
  intro alg w _ hlt hs
  have h1 : alg.robots = 1 := by
    have := alg.robots_pos
    change alg.robots < 2 at hlt
    omega
  obtain ⟨c, k, hk0, A, hA, st⟩ := alg
  simp only at h1
  subst h1
  obtain ⟨e, he, y, hy⟩ := one_robot_misses w.2 A hA (st w.1)
  exact not_perpetual_of_unvisited hy (hs e he)

/-- **`obligation_lb_Ooshita2022Ring_ring_fsync_perpetual_0`** — at least two agents.
**PROVED (SUB-FAMILY: the rings of `n ≥ 6` nodes)**, in the model of the paper, **not
vacuously** (Algorithm 1 meets the goal on every ring of the family).  The obligation is the
uniform one since the audit of 24 Oct (`QuestionOn`: no algorithm with one robot meets the goal
on every ring it admits); it follows from the per-instance bound above
(`Needs.questionOn_agents`).  This upgrades the `PROVED (VACUOUS)` of `ObligationsRing`. -/
theorem obligation_lb_Ooshita2022Ring_ring_fsync_perpetual_0 :
    Claims.exploration_luminous.obligation_lb_Ooshita2022Ring_ring_fsync_perpetual_0
      (ringFsyncPerpetualModel (fun n => 6 ≤ n)) rfl :=
  Needs.questionOn_agents (k := 1) lb_agents_ring_fsync_perpetual_perInstance

/-- **At least three agents, per instance**, in the model of the paper on the rings of `n ≥ 6`
nodes, under SSYNC: one robot misses a node (`one_robot_misses`, an FSYNC execution is an SSYNC
one), and two robots cannot explore perpetually under SSYNC (Theorem 12 of [Ooshita2022Ring]).
The statement the generated obligation had before the audit of 24 Oct; it gives the uniform
obligation below. -/
theorem lb_agents_ring_async_perpetual_perInstance :
    Needs (ringAsyncPerpetualSsyncModel (fun n => 6 ≤ n))
      (fun alg _ => (ringAsyncPerpetualSsyncModel (fun n => 6 ≤ n)).agents alg) 3 := by
  intro alg w _ hlt hs
  have hpos := alg.robots_pos
  change alg.robots < 3 at hlt
  have hcases : alg.robots = 1 ∨ alg.robots = 2 := by omega
  obtain ⟨c, k, hk0, A, hA, st⟩ := alg
  simp only at hcases
  rcases hcases with rfl | rfl
  · obtain ⟨e, he, y, hy⟩ := one_robot_misses w.2 A hA (st w.1)
    exact not_perpetual_of_unvisited hy (hs e)
  · exact theorem12_unsolvable w.2 hA.respectsSymmetry (st w.1) hs

/-- **`obligation_lb_Ooshita2022Ring_ring_async_perpetual_0`** — at least three agents.
**PROVED (SUB-FAMILY: the rings of `n ≥ 6` nodes; the goal is read under SSYNC, which is
weaker than ASYNC, so the lower bound transfers)**, in the model of the paper, **not
vacuously** (Algorithm 3 meets the goal on every ring of the family, under SSYNC).  The
obligation is the uniform one since the audit of 24 Oct (`QuestionOn`); it follows from the
per-instance bound above (`Needs.questionOn_agents`). -/
theorem obligation_lb_Ooshita2022Ring_ring_async_perpetual_0 :
    Claims.exploration_luminous.obligation_lb_Ooshita2022Ring_ring_async_perpetual_0
      (ringAsyncPerpetualSsyncModel (fun n => 6 ≤ n)) rfl :=
  Needs.questionOn_agents (k := 2) lb_agents_ring_async_perpetual_perInstance

end MobilityMatters.Survey.ExplorationLuminous.PaperRing
