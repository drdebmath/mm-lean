module

public import MobilityMatters.Variants.Gathering.NoMultiplicity
public import MobilityMatters.Survey.Gathering.Models.Homonymous
public import MobilityMatters.Survey.Gathering.Models.NoMultiplicity
public import MobilityMatters.Survey.Gathering.Models.TwoSsync
public import MobilityMatters.Assemble.Plane.ComposeFacts

@[expose] public section

/-!
# Bridge from the generated no-multiplicity model to `Variants.Gathering.NoMultiplicity`

Every algorithm of the generated model
`Compose.compose axes_no_multiplicity goal_no_multiplicity parts_no_multiplicity` yields an
algorithm of the variant module (`valg`: a set of points to a displacement), and every execution of
the variant module (frames `+-1`, an SSYNC schedule) is a legal run of the generated model with the
same positions (`run_ex`).  So the impossibility of the variant module transfers
(`no_multiplicity_question`).

**Composed engine (16 Nov 2026, task 90).** `not_solves` and `ssync_question`, about the axes
`axesI ids` and an arbitrary gathering goal, were stated over the legacy `assemble (axesI ids) goal`
(and its instance and program constraints).  They are stated, with the same names and arguments,
over `compose (axesI ids) goal (partsOf (axesI ids) goal)` (the parts of the axes,
`Assemble/Plane/Assumptions/PartsOf.lean`); the old statements are recovered, and the equivalences
proved, in `Assemble/Plane/RestateCheck.lean`.  The three variant questions are stated over the
generated models' composed form, by `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
-/

namespace MobilityMatters.Survey.Gathering.Bridge

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Schedule MobilityMatters.Formalization MobilityMatters.Plane
  MobilityMatters.Survey.Gathering.Models MobilityMatters.Variants.Gathering
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.SplitCheck (partsOf goalOf goalOf_gathering)

/-- The plane of the variant module to the plane of the generated model. -/
noncomputable def toP (a : ℝ × ℝ) : P := !₂[a.1, a.2]
/-- And back. -/
noncomputable def ofP (p : P) : ℝ × ℝ := (p 0, p 1)

@[simp] theorem ofP_toP (a : ℝ × ℝ) : ofP (toP a) = a := by simp [ofP, toP]
@[simp] theorem toP_ofP (p : P) : toP (ofP p) = p := by
  ext i; fin_cases i <;> simp [ofP, toP]
theorem toP_add (a b : ℝ × ℝ) : toP (a + b) = toP a + toP b := by
  ext i; fin_cases i <;> simp [toP]
theorem toP_sub (a b : ℝ × ℝ) : toP (a - b) = toP a - toP b := by
  ext i; fin_cases i <;> simp [toP]
theorem toP_smul (r : ℝ) (a : ℝ × ℝ) : toP (r • a) = r • toP a := by
  ext i; fin_cases i <;> simp [toP]
theorem toP_injective : Function.Injective toP := fun a b h => by
  simpa using congrArg ofP h

/-- The frame of a robot at `p` whose local axes are `r` times the global ones (`r * r = 1`). -/
noncomputable def sframe (r : ℝ) (hr : r * r = 1) (p : P) : Frame where
  origin := p
  scale := 1
  scale_pos := one_pos
  R := r • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  orthogonal := by
    ext i j
    simp [Matrix.transpose_smul, Matrix.mul_smul]
    rw [← mul_assoc, hr, one_mul]

theorem sframe_toLocal (r : ℝ) (hr : r * r = 1) (p x : P) :
    (sframe r hr p).toLocal x = r • (x - p) := by
  ext i; fin_cases i <;> simp [Frame.toLocal, sframe]

theorem sframe_toGlobal (r : ℝ) (hr : r * r = 1) (p u : P) :
    (sframe r hr p).toGlobal u = p + r • u := by
  ext i; fin_cases i <;> simp [Frame.toGlobal, sframe]


open Classical

/-- The axes of `no-multiplicity` with an arbitrary value of the (unassembled) `ids` axis. -/
def axesI (i : PlaneIds) : PlaneAxes := { axes_no_multiplicity with ids := i }

variable {ids : PlaneIds}

section NM
variable {m : ℕ} (alg : PlaneAlgo (axesI ids) (m + 2))

/-- The view-to-displacement algorithm of the variant module that a generated algorithm
induces: the set of points, in the robot's own frame, becomes the `seen` set of the view, and
the robot's own point is the origin of its frame. -/
noncomputable def valg : NoMultiplicity.Algo := fun V =>
  ofP (alg.compute (⟨0, if h : V.Finite then h.toFinset.image toP else ∅⟩ :
    planeView .none .none 1 (m + 2))).2.2

/-- The `seen` set of a view: all the occupied points in the robot's frame. -/
noncomputable def seenOf (s : Fin (m + 2) → ℝ) (c : NoMultiplicity.Config (m + 2))
    (i : Fin (m + 2)) : Finset P :=
  Finset.univ.image fun j => toP (s i • (c j - c i))

theorem valg_view (s : Fin (m + 2) → ℝ) (c : NoMultiplicity.Config (m + 2)) (i : Fin (m + 2)) :
    valg alg (NoMultiplicity.view s c i)
      = ofP (alg.compute (⟨0, seenOf s c i⟩ : planeView .none .none 1 (m + 2))).2.2 := by
  have hfin : (NoMultiplicity.view s c i).Finite :=
    (Set.finite_range c).image _
  have : hfin.toFinset.image toP = seenOf s c i := by
    ext x
    simp [seenOf, NoMultiplicity.view, Set.Finite.mem_toFinset]
  simp only [valg, dif_pos hfin, this]


/-- The configuration of the generated engine with the positions of a variant configuration. -/
noncomputable def posEx (c : NoMultiplicity.Config (m + 2)) :
    Configuration (PlaneAlgo.system (axesI ids) alg)
      (planeState (axesI ids).memory) :=
  fun i => ((toP (c i), ()), ())

/-- The adversary of the generated engine that realises the frames `s` of the variant. -/
noncomputable def advNM (s : Fin (m + 2) → ℝ) (hs : ∀ i, s i * s i = 1)
    (c : NoMultiplicity.Config (m + 2)) : PlaneAdv (m + 2) :=
  ⟨fun i => sframe (s i) (hs i) (toP (c i)), fun _ => 1⟩

theorem look_NM (s : Fin (m + 2) → ℝ) (hs : ∀ i, s i * s i = 1)
    (c : NoMultiplicity.Config (m + 2)) (i : Fin (m + 2)) :
    planeSnapshot.view (d := (axesI ids).multiplicity.level) (c := alg.c) (n := m + 2)
      (axesI ids).memory.access
      ((PlaneAlgo.system (axesI ids) alg).look (advNM s hs c)
        (fun j => (posEx alg c j).1) i)
      = (⟨0, seenOf s c i⟩ : planeView .none .none 1 (m + 2)) := by
  show (⟨(sframe (s i) (hs i) (toP (c i))).toLocal (toP (c i)),
    Multiplicity.observe .none (visiblePositions .unlimited (sframe (s i) (hs i) (toP (c i)))
      (fun j => toP (c j)) i)⟩ : View .none) = ⟨0, seenOf s c i⟩
  have hseen : Multiplicity.observe .none (visiblePositions .unlimited
      (sframe (s i) (hs i) (toP (c i))) (fun j => toP (c j)) i) = seenOf s c i := by
    ext x
    rw [Multiplicity.observe_none_mem]
    simp only [visiblePositions, visibleRobots, Visibility.Sees, SeesUnlimited, seenOf,
      Finset.mem_image, Finset.mem_univ, true_and, Multiset.mem_cons, Multiset.mem_map]
    simp only [sframe_toLocal]
    have key : ∀ j, s i • (toP (c j) - toP (c i)) = toP (s i • (c j - c i)) := by
      intro j; rw [toP_smul, toP_sub]
    constructor
    · rintro (h | ⟨a, -, h⟩)
      · exact ⟨i, by rw [h, key]⟩
      · exact ⟨a, by rw [← key, h]⟩
    · rintro ⟨a, h⟩
      by_cases ha : a = i
      · subst ha; left; rw [← h, key]
      · right
        exact ⟨a, by simp [ha], by rw [key, h]⟩
  rw [hseen, sframe_toLocal]
  simp

theorem step_NM (s : Fin (m + 2) → ℝ) (hs : ∀ i, s i * s i = 1)
    (c : NoMultiplicity.Config (m + 2)) (A : Finset (Fin (m + 2))) :
    step (PlaneAlgo.system (axesI ids) alg)
        (PlaneAlgo.algorithm (axesI ids) alg) (↑A : Set (Fin (m + 2)))
        (advNM s hs c) (posEx alg c)
      = posEx alg (NoMultiplicity.nxt (valg alg) s c A) := by
  funext i
  by_cases hi : i ∈ A
  · have h1 := step_active_position (PlaneAlgo.system (axesI ids) alg)
      (PlaneAlgo.algorithm (axesI ids) alg) (↑A : Set (Fin (m + 2)))
      (advNM s hs c) (posEx alg c) (i := i) (Finset.mem_coe.2 hi)
    have hl := look_NM alg s hs c i
    have hpos : ((step (PlaneAlgo.system (axesI ids) alg)
        (PlaneAlgo.algorithm (axesI ids) alg) (↑A : Set (Fin (m + 2)))
        (advNM s hs c) (posEx alg c) i).1.1 : P) = toP (NoMultiplicity.nxt (valg alg) s c A i) := by
      rw [h1]
      show stopPoint (toP (c i)) ((sframe (s i) (hs i) (toP (c i))).toGlobal
        (alg.compute (planeSnapshot.view (d := (axesI ids).multiplicity.level)
          (c := alg.c) (n := m + 2) (axesI ids).memory.access
          ((PlaneAlgo.system (axesI ids) alg).look (advNM s hs c)
            (fun j => (posEx alg c j).1) i))).2.2) 1 1 = _
      rw [hl, stopPoint, dif_pos le_rfl, sframe_toGlobal]
      simp only [NoMultiplicity.nxt, hi, if_true, NoMultiplicity.dest]
      rw [valg_view alg s c i]
      rw [toP_add, toP_smul, toP_ofP, inv_eq_of_mul_eq_one_right (hs i)]
    exact Prod.ext (Prod.ext hpos rfl) rfl
  · have hi' : i ∉ (↑A : Set (Fin (m + 2))) := by simpa using hi
    have := step_inactive (PlaneAlgo.system (axesI ids) alg)
      (PlaneAlgo.algorithm (axesI ids) alg) (↑A : Set (Fin (m + 2)))
      (advNM s hs c) (posEx alg c) hi'
    rw [this]
    simp [posEx, NoMultiplicity.nxt, hi]

end NM

/-- **No algorithm gathers from a start with distinct points** (Prencipe2007Impossibility,
Theorem 2, and Suzuki-Yamashita for two robots), in the generated model with the axes of
`no-multiplicity`: SSYNC, oblivious, no multiplicity detection, no common frame, unlimited
visibility, non-rigid moves.  The bridge: the algorithm `valg alg` of the variant module, and
its adversary (frames `+-1`, the schedule `act`) run in the generated engine (`step_NM`). -/
theorem not_solves (goal : PlaneGoal) (hg : goal.family = .gathering) {m : ℕ}
    (prog : PlaneProgram (axesI ids) (m + 2))
    (hadm : (partsOf (axesI ids) goal).Admissible (axesI ids) goal prog)
    (inst : PlaneInstance (m + 2))
    (hwf : (partsOf (axesI ids) goal).WellFormed (axesI ids) goal ⟨m + 2, inst⟩)
    (hinj : Function.Injective inst.start) :
    ¬ (compose (axesI ids) goal (partsOf (axesI ids) goal)).Solves ⟨m + 2, prog, hadm⟩
      ⟨⟨m + 2, inst⟩, hwf⟩ := by
  intro hs'
  obtain ⟨-, hs⟩ := hs'
  -- the program runs with the pattern of the instance filled in
  generalize prog.at inst.pattern = alg at hs
  haveI : NeZero (m + 2) := ⟨by omega⟩
  let alg' := valg alg
  let c0 : NoMultiplicity.Config (m + 2) := fun i => ofP (inst.start i)
  have hc0 : ∀ i, toP (c0 i) = inst.start i := fun i => toP_ofP _
  have hinj' : Function.Injective c0 := fun i j h => hinj (by rw [← hc0 i, ← hc0 j, h])
  have hsg : ∀ i, NoMultiplicity.sg m i * NoMultiplicity.sg m i = 1 := by
    intro i; unfold NoMultiplicity.sg; split_ifs <;> norm_num
  let sch : ℕ → Finset (Fin (m + 2)) := fun t => NoMultiplicity.act alg' m t (NoMultiplicity.exec alg' m c0 t)
  have hfair : NoMultiplicity.Fair sch := NoMultiplicity.fair_exec (alg := alg') c0 hinj'
  let ex : Execution (PlaneAlgo.system (axesI ids) alg)
      (PlaneAlgo.algorithm (axesI ids) alg) :=
    { conf := fun t => posEx alg (NoMultiplicity.run alg' (NoMultiplicity.sg m) sch c0 t)
      sched := fun t => (↑(sch t) : Set (Fin (m + 2)))
      adv := fun t => advNM (NoMultiplicity.sg m) hsg
        (NoMultiplicity.run alg' (NoMultiplicity.sg m) sch c0 t)
      step_eq := fun t => by
        rw [NoMultiplicity.run, step_NM] }
  have hssync : IsSSync ex.sched := by
    refine ⟨fun t => ?_, fun a t => ?_⟩
    · obtain ⟨i, hi⟩ := hfair.nonempty t
      exact ⟨i, Finset.mem_coe.2 hi⟩
    · obtain ⟨t', ht', h⟩ := hfair.infinitely a t
      exact ⟨t', ht', Finset.mem_coe.2 h⟩
  have hres := hs rfl ex.toRun
    (by
      funext i
      show ((toP (c0 i), ()), ()) = ((inst.start (Fin.cast rfl.symm i), alg.initLight), alg.init)
      simp [hc0]
      rfl)
    (show IsSSync ex.sched from hssync)
    (by intro t i; exact Subgroup.mem_top _)
    ((Parts.none_holdsRun (partsOf (axesI ids) goal) ex.toRun rfl).2 ex.noFaults)
  replace hres := (Parts.gathering_goalRun_none (partsOf (axesI ids) goal) ex.toRun _
    (goalOf_gathering hg) rfl).1 hres
  simp only [gatheringHolds, Survey.Gathering.Gathers, Specs.GathersPlane] at hres
  obtain ⟨T', p, hp⟩ := hres
  have hg' : NoMultiplicity.Gathered (NoMultiplicity.run alg' (NoMultiplicity.sg m) sch c0 T') := by
    intro i j
    have h1 : toP (NoMultiplicity.run alg' (NoMultiplicity.sg m) sch c0 T' i) = p := hp T' le_rfl i
    have h2 : toP (NoMultiplicity.run alg' (NoMultiplicity.sg m) sch c0 T' j) = p := hp T' le_rfl j
    exact toP_injective (h1.trans h2.symm)
  rw [NoMultiplicity.run_eq_exec] at hg'
  exact NoMultiplicity.notGathered (alg := alg') c0 hinj' T' hg'

/-- **The question form**: no algorithm of any team `k` with `2 <= k` gathers from every
admitted instance. -/
theorem ssync_question (goal : PlaneGoal) (hg : goal.family = .gathering)
    (h2 : ∀ k, TeamOk goal.team k → 2 ≤ k) :
    Question (compose (axesI ids) goal (partsOf (axesI ids) goal)) Bound.finite Bound.finite
      Bound.finite Bound.finite := by
  rintro ⟨⟨k, alg, hadm⟩, -, -, -, -, -, hall⟩
  have hk : 2 ≤ k := h2 k hadm.2.2
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  let inst : PlaneInstance (m + 2) := ⟨fun i => toP (((i : ℕ) : ℝ), (0 : ℝ)), 0⟩
  have hinj : Function.Injective inst.start := by
    intro i j hij
    have := congrArg ofP hij
    simp only [inst, ofP_toP] at this
    have : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := congrArg Prod.fst this
    exact Fin.ext (by exact_mod_cast this)
  have hwf : (partsOf (axesI ids) goal).WellFormed (axesI ids) goal ⟨m + 2, inst⟩ := by
    refine ⟨hadm.2.2, trivial, ?_⟩
    show (goalOf goal).start _ _ _
    rw [goalOf_gathering hg]
    simp [Assumptions.Family.Gathering.Goal.meaning, axesI, axes_no_multiplicity]
  exact not_solves goal hg alg hadm inst hwf hinj (hall ⟨⟨m + 2, inst⟩, hwf⟩ rfl)

theorem no_multiplicity_question :
    Question (Compose.compose axes_no_multiplicity goal_no_multiplicity parts_no_multiplicity)
      Bound.finite Bound.finite Bound.finite Bound.finite :=
  ssync_question goal_no_multiplicity rfl (fun k hk => by
    have : 3 ≤ k := hk
    omega)

theorem two_ssync_question :
    Question (Compose.compose axes_two_ssync goal_two_ssync parts_two_ssync)
      Bound.finite Bound.finite Bound.finite Bound.finite :=
  ssync_question goal_two_ssync rfl (fun k hk => by
    have : k = 2 := hk
    omega)

/-- The anonymous case (`ids = homonymous 1`, one identifier) of the homonymous variant. -/
theorem homonymous_question :
    Question (Compose.compose axes_homonymous goal_homonymous parts_homonymous)
      Bound.finite Bound.finite Bound.finite Bound.finite :=
  ssync_question (ids := .homonymous 1) goal_homonymous rfl (fun k hk => by
    have : 2 ≤ k := hk
    omega)

end MobilityMatters.Survey.Gathering.Bridge
