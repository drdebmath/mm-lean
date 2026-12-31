module

public import MobilityMatters.Survey.Gathering.Models.TwoLightsCrash
public import MobilityMatters.Assemble.Plane.ComposeFacts

@[expose] public section

/-!
# The adaptive SSYNC execution for two-light indulgent rendezvous

The scheduler is the four-case adversary in Bramas et al. (2023),
Theorem 1, using Lemma 1's crash-rescue argument. Frames are the common identity
compass frames and moves are rigid. The generated goal requires ordinary
gathering on every consistent no-crash witness and reaching the actual crash
point on every consistent one-crash witness.

| paper proof step | native Lean theorem | status |
|---|---|---|
| four-case scheduler preserves distinct positions | `next_separated`, `adaptive_never_gathers` | PROVED |
| a starved suffix is a valid one-crash execution | `starvedCrash` | DEFINED with proved prefix and frozen-suffix fields |
| the one-crash execution admits a fair schedule | `crashRun_fair` | PROVED |
| Lemma 1 implies fairness of the adaptive execution | `adaptive_fair` | PROVED |
| Theorem 1: no indulgent rendezvous algorithm in SSYNC | `two_lights_crash_question` | PROVED; paired certificates in `FaultNonvacuity` |

The fairness proof preserves the entire native configuration, including lights
and internal state. If robot `i` is starved from round `T`, its configuration is
frozen. The same trace, with both robots named in the schedule after `T`, has a
single crash at `T`; naming the crashed robot does not move it. The other robot
follows exactly the same steps. The rescue goal would force a collision,
contradicting the scheduler's invariant. Thus neither robot can be starved. The
no-crash goal then contradicts the same invariant on the fair adaptive run.

No view-equivalence, adversary, simulation, or fairness certificate is assumed
by the final generated-model theorem. `FaultNonvacuity.indulgent_nonvacuity` supplies the separately checked
robust-instance and distinct-start execution certificates.
-/

namespace MobilityMatters.Survey.Gathering.IndulgentBridge

open MobilityMatters.Assemble.Plane MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Survey.Gathering.Models
open Classical

abbrev Ax := axes_two_lights_crash

variable (alg : PlaneAlgo Ax 2)

def adv : (PlaneAlgo.system Ax alg).Adv := ⟨fun _ => compassFrame, fun _ => 1⟩

noncomputable def target (c : Configuration (PlaneAlgo.system Ax alg) (planeState Ax.memory))
    (i : Fin 2) : P :=
  compassFrame.toGlobal (alg.compute
    (planeSnapshot.view Ax.memory.access
      ((PlaneAlgo.system Ax alg).look (adv alg) (fun j => (c j).1) i))).2.2

noncomputable def active (c : Configuration (PlaneAlgo.system Ax alg) (planeState Ax.memory)) : Set (Fin 2) :=
  let p := (c 0).1.1
  let q := (c 1).1.1
  let d₀ := target alg c 0
  let d₁ := target alg c 1
  if d₀ = p then {0} else if d₀ ≠ q then {0}
  else if d₁ ≠ q then {0, 1} else {1}

noncomputable def next (c : Configuration (PlaneAlgo.system Ax alg) (planeState Ax.memory)) :=
  step (PlaneAlgo.system Ax alg) (PlaneAlgo.algorithm Ax alg) (active alg c)
    (adv alg) c

noncomputable def runConf (c₀ : Configuration (PlaneAlgo.system Ax alg) (planeState Ax.memory)) :
    ℕ → Configuration (PlaneAlgo.system Ax alg) (planeState Ax.memory)
  | 0 => c₀
  | t + 1 => next alg (runConf c₀ t)

theorem target_eq_move (c : Configuration (PlaneAlgo.system Ax alg) (planeState Ax.memory))
    (i : Fin 2) :
    (PlaneAlgo.system Ax alg).move (adv alg) (fun j => (c j).1) i
    (alg.compute (planeSnapshot.view Ax.memory.access
        ((PlaneAlgo.system Ax alg).look (adv alg) (fun j => (c j).1) i))).2.2 =
      target alg c i := by
  rfl

theorem active_nonempty (c : Configuration (PlaneAlgo.system Ax alg) (planeState Ax.memory)) :
    (active alg c).Nonempty := by
  dsimp only [active]
  split_ifs <;> simp

theorem next_separated (c : Configuration (PlaneAlgo.system Ax alg) (planeState Ax.memory))
    (hsep : (c 0).1.1 ≠ (c 1).1.1) : (next alg c 0).1.1 ≠ (next alg c 1).1.1 := by
  have ht0 := target_eq_move alg c 0
  have ht1 := target_eq_move alg c 1
  change (step _ _ (active alg c) (adv alg) c 0).1.1 ≠
    (step _ _ (active alg c) (adv alg) c 1).1.1
  by_cases h0p : target alg c 0 = (c 0).1.1
  · have ha0 : (0 : Fin 2) ∈ active alg c := by
      dsimp only [active]
      rw [ite_eq_left h0p]
      simp
    have ha1 : (1 : Fin 2) ∉ active alg c := by
      dsimp only [active]
      rw [ite_eq_left h0p]
      simp
    rw [step_active_position _ _ _ _ _ ha0, step_inactive _ _ _ _ _ ha1]
    simp only [PlaneAlgo.algorithm]
    rw [ht0, h0p]
    exact hsep
  · by_cases h0q : target alg c 0 ≠ (c 1).1.1
    · have ha0 : (0 : Fin 2) ∈ active alg c := by
        dsimp only [active]
        rw [ite_eq_right h0p, ite_eq_left h0q]
        simp
      have ha1 : (1 : Fin 2) ∉ active alg c := by
        dsimp only [active]
        rw [ite_eq_right h0p, ite_eq_left h0q]
        simp
      rw [step_active_position _ _ _ _ _ ha0, step_inactive _ _ _ _ _ ha1]
      simp only [PlaneAlgo.algorithm]
      rw [ht0]
      exact h0q
    · have h0q' : target alg c 0 = (c 1).1.1 := by simpa using h0q
      by_cases h1q : target alg c 1 ≠ (c 1).1.1
      · have ha0 : (0 : Fin 2) ∈ active alg c := by
          dsimp only [active]
          rw [ite_eq_right h0p, ite_eq_right (not_not_intro h0q'), ite_eq_left h1q]
          simp
        have ha1 : (1 : Fin 2) ∈ active alg c := by
          dsimp only [active]
          rw [ite_eq_right h0p, ite_eq_right (not_not_intro h0q'), ite_eq_left h1q]
          simp
        rw [step_active_position _ _ _ _ _ ha0, step_active_position _ _ _ _ _ ha1]
        simp only [PlaneAlgo.algorithm]
        rw [ht0, ht1, h0q']
        exact h1q.symm
      · have h1q' : target alg c 1 = (c 1).1.1 := by simpa using h1q
        have ha0 : (0 : Fin 2) ∉ active alg c := by
          dsimp only [active]
          rw [ite_eq_right h0p, ite_eq_right (not_not_intro h0q'), ite_eq_right (not_not_intro h1q')]
          simp
        have ha1 : (1 : Fin 2) ∈ active alg c := by
          dsimp only [active]
          rw [ite_eq_right h0p, ite_eq_right (not_not_intro h0q'), ite_eq_right (not_not_intro h1q')]
          simp
        rw [step_inactive _ _ _ _ _ ha0, step_active_position _ _ _ _ _ ha1]
        simp only [PlaneAlgo.algorithm]
        rw [ht1, h1q']
        exact hsep

variable (c₀ : Configuration (PlaneAlgo.system Ax alg) (planeState Ax.memory))

noncomputable def adaptiveRun : PlaneRun Ax alg where
  conf := runConf alg c₀
  sched := fun t => active alg (runConf alg c₀ t)
  adv := fun _ => adv alg

theorem adaptive_follows : NoFaults (adaptiveRun alg c₀) := by
  intro t i
  rfl

theorem adaptive_never_gathers (hsep : (c₀ 0).1.1 ≠ (c₀ 1).1.1) (t : ℕ) :
    ((adaptiveRun alg c₀).conf t 0).1.1 ≠ ((adaptiveRun alg c₀).conf t 1).1.1 := by
  induction t with
  | zero => exact hsep
  | succ t ih => exact next_separated alg _ ih

/-- The engine at a robot depends on its own activation, not other activations. -/
theorem step_same_activation (A B : Set (Fin 2)) (a : (PlaneAlgo.system Ax alg).Adv)
    (c : Configuration (PlaneAlgo.system Ax alg) (planeState Ax.memory)) (i : Fin 2)
    (h : i ∈ A ↔ i ∈ B) :
    step _ (PlaneAlgo.algorithm Ax alg) A a c i = step _ (PlaneAlgo.algorithm Ax alg) B a c i := by
  simp only [step]
  by_cases hi : i ∈ A
  · simp [hi, h.mp hi]
  · have hb : i ∉ B := fun hb => hi (h.mpr hb)
    simp [hi, hb]

/-- Naming a crashed robot in the schedule restores fairness without moving it. -/
noncomputable def crashRun (T : ℕ) : PlaneRun Ax alg where
  conf := (adaptiveRun alg c₀).conf
  sched := fun t => if t < T then (adaptiveRun alg c₀).sched t else Set.univ
  adv := (adaptiveRun alg c₀).adv

theorem crashRun_fair (T : ℕ) : IsSSync (crashRun alg c₀ T).sched := by
  refine ⟨?_, ?_⟩
  · intro t
    dsimp [crashRun]
    split_ifs
    · exact active_nonempty alg _
    · exact Set.univ_nonempty
  · intro i t
    exact ⟨max T t, le_max_right _ _, by simp [crashRun, not_lt.mpr (le_max_left T t)]⟩

/-- Nonempty activation of two robots forces the other robot to act when one is absent. -/
theorem other_active {i j : Fin 2} (hji : j ≠ i) (t : ℕ)
    (hi : i ∉ (adaptiveRun alg c₀).sched t) : j ∈ (adaptiveRun alg c₀).sched t := by
  obtain ⟨k, hk⟩ := active_nonempty alg (runConf alg c₀ t)
  have hki : k ≠ i := fun h => hi (h ▸ hk)
  have hkj : k = j := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  exact hkj ▸ hk

theorem crashRun_follows_before (T t : ℕ) (ht : t < T) (i : Fin 2) :
    (crashRun alg c₀ T).FollowsStep t i := by
  have h := adaptive_follows alg c₀ t i
  simpa only [RelaxedExecution.FollowsStep, crashRun, ite_eq_left ht] using h

theorem starved_frozen {T : ℕ} {i : Fin 2}
    (hi : ∀ t, T ≤ t → i ∉ (adaptiveRun alg c₀).sched t)
    (t : ℕ) (ht : T ≤ t) :
    (adaptiveRun alg c₀).conf (t + 1) i = (adaptiveRun alg c₀).conf t i :=
  RelaxedExecution.inactive_unchanged (adaptive_follows alg c₀ t i) (hi t ht)

noncomputable def starvedCrash (T : ℕ) (i : Fin 2)
    (hi : ∀ t, T ≤ t → i ∉ (adaptiveRun alg c₀).sched t) : CrashData (crashRun alg c₀ T) where
  crashed := {i}
  crashAt := fun _ => T
  correct := by
    intro t j hj
    have hji : j ≠ i := by simpa using hj
    by_cases ht : t < T
    · exact crashRun_follows_before alg c₀ T t ht j
    · have hja := other_active alg c₀ hji t (hi t (by omega))
      change (adaptiveRun alg c₀).conf (t + 1) j =
        step _ _ (if t < T then (adaptiveRun alg c₀).sched t else Set.univ)
          _ _ j
      rw [ite_eq_right ht]
      exact (adaptive_follows alg c₀ t j).trans
        (step_same_activation alg _ Set.univ _ _ j (by simp [hja]))
  crashes := by
    intro j hj
    have hji : j = i := by simpa using hj
    subst j
    exact ⟨fun t ht => crashRun_follows_before alg c₀ T t ht i,
      fun t ht => starved_frozen alg c₀ hi t ht⟩

theorem frozen_eq {T : ℕ} {i : Fin 2}
    (hi : ∀ t, T ≤ t → i ∉ (adaptiveRun alg c₀).sched t)
    (t : ℕ) (ht : T ≤ t) :
    (adaptiveRun alg c₀).conf t i = (adaptiveRun alg c₀).conf T i := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show T + (s + 1) = (T + s) + 1 by omega,
      starved_frozen alg c₀ hi (T + s) (by omega)]
    exact ih (by omega)

/-- Every native run used here has the common identity frame, allowed by the compass. -/
theorem run_frames (e : PlaneRun Ax alg) (ha : ∀ t, e.adv t = adv alg) :
    (parts_two_lights_crash.readings Ax goal_two_lights_crash).frames 2 alg e := by
  intro t i
  change ((e.adv t : PlaneAdv 2).frames i).similarity ∈ parts_two_lights_crash.frames.group.frames
  simp only [ha t]
  change compassFrame.similarity ∈ MobilityMatters.Common.Plane.compassFrames
  rw [mem_compassFrames_similarity]
  rfl

/-- Theorem 1's fairness argument, with a full crash certificate for every starved suffix. -/
theorem adaptive_fair
    (hsep : (c₀ 0).1.1 ≠ (c₀ 1).1.1)
    (hgoal : ∀ e : PlaneRun Ax alg, e.conf 0 = c₀ → IsSSync e.sched →
      (parts_two_lights_crash.readings Ax goal_two_lights_crash).frames 2 alg e → CrashFaults 1 e →
      (parts_two_lights_crash.readings Ax goal_two_lights_crash).goalRun 2 alg e 0) :
    IsSSync (adaptiveRun alg c₀).sched := by
  refine ⟨fun t => active_nonempty alg _, ?_⟩
  intro i T
  by_contra hn
  push Not at hn
  let d := starvedCrash alg c₀ T i hn
  have hf : AtMostFaulty 1 d.crashed := by
    exact ⟨Set.finite_singleton _, by simp [d, starvedCrash]⟩
  have hr := hgoal (crashRun alg c₀ T) rfl (crashRun_fair alg c₀ T)
    (run_frames alg _ (fun _ => rfl)) ⟨d, hf⟩
  have hres := hr.2 d hf
  have hother : (if i = 0 then (1 : Fin 2) else 0) ≠ i := by fin_cases i <;> simp
  have hh := hres.2 _ (show (if i = 0 then (1 : Fin 2) else 0) ∉ d.crashed by
    simpa [d, starvedCrash] using hother) i (by simp [d, starvedCrash])
  obtain ⟨R, hR⟩ := hh
  have he := hR (max T R) (le_max_right _ _)
  have hfr := congrArg (fun c => c.1.1) (frozen_eq alg c₀ hn (max T R) (le_max_left _ _))
  have hpair : ((adaptiveRun alg c₀).conf (max T R) (if i = 0 then 1 else 0)).1.1 =
      ((adaptiveRun alg c₀).conf (max T R) i).1.1 := he.trans hfr.symm
  fin_cases i
  · exact adaptive_never_gathers alg c₀ hsep _ hpair.symm
  · exact adaptive_never_gathers alg c₀ hsep _ hpair

/-- Theorem 1 (Bramas et al.): a native algorithm cannot both gather without a
crash and rescue the other robot after its crash, under every SSYNC scheduler. -/
theorem no_indulgent_solver
    (hsep : (c₀ 0).1.1 ≠ (c₀ 1).1.1) :
    ¬ (∀ e : PlaneRun Ax alg, e.conf 0 = c₀ → IsSSync e.sched →
      (parts_two_lights_crash.readings Ax goal_two_lights_crash).frames 2 alg e → CrashFaults 1 e →
      (parts_two_lights_crash.readings Ax goal_two_lights_crash).goalRun 2 alg e 0) := by
  intro hgoal
  have hf := adaptive_fair alg c₀ hsep hgoal
  obtain ⟨d, hd, hb⟩ := (adaptive_follows alg c₀).noCrash (f := 1)
  have hr := hgoal (adaptiveRun alg c₀) rfl hf (run_frames alg _ (fun _ => rfl)) ⟨d, hb⟩
  have hres := (hr.2 d hb).1 hd
  obtain ⟨T, p, hp⟩ := hres
  exact adaptive_never_gathers alg c₀ hsep T
    ((hp T le_rfl 0).trans (hp T le_rfl 1).symm)

/-- Every distinct initial placement admits the native counterexample constructed
in Theorem 1, with initial lights and state supplied by the program itself. -/
theorem not_solves_distinct (hadm : parts_two_lights_crash.AlgoAdmissible Ax goal_two_lights_crash alg)
    (inst : PlaneInstance 2)
    (hwf : parts_two_lights_crash.WellFormed Ax goal_two_lights_crash ⟨2, inst⟩)
    (hsep : inst.start 0 ≠ inst.start 1) :
    ¬ (Compose.compose axes_two_lights_crash goal_two_lights_crash parts_two_lights_crash).Solves
      ⟨2, PlaneProgram.ofAlgo alg, Compose.Parts.admissible_ofAlgo parts_two_lights_crash alg hadm.1 hadm.2.1 hadm.2.2⟩
      ⟨⟨2, inst⟩, hwf⟩ := by
  intro hs
  apply no_indulgent_solver alg (PlaneInstance.initialConf Ax alg rfl inst) hsep
  intro e h0 hsync hframes hfaults
  have hfaults' : (parts_two_lights_crash.readings Ax goal_two_lights_crash).faults 2 _ e := hfaults
  exact hs.2 rfl e h0 hsync hframes hfaults'

open MobilityMatters.Formalization

/-- Bramas et al. (2023), Theorem 1, in the exact generated model. Every program
has a distinct admitted initial placement, and the adaptive native scheduler
constructed above defeats it. Non-vacuity is a separate certificate. -/
theorem two_lights_crash_question :
    Question (Compose.compose axes_two_lights_crash goal_two_lights_crash parts_two_lights_crash) Bound.finite Bound.finite Bound.finite Bound.finite := by
  rintro ⟨⟨k, alg, hadm⟩, -, -, -, -, -, hall⟩
  have hk : k = 2 := hadm.2.2
  subst k
  let inst : PlaneInstance 2 := ⟨fun i => !₂[((i : ℕ) : ℝ), 0], 0⟩
  have hwf : parts_two_lights_crash.WellFormed Ax goal_two_lights_crash ⟨2, inst⟩ :=
    ⟨rfl, trivial, trivial⟩
  have hsep : inst.start 0 ≠ inst.start 1 := by
    intro h
    have he := congrArg (fun p : P => p 0) h
    norm_num [inst] at he
  exact not_solves_distinct (alg.at inst.pattern) (Compose.Parts.algoAdmissible_at parts_two_lights_crash hadm _) inst hwf hsep
    (hall ⟨⟨2, inst⟩, hwf⟩ rfl)


end MobilityMatters.Survey.Gathering.IndulgentBridge
