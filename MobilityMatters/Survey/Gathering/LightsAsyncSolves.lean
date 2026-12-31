module

public import MobilityMatters.Survey.Gathering.LightsAsyncOneColour
public import MobilityMatters.Survey.Gathering.ThreeColourSolves
public import MobilityMatters.Survey.Gathering.TeamShapes

@[expose] public section

/-!
# A three-robot solver of the generated full-light ASYNC model (`lights-async`)

The row `obligation_lb_Prencipe2007Impossibility_lights_async_0` (one colour does not suffice)
is proved in `LightsAsyncOneColour`; until 6 Nov 2026 it was booked `PROVED (VACUOUS)` because
no program was proved to meet the goal in `model_lights_async`.  This file supplies the missing
half of the non-vacuity rule: the three-colour full-light program of `ThreeColourWitness`
(proved for `model_lights_ssync` in `ThreeColourSolves`) gathers every three-robot instance of
the **ASYNC** model.

**Superseded on 11 Nov 2026.**  The plane assembler's ASYNC runs are now event runs
(`Assemble/PlaneEventModel.lean`: stale snapshots, robots seen while moving).  The solver below
compresses the empty rounds of a fair round schedule and applies the SSYNC proof: it is a round
proof, so it is kept, as `algorithm_solves_ssync` / `three_robot_claim_ssync`, for the
**atomic-round reading** of ASYNC (`{ axes_lights_async with atomicAsync := true }`) only.  Rows 60
    and 61 are STATED
ONLY.  The one-colour lower bound of row 62 (`LightsAsyncOneColour`) holds under the event
semantics (its round counter-execution is an event run); the smaller value is admitted
(`lights_async_small_admitted`), but its solver half is pending: PROVED (NON-VACUITY PENDING).
-/

namespace MobilityMatters.Survey.Gathering.LightsAsyncSolves

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Schedule MobilityMatters.Assemble.Plane MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.Bridge
open MobilityMatters.Survey.Gathering.ThreeColourNative
open MobilityMatters.Variants.Gathering.ThreeColourWitness
open MobilityMatters.Variants.Gathering.ThreeColourPhases
open MobilityMatters.Assemble.Plane.Compose (compose composeT solves_iff_runs
  composeT_claim_exact_of_solver composeT_questionOnT_colours_of_questionOn)
open MobilityMatters.Assemble.Plane.SplitCheck (partsOf memoryOf_access)

/-! ## Removing the empty rounds of a fair schedule -/

section Compress

variable {ι X C : Type*} (σ : RoundSchedule ι)

/-- The first round at or after `m` in which somebody is active. -/
noncomputable def nextActive (hinf : ∀ m, ∃ r, m ≤ r ∧ (σ r).Nonempty) (m : ℕ) : ℕ :=
  Nat.find (hinf m)

/-- The `s`-th round in which somebody is active. -/
noncomputable def activeRound (hinf : ∀ m, ∃ r, m ≤ r ∧ (σ r).Nonempty) : ℕ → ℕ
  | 0 => nextActive σ hinf 0
  | s + 1 => nextActive σ hinf (activeRound hinf s + 1)

variable {σ} (hinf : ∀ m, ∃ r, m ≤ r ∧ (σ r).Nonempty)

theorem nextActive_spec (m : ℕ) : m ≤ nextActive σ hinf m ∧ (σ (nextActive σ hinf m)).Nonempty :=
  Nat.find_spec (hinf m)

theorem nextActive_le {m r : ℕ} (hm : m ≤ r) (hr : (σ r).Nonempty) : nextActive σ hinf m ≤ r :=
  Nat.find_min' (hinf m) ⟨hm, hr⟩

theorem empty_before {m r : ℕ} (hm : m ≤ r) (hr : r < nextActive σ hinf m) : σ r = ∅ := by
  have h := Nat.find_min (hinf m) hr
  rw [← Set.not_nonempty_iff_eq_empty]
  exact fun hne => h ⟨hm, hne⟩

theorem activeRound_succ_gt (s : ℕ) : activeRound σ hinf s < activeRound σ hinf (s + 1) :=
  Nat.lt_of_succ_le (nextActive_spec hinf _).1

theorem activeRound_strictMono : StrictMono (activeRound σ hinf) :=
  strictMono_nat_of_lt_succ (activeRound_succ_gt hinf)

theorem activeRound_nonempty (s : ℕ) : (σ (activeRound σ hinf s)).Nonempty := by
  cases s with
  | zero => exact (nextActive_spec hinf 0).2
  | succ s => exact (nextActive_spec hinf _).2

/-- Every round `t` lies in a block `(activeRound (s-1), activeRound s]` (or `[0, activeRound 0]`)
whose rounds before `activeRound s` are all empty. -/
theorem block_of (t : ℕ) : ∃ s, t ≤ activeRound σ hinf s ∧
    ∀ r, t ≤ r → r < activeRound σ hinf s → σ r = ∅ := by
  have hex : ∃ s, t ≤ activeRound σ hinf s :=
    ⟨t, (activeRound_strictMono hinf).id_le t⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun r htr hr => ?_⟩
  cases hs : Nat.find hex with
  | zero =>
    rw [hs] at hr
    exact empty_before hinf (Nat.zero_le r) hr
  | succ s =>
    rw [hs] at hr
    have hlt : ¬ t ≤ activeRound σ hinf s := Nat.find_min hex (by omega)
    exact empty_before hinf (by omega) hr

/-- An active round of the schedule is one of the rounds `activeRound s`. -/
theorem active_is_activeRound {r : ℕ} (hr : (σ r).Nonempty) : ∃ s, activeRound σ hinf s = r := by
  obtain ⟨s, hs, hempty⟩ := block_of hinf r
  refine ⟨s, le_antisymm ?_ hs⟩
  by_contra hlt
  push Not at hlt
  have h := hempty r le_rfl hlt
  rw [h] at hr
  exact Set.not_nonempty_empty hr

variable (F : Set ι → X → C → C) (hF : ∀ x c, F ∅ x c = c)
  (cfg : ℕ → C) (τ : ℕ → X) (hrec : ∀ t, cfg (t + 1) = F (σ t) (τ t) (cfg t))
include hF hrec

/-- Across empty rounds the configuration does not change. -/
theorem const_of_empty (a : ℕ) : ∀ d, (∀ r, a ≤ r → r < a + d → σ r = ∅) → cfg (a + d) = cfg a
  | 0, _ => rfl
  | d + 1, h => by
    rw [← Nat.add_assoc, hrec, h (a + d) (by omega) (by omega), hF]
    exact const_of_empty a d (fun r h1 h2 => h r h1 (by omega))

theorem cfg_eq_block {t s : ℕ} (hts : t ≤ activeRound σ hinf s)
    (he : ∀ r, t ≤ r → r < activeRound σ hinf s → σ r = ∅) :
    cfg (activeRound σ hinf s) = cfg t := by
  have h := const_of_empty F hF cfg τ hrec t (activeRound σ hinf s - t)
    (fun r h1 h2 => he r h1 (by omega))
  rwa [Nat.add_sub_of_le hts] at h

end Compress

/-- **Removing the empty rounds of a fair round schedule.**  For a step `F` that does nothing
when nobody is active, every run under a fair schedule, read at its non-empty rounds `n s`, is a
run under a fair SSYNC schedule (every round non-empty) with the same start, and every
configuration of the run is the configuration at some `n s`, with `s ≥ T` once the round is
past `n T`. -/
theorem compress {ι X C : Type*} [Nonempty ι] (F : Set ι → X → C → C)
    (hF : ∀ x c, F ∅ x c = c) (σ : RoundSchedule ι) (hfair : σ.Fair)
    (cfg : ℕ → C) (τ : ℕ → X) (hrec : ∀ t, cfg (t + 1) = F (σ t) (τ t) (cfg t)) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ IsSSync (fun s => σ (n s)) ∧ cfg (n 0) = cfg 0 ∧
      (∀ s, cfg (n (s + 1)) = F (σ (n s)) (τ (n s)) (cfg (n s))) ∧
      (∀ t, ∃ s, cfg t = cfg (n s) ∧ ∀ T, n T ≤ t → T ≤ s) := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  have hinf : ∀ m, ∃ r, m ≤ r ∧ (σ r).Nonempty := fun m =>
    let ⟨r, hr, ha⟩ := hfair a m
    ⟨r, hr, ⟨a, ha⟩⟩
  have hmono := activeRound_strictMono hinf
  refine ⟨activeRound σ hinf, hmono, ⟨activeRound_nonempty hinf, ?_⟩, ?_, ?_, ?_⟩
  · intro b s
    obtain ⟨r, hr, hb⟩ := hfair b (activeRound σ hinf s)
    obtain ⟨s', hs'⟩ := active_is_activeRound hinf ⟨b, hb⟩
    refine ⟨s', ?_, by simpa only [hs'] using hb⟩
    exact hmono.le_iff_le.mp (hs' ▸ hr)
  · exact cfg_eq_block hinf F hF cfg τ hrec (Nat.zero_le _)
      (fun r _ hr => empty_before hinf (Nat.zero_le r) hr)
  · intro s
    have h1 : activeRound σ hinf s + 1 ≤ activeRound σ hinf (s + 1) := activeRound_succ_gt hinf s
    rw [cfg_eq_block hinf F hF cfg τ hrec h1
      (fun r h1 h2 => empty_before hinf h1 h2), hrec]
  · intro t
    obtain ⟨s, hts, he⟩ := block_of hinf t
    refine ⟨s, (cfg_eq_block hinf F hF cfg τ hrec hts he).symm, fun T hT => ?_⟩
    exact hmono.le_iff_le.mp (hT.trans hts)

/-! ## The three-colour program in the ASYNC model -/

/-- The three-colour program as a program of the ASYNC axes (the program type reads the memory
and the multiplicity axes only, which are those of `axes_lights_ssync`). -/
noncomputable def planeAlgorithmAsync : PlaneAlgo { axes_lights_async with
    atomicAsync := true } 3 :=
  ⟨planeAlgorithm.c, planeAlgorithm.init, planeAlgorithm.initLight, planeAlgorithm.compute,
    planeAlgorithm.keep, planeAlgorithm.halt⟩

theorem planeAlgorithmAsync_admissible :
    (partsOf { axes_lights_async with atomicAsync := true } goal_lights_async).AlgoAdmissible {
        axes_lights_async with atomicAsync := true } goal_lights_async planeAlgorithmAsync := by
  refine ⟨lightConstraint_both _, ?_, ?_⟩
  · intro s s' v
    rfl
  · simp [TeamOk, goal_lights_async, Problems.GatherThreePlus]

/-- One engine round of the ASYNC model is the analytical round `globalStep` (the system is the
one of the SSYNC model). -/
theorem native_step_async (active : Set (Fin 3)) (adv : PlaneAdv 3)
    (cfg : Configuration (PlaneAlgo.system { axes_lights_async with atomicAsync := true }
        planeAlgorithmAsync)
      (planeState { axes_lights_async with atomicAsync := true }.memory)) :
    (fun i => (Common.step (PlaneAlgo.system { axes_lights_async with atomicAsync := true }
        planeAlgorithmAsync)
      (PlaneAlgo.algorithm { axes_lights_async with atomicAsync := true } planeAlgorithmAsync)
          active adv cfg i).1) =
      globalStep active adv.travel (fun i => (cfg i).1) :=
  native_step active adv cfg

/-- Nobody active, nothing moves. -/
theorem globalStep_empty (τ : Fin 3 → ℝ) (c : Fin 3 → P × Fin 3) : globalStep ∅ τ c = c := by
  funext i
  simp [globalStep]

/-- **Every fair round execution of the program gathers** (no non-emptiness of the rounds is
needed: the empty rounds are compressed away). -/
theorem native_gathers_async
    (e : Execution (planeAlgorithmAsync.system { axes_lights_async with atomicAsync := true })
      (planeAlgorithmAsync.algorithm { axes_lights_async with atomicAsync := true }))
    (hfair : e.sched.Fair) (h0 : ∀ i, (e.conf 0 i).1.2 = A) :
    ∃ T g, ∀ t ≥ T, ∀ i, (e.conf t i).1.1 = g := by
  obtain ⟨n, -, hss, hn0, hstep, hcover⟩ :=
    compress globalStep (fun τ c => globalStep_empty τ c) e.sched hfair
      (fun t i => (e.conf t i).1) (fun t => (e.adv t).travel)
      (fun t => by rw [e.step_eq t]; exact native_step_async _ _ _)
  obtain ⟨T, g, hT⟩ := ThreeColourSolves.global_gathers (fun s i => (e.conf (n s) i).1)
    (fun s => e.sched (n s)) (fun s => (e.adv (n s)).travel) hss
    (fun i => by
      have h : (e.conf (n 0) i).1 = (e.conf 0 i).1 := congrFun hn0 i
      rw [h]
      exact h0 i)
    hstep
  refine ⟨n T, g, fun t ht i => ?_⟩
  obtain ⟨s, hs, hsT⟩ := hcover t
  have h : (e.conf t i).1.1 = (e.conf (n s) i).1.1 := congrArg Prod.fst (congrFun hs i)
  rw [h]
  exact hT s (hsT T ht) i

/-- The three-colour program as an algorithm of the fixed-team ASYNC model. -/
noncomputable def algorithm : (compose { axes_lights_async with atomicAsync := true }
    goal_lights_async (partsOf { axes_lights_async with atomicAsync := true }
    goal_lights_async)).Algo :=
  ⟨3, PlaneProgram.ofAlgo planeAlgorithmAsync,
    (Compose.Parts.admissible_ofAlgo _ _ planeAlgorithmAsync_admissible.1
        planeAlgorithmAsync_admissible.2.1 planeAlgorithmAsync_admissible.2.2)⟩

/-- **The program solves every admitted three-robot world of the ASYNC model** under the **atomic-round** reading of ASYNC
(superseded 11 Nov 2026), from arbitrary starts, frames with common chirality, and non-rigid interruptions. -/
theorem algorithm_solves_ssync (w : (compose { axes_lights_async with atomicAsync := true }
    goal_lights_async (partsOf { axes_lights_async with atomicAsync := true }
    goal_lights_async)).World)
    (hadmit : (compose { axes_lights_async with atomicAsync := true } goal_lights_async (partsOf {
        axes_lights_async with atomicAsync := true } goal_lights_async)).admits algorithm w) :
    (compose { axes_lights_async with atomicAsync := true } goal_lights_async (partsOf {
        axes_lights_async with atomicAsync := true } goal_lights_async)).Solves algorithm w := by
  have hev : ¬ ((partsOf { axes_lights_async with atomicAsync := true } goal_lights_async).readings
      { axes_lights_async with atomicAsync := true } goal_lights_async).events :=
    fun h => by cases h.2
  refine (solves_iff_runs _ hev _ _).2 ⟨hadmit, ?_⟩
  rintro h e ⟨he0, hs, _hf, hfl⟩
  have hn : NoFaults e := (Compose.Parts.none_holdsRun
    (partsOf { axes_lights_async with atomicAsync := true } goal_lights_async) e rfl).1 hfl
  have h0 : ∀ i, (e.conf 0 i).1.2 = A := by
    intro i
    rw [he0]
    rfl
  exact native_gathers_async (e.toExecution hn) hs.1 h0

/-! ## The uniform model -/

/-- **A uniform solver on the team three**, under atomic rounds: one program with three colours
meets the goal on every instance of `(composeT { axes_lights_async with atomicAsync := true }
    goal_lights_async (partsOf { axes_lights_async with atomicAsync := true } goal_lights_async)
    (memoryOf_access _))` whose team is three. -/
theorem three_robot_claim_ssync :
    ClaimT (composeT { axes_lights_async with atomicAsync := true } goal_lights_async (partsOf {
        axes_lights_async with atomicAsync := true } goal_lights_async) (memoryOf_access _))
        (Bound.exact 3) (Bound.atMost (fun _ => 3)) .finite .finite :=
  composeT_claim_exact_of_solver _ _ algorithm 3 (le_of_eq rfl)
    ⟨⟨⟨3, Compose.spreadInstance 3⟩, by change 3 ≤ 3; omega, trivial, trivial⟩, rfl⟩
    algorithm_solves_ssync

/-- **The one-colour lower bound on the team three**: no uniform one-colour program meets the
goal on the three-robot instances (the fixed-team impossibility of `LightsAsyncOneColour`, at
the team three). -/
theorem three_robot_one_colour :
    QuestionOnT model_lights_async (fun _ => True) (Bound.exact 3) (Bound.atMost (fun _ => 1))
      .finite .finite :=
  composeT_questionOnT_colours_of_questionOn _ _ _ 3 1
    LightsAsyncOneColour.obligation_lb_Prencipe2007Impossibility_lights_async_0_fixed

/-- **The smaller value is admitted** (half of the non-vacuity of the row
`obligation_lb_Prencipe2007Impossibility_lights_async_0`): a uniform one-colour program covers an
instance of three distinct points.  The other half, a solver of the event-level model, is
**pending** since 11 Nov 2026 (the three-colour solver is a round proof:
`three_robot_claim_ssync`), so the row is PROVED (NON-VACUITY PENDING). -/
theorem lights_async_small_admitted :
    ∃ (u : model_lights_async.Algo) (w : model_lights_async.World),
      Covers model_lights_async (Bound.exact 3) 0 u w ∧ model_lights_async.coloursAt u w = 1 ∧
        Function.Injective w.1.2.start := by
  · -- the idle one-colour program on three distinct points of a line (as `small_admitted`)
    let a := idlePlaneAlgo axes_lights_async 3
    have ha : parts_lights_async.AlgoAdmissible axes_lights_async goal_lights_async a :=
      Compose.Parts.idle_algoAdmissible parts_lights_async rfl (by change 3 ≤ 3; omega)
    let inst : PlaneInstance 3 := ⟨fun i => toP (((i : ℕ) : ℝ), (0 : ℝ)), 0⟩
    let w : (Compose.compose axes_lights_async goal_lights_async parts_lights_async).World :=
      ⟨⟨3, inst⟩, ⟨by change 3 ≤ 3; omega, trivial, trivial⟩⟩
    let alg : (Compose.compose axes_lights_async goal_lights_async parts_lights_async).Algo :=
      ⟨3, PlaneProgram.ofAlgo a, (Compose.Parts.admissible_ofAlgo _ _ ha.1 ha.2.1 ha.2.2)⟩
    have hw : (Compose.compose axes_lights_async goal_lights_async
        parts_lights_async).admits alg w := rfl
    obtain ⟨u, hu, hcu⟩ := TeamClass.assembleT_coloursAt_of_old _ _ alg w hw
    refine ⟨u, w, ⟨hu.1, rfl⟩, hcu.trans rfl, ?_⟩
    intro i j hij
    have h := congrArg ofP hij
    simp only [w, inst, ofP_toP] at h
    have h' : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := congrArg Prod.fst h
    exact Fin.ext (by exact_mod_cast h')

/-- The row itself, re-exported next to its non-vacuity witness. -/
theorem obligation_lb_Prencipe2007Impossibility_lights_async_0_discharged :
    Claims.gathering.obligation_lb_Prencipe2007Impossibility_lights_async_0 model_lights_async
      model_lights_async_assumptions :=
  LightsAsyncOneColour.obligation_lb_Prencipe2007Impossibility_lights_async_0

end MobilityMatters.Survey.Gathering.LightsAsyncSolves
