module

public import MobilityMatters.Survey.Gathering.OneColourLower
public import MobilityMatters.Survey.Gathering.TeamClass
public import MobilityMatters.Survey.Gathering.Models.LightsAsync
public import MobilityMatters.Survey.Gathering.Models.LightsSsync
public import MobilityMatters.Survey.Gathering.Models.Assumptions.LightsAsync

@[expose] public section

/-!
# One colour does not suffice for full-light ASYNC gathering (`lights-async`)

The generated models `(Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync)` and
    `(Compose.compose axes_lights_async goal_lights_async parts_lights_async)` differ only
    in the scheduler
axis: memory `lights`, common chirality, non-rigid moves (`δ = 1`), no multiplicity detection,
unlimited visibility, teams `k ≥ 3`.  A program of the ASYNC model is therefore a program of the
SSYNC model (the program type depends on the memory and the multiplicity only), and the native
one-colour counterexecution of `OneColourAdversary.counterexample` (Prencipe's adversary, with
signed frames that preserve chirality) is an execution of the same system.  Its schedule is
fair, so it is the trace of a fair ASYNC execution (`Execution.isFairTrace`): the one-colour
SSYNC impossibility is an ASYNC impossibility.

Status of the row `obligation_lb_Prencipe2007Impossibility_lights_async_0` (11 Nov 2026):
proved under the **event** semantics of ASYNC (the round counter-execution is an event run,
`assemble_solves_holds_round`), the smaller values exist (`small_admitted`), but the solver half
of the non-vacuity was a round proof (`LightsAsyncSolves.three_robot_claim_ssync`): **PROVED
(NON-VACUITY PENDING)**.  The survey's own algorithms
([Nakai2021Asynchronous], 3 colours; [Terai2023Gathering], 10 colours, for every team) are still
not formalised.
-/

namespace MobilityMatters.Survey.Gathering.LightsAsyncOneColour

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
  MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.Bridge

/-- An ASYNC program is an SSYNC program: the two axes have the same memory and multiplicity. -/
def toSsync {k : ℕ} (alg : PlaneAlgo axes_lights_async k) : PlaneAlgo axes_lights_ssync k :=
  ⟨alg.c, alg.init, alg.initLight, alg.compute, alg.keep, alg.halt⟩

/-- **No admissible one-colour program solves an injective instance of `(Compose.compose
  axes_lights_async goal_lights_async parts_lights_async)`.** -/
theorem not_solves {m : ℕ} (alg : PlaneAlgo axes_lights_async (m + 2)) (hc : alg.c = 1)
    (hadm : parts_lights_async.AlgoAdmissible axes_lights_async goal_lights_async alg) (inst :
        PlaneInstance (m + 2))
    (hwf : parts_lights_async.WellFormed axes_lights_async goal_lights_async ⟨m + 2, inst⟩)
    (hinj : Function.Injective inst.start) :
    ¬ (Compose.compose axes_lights_async goal_lights_async parts_lights_async).Solves
      ⟨m + 2, PlaneProgram.ofAlgo alg, (Compose.Parts.admissible_ofAlgo _ _ hadm.1
          hadm.2.1 hadm.2.2)⟩
      ⟨⟨m + 2, inst⟩, hwf⟩ := by
  intro hS
  obtain ⟨e, h0, hss, hfr, hbad⟩ :=
    OneColourAdversary.counterexample (m := m) (toSsync alg) hc inst hinj
  let e' : Execution (alg.system axes_lights_async) (alg.algorithm axes_lights_async) := e
  have hfair : e'.sched.Fair := hss.2
  -- the round counter-execution is an event run (11 Nov 2026: ASYNC runs are event runs)
  have hres := Compose.compose_solves_gathers_round parts_lights_async (g := goal_lights_async)
    ⟨rfl, rfl⟩ rfl rfl _ _ hS (Nat.succ_pos _) rfl e' h0 hfair (fun t i => hfr t i)
  exact hbad hres

/-- **Row `obligation_lb_Prencipe2007Impossibility_lights_async_0`** (one colour does not
suffice), as generated, in the fixed-team model (see the module docstring). -/
theorem obligation_lb_Prencipe2007Impossibility_lights_async_0_fixed :
    QuestionOn (Compose.compose axes_lights_async goal_lights_async parts_lights_async) (fun _ =>
        True) Bound.finite (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite := by
  rintro ⟨⟨k, alg, hadm⟩, _, hc, _, _, ⟨w, _, _⟩, hall⟩
  have hcle : alg.c ≤ 1 := hc w
  have hcpos : 0 < alg.c := Nat.zero_lt_of_lt (show Fin alg.c from alg.initLight).isLt
  have hc1 : alg.c = 1 := by omega
  have hk : 3 ≤ k := hadm.2.2
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  let inst : PlaneInstance (m + 2) := ⟨fun i => toP (((i : ℕ) : ℝ), (0 : ℝ)), 0⟩
  have hinj : Function.Injective inst.start := by
    intro i j hij
    have h := congrArg ofP hij
    simp only [inst, ofP_toP] at h
    have h' : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := congrArg Prod.fst h
    exact Fin.ext (by exact_mod_cast h')
  have hw : parts_lights_async.WellFormed axes_lights_async goal_lights_async ⟨m + 2, inst⟩ :=
    ⟨hadm.2.2, trivial, trivial⟩
  exact not_solves (alg.at inst.pattern) hc1 (Compose.Parts.algoAdmissible_at _ hadm _) inst hw hinj
    (hall ⟨⟨m + 2, inst⟩, hw⟩ rfl trivial)

/-- The smaller values exist: a one-colour program is admitted on a start with three distinct
points. -/
theorem small_admitted :
    ∃ (alg : (Compose.compose axes_lights_async goal_lights_async parts_lights_async).Algo) (w :
        (Compose.compose axes_lights_async goal_lights_async parts_lights_async).World),
      (Compose.compose axes_lights_async goal_lights_async parts_lights_async).admits alg w ∧
          (Compose.compose axes_lights_async goal_lights_async parts_lights_async).colours alg = 1 ∧
        Function.Injective w.1.2.start := by
  let a := idlePlaneAlgo axes_lights_async 3
  have ha : parts_lights_async.AlgoAdmissible axes_lights_async goal_lights_async a :=
    Compose.Parts.idle_algoAdmissible parts_lights_async rfl (by change 3 ≤ 3; omega)
  let inst : PlaneInstance 3 := ⟨fun i => toP (((i : ℕ) : ℝ), (0 : ℝ)), 0⟩
  let w : (Compose.compose axes_lights_async goal_lights_async parts_lights_async).World :=
    ⟨⟨3, inst⟩, ⟨by change 3 ≤ 3; omega, trivial, trivial⟩⟩
  refine ⟨⟨3, PlaneProgram.ofAlgo a, (Compose.Parts.admissible_ofAlgo _ _ ha.1 ha.2.1 ha.2.2)⟩,
      w, rfl, rfl, ?_⟩
  intro i j hij
  have h := congrArg ofP hij
  simp only [w, inst, ofP_toP] at h
  have h' : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := congrArg Prod.fst h
  exact Fin.ext (by exact_mod_cast h')

/-- **Row `obligation_lb_Prencipe2007Impossibility_lights_async_0`** over the uniform model
(the team from the instance, 6 Nov 2026): the fixed-team impossibility holds at every
    team, so no uniform
one-colour program solves every instance.  Not vacuous: `LightsAsyncSolves.lights_async_nonvacuous`. -/
theorem obligation_lb_Prencipe2007Impossibility_lights_async_0 :
    Claims.gathering.obligation_lb_Prencipe2007Impossibility_lights_async_0 model_lights_async
      model_lights_async_assumptions :=
  TeamClass.questionOnT_of_exact_teams _ _ _ _ _ trivial fun j =>
    Compose.composeT_questionOnT_colours_of_questionOn _ _ _ j 1
      obligation_lb_Prencipe2007Impossibility_lights_async_0_fixed

end MobilityMatters.Survey.Gathering.LightsAsyncOneColour
