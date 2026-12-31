module

public import MobilityMatters.Survey.BlackHoleSearch.GeneratedWhiteboards
public import MobilityMatters.Papers.BlackHoleSodTwoAgents

@[expose] public section

/-!
# Black hole search with a sense of direction: the obligations over the generated model

The generated model of `async-sod` (`Models.model_async_sod`) is assembled with
`knowledge = sod`: an instance carries a coding of the port sequences, it is admitted when the
coding is a **weak sense of direction** (`Assemble.BlackHole.WeakSoD`: from any node, two walks
get the same code exactly when they end at the same node), and the agents know `n` and the
coding.

| obligation | theorem |
|---|---|
| `lb_Dobrev2006Searching_async_sod_0`: at least 2 agents | `lb_async_sod` |
| `Dobrev2006Searching_async_sod_0`: 2 agents, `O(n²)` moves | `result_async_sod` (`two_agents_solve_sod_moves`: at most `16n² + 6` moves) |
| `optimal_agents_async_sod`: two | `optimal_agents_async_sod` (`BlackHoleSodTwoAgents.two_agents_solve_sod_coded`) |

Non-vacuity: the oriented triangle with the coding "net number of `+1` steps, mod 3" has a
weak sense of direction, and two agents solve it (`async_sod_nonvacuous`).  Two agents
suffice on every admitted instance: they keep a shared partial map on the home base's
whiteboard, naming the nodes by their codes, and claim a frontier node before entering it, so
the other agent never enters it by any link (`BlackHoleSodTwoAgents`).
-/

namespace MobilityMatters.Survey.BlackHoleSearch.GeneratedSod

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel MobilityMatters.Assemble.BlackHole
open MobilityMatters.Survey.BlackHoleSearch.Models

/-! ## The lower bound -/

/-- **One agent with a sense of direction solves no instance** (`one_agent_fails`, which
holds for every protocol, so for the protocols that read a coding). -/
theorem sod_needs_two (alg : Algo axes_async_sod) (w : GraphInst)
    (hsol : SolvesAt axes_async_sod alg w) : 2 ≤ team axes_async_sod alg := by
  by_contra hlt
  push Not at hlt
  change ∀ b : Fin w.n, b ≠ w.h → Solves w.G w.h b (proto axes_async_sod alg w)
    (alg : SodAlgo .async).k at hsol
  change (alg : SodAlgo .async).k < 2 at hlt
  have hcard := w.twoConnected.1
  rw [Fintype.card_fin] at hcard
  obtain ⟨u, v, hu, hv, huv⟩ := Proofs.two_others hcard w.h
  interval_cases hk : (alg : SodAlgo .async).k
  · exact not_solves_zero _ _ _ _ (hsol u hu)
  · obtain ⟨b, hb, hf⟩ := one_agent_fails w.G w.noLoops (proto axes_async_sod alg w) w.h
      u v hu hv huv
    exact not_solves_of_fails hf (hsol b hb)

/-- **The survey's lower bound [Dobrev2006Searching] for `async-sod`: at least two agents —
PROVED in the generated model.** -/
theorem lb_async_sod :
    Claims.black_hole_search.obligation_lb_Dobrev2006Searching_async_sod_0 model_async_sod
      model_async_sod_assumptions := by
  intro alg w _ hlt hsol
  have := sod_needs_two alg w hsol
  change team axes_async_sod alg < 2 at hlt
  omega

/-! ## Non-vacuity: the oriented triangle has a sense of direction -/

/-- The step of a port of the oriented triangle: port `0` leads to `x + 1`, port `1` to
`x - 1`. -/
def step3 (p : Fin 2) : ZMod 3 := if p.val = 0 then 1 else -1

/-- The net displacement of a port sequence. -/
def disp (ps : List (Fin 2)) : ZMod 3 := (ps.map step3).sum

/-- The coding: the net displacement, as a number. -/
def triCode (ps : List (Fin 2)) : ℕ := (disp ps).val

/-- On the oriented triangle, a walk ends at its start plus its displacement. -/
theorem follow_ring3 (x : ZMod 3) (ps : List (Fin 2)) :
    follow (net (ring 3 le_rfl 2 le_rfl)) x ps = some (x + disp ps) := by
  induction ps generalizing x with
  | nil => simp [follow, disp]
  | cons p ps ih =>
    have hp : p.val < (net (ring 3 le_rfl 2 le_rfl)).degree x := p.isLt
    simp only [follow, hp, if_true]
    rw [ring_nbr, ih]
    congr 1
    simp only [disp, List.map_cons, List.sum_cons, step3]
    split_ifs <;> ring

/-- **The coding is a weak sense of direction** of the oriented triangle. -/
theorem triCode_sod : WeakSoD (ring 3 le_rfl 2 le_rfl) triCode := by
  intro x p q y z hp hq
  rw [follow_ring3] at hp hq
  cases hp; cases hq
  constructor
  · intro h
    have : disp p = disp q := ZMod.val_injective 3 h
    rw [this]
  · intro h
    have : disp p = disp q := by linear_combination h
    simp [triCode, this]

/-- The triangle, with its sense of direction, as an instance. -/
def triangleSodInst : GraphInst :=
  { Generated.triangleGraphInst with code := triCode }

/-- The triangle algorithm, for agents with a sense of direction (it reads neither `n` nor
the coding). -/
noncomputable def triangleSodAlgo : SodAlgo .async where
  P _ D _ := Proofs.triangleAlgo.P D
  k := 2

/-- **The model is not degenerate**: the triangle with its sense of direction is admitted,
and two agents solve it.  The lower bound `lb_async_sod` is therefore not vacuous. -/
theorem async_sod_nonvacuous :
    ∃ alg w, (model_async_sod).admits alg w ∧ (model_async_sod).Solves alg w := by
  refine ⟨(triangleSodAlgo : Algo axes_async_sod), triangleSodInst, fun _ => ⟨triCode_sod, trivial⟩, ?_⟩
  intro b hb
  change Solves (ring 3 le_rfl 2 le_rfl) 0 b (Proofs.triangleAlgo.P 2) 2
  exact Proofs.solves_encode triangleProtocol Fin.val Proofs.decodeFin2 (fun _ => 0) (fun _ => ())
    (fun s => Fin.ext (Nat.mod_eq_of_lt s.isLt)) (fun _ => rfl) _ _ _
    (triangle_solves (ring 3 le_rfl 2 le_rfl) 0 b (by rfl) (fun _ => rfl)
      (ring_noLoops (n := 3) le_rfl le_rfl) hb)

/-! ## Two agents suffice -/

/-- The two-agent algorithm with a sense of direction: the claims protocol, which reads `n`,
the port bound and the coding (not the graph). -/
noncomputable def sodAlgo : SodAlgo .async where
  P n D c := Papers.BlackHoleSodTwoAgents.sodProtocolCoded n D c
  k := 2

/-- **Two agents with a sense of direction solve every admitted instance.** -/
theorem sodAlgo_solves (w : GraphInst) (hw : WeakSoD w.G w.code) :
    SolvesAt axes_async_sod (sodAlgo : Algo axes_async_sod) w := by
  intro b hb
  change Solves w.G w.h b (Papers.BlackHoleSodTwoAgents.sodProtocolCoded w.n w.D w.code) 2
  have h := Papers.BlackHoleSodTwoAgents.two_agents_solve_sod_coded w.G w.twoConnected w.code
    hw w.h b hb
  rwa [Fintype.card_fin] at h

/-- **The survey's optimality of `agents` for `async-sod`: two — PROVED in the generated
model** (agents that know `n` and a weak sense of direction, every simple 2-connected graph). -/
theorem optimal_agents_async_sod :
    Claims.black_hole_search.obligation_optimal_agents_async_sod model_async_sod
      model_async_sod_assumptions :=
  ⟨⟨(sodAlgo : Algo axes_async_sod), le_rfl, ⟨triangleSodInst, fun _ => ⟨triCode_sod, trivial⟩⟩,
      fun w hw => sodAlgo_solves w (hw rfl).1⟩,
    fun alg hall => sod_needs_two alg triangleSodInst (hall triangleSodInst (fun _ => ⟨triCode_sod, trivial⟩))⟩

#print axioms optimal_agents_async_sod

/-- The library's count of moves is the assembler's. -/
theorem movesBefore_eq {V : Type*} {D k : ℕ} {S W : Type*} (N : Net V D) (b h : V)
    (P : Protocol S W D) (σ : ℕ → Fin k × Bool) (T : ℕ) :
    Papers.BlackHoleSodTwoAgents.movesBefore N b h P σ T = movesBefore N b h P σ T := rfl

/-- **The claims protocol is cheap**: on an admitted instance, every fair run is solved after
at most `16n² + 6` moves (`two_agents_solve_sod_moves`). -/
theorem sodAlgo_cost (w : GraphInst) (hw : WeakSoD w.G w.code) :
    CostBound axes_async_sod (sodAlgo : Algo axes_async_sod) w (16 * w.n ^ 2 + 6) := by
  change ∀ b : Fin w.n, b ≠ w.h → ∀ σ : ℕ → Fin 2 × Bool, Fair σ →
    ∃ T, Solved (net w.G) b (run (net w.G) b w.h
        (Papers.BlackHoleSodTwoAgents.sodProtocolCoded w.n w.D w.code) σ T) ∧
      movesBefore (net w.G) b w.h
        (Papers.BlackHoleSodTwoAgents.sodProtocolCoded w.n w.D w.code) σ T ≤ 16 * w.n ^ 2 + 6
  intro b hb σ hσ
  have h := Papers.BlackHoleSodTwoAgents.two_agents_solve_sod_moves w.G w.twoConnected w.code
    hw w.h b hb σ hσ
  simp only [Fintype.card_fin] at h
  obtain ⟨T, hT, hm⟩ := h
  exact ⟨T, hT, by rw [← movesBefore_eq]; exact hm⟩

/-- **The survey's result [Dobrev2006Searching] for `async-sod`: two agents, `O(n²)` moves —
PROVED in the generated model** (the model's cost is the number of moves, against every fair
schedule; at most `16n² + 6`). -/
theorem result_async_sod :
    Claims.black_hole_search.obligation_Dobrev2006Searching_async_sod_0 model_async_sod
      model_async_sod_assumptions := by
  classical
  refine MobilityMatters.Formalization.Claim.claimT_of_admitted (fun _ _ h => by first | rfl | exact h.1)
    (fun _ _ _ => rfl) ?_
  refine ⟨(sodAlgo : Algo axes_async_sod), fun _ => le_rfl, trivial, trivial,
    ⟨⟨16, fun w => ?_⟩, fun w hw => ⟨_, sodAlgo_cost w (hw rfl).1⟩⟩,
    ⟨triangleSodInst, fun _ => ⟨triCode_sod, trivial⟩⟩, fun w hw => sodAlgo_solves w (hw rfl).1⟩
  change cost axes_async_sod (sodAlgo : Algo axes_async_sod) w ≤ 16 * w.n ^ 2 + 16
  by_cases hadm : Admitted axes_async_sod w
  · have := cost_le axes_async_sod (sodAlgo : Algo axes_async_sod) (w : GraphInst) _
      (sodAlgo_cost w (hadm rfl).1)
    omega
  · unfold cost
    simp [hadm]

#print axioms result_async_sod

/-- `optimal_time_async_sod`, as generated: the survey records the time as tight (`Θ(n²)`),
but no lower bound on the time of the variant, so the generator states only the upper half,
the same `Claim` as the result row. -/
theorem optimal_time_async_sod :
    Claims.black_hole_search.obligation_optimal_time_async_sod_upper model_async_sod
      model_async_sod_assumptions :=
  result_async_sod

#print axioms optimal_time_async_sod
#print axioms lb_async_sod
#print axioms async_sod_nonvacuous

end MobilityMatters.Survey.BlackHoleSearch.GeneratedSod
