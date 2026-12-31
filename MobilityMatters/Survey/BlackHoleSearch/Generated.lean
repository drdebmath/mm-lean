module

public import MobilityMatters.Survey.BlackHoleSearch.Proofs

@[expose] public section

/-!
# Black hole search: the obligations proved over the generated models

The generated models `Models.model_<variant>` of the family are assembled by
`Assemble/BlackHole.lean`, the asynchronous whiteboard model of [Dobrev2006Searching], §2.1
(writable whiteboards in mutual exclusion, a safe home base, transit on the links, the
destructive black hole, termination with a reported path).  This file proves the survey's
obligations **over those models**:

| obligation | theorem | from |
|---|---|---|
| `lb_Dobrev2007Ring_async_ring_0`: at least 2 agents | `lb_async_ring` | `one_agent_fails` |
| `optimal_agents_async_ring`: two | `optimal_agents_async_ring` | `two_agents_solve_ringL_coded`, `one_agent_fails` |
| `lb_Dobrev2006Searching_async_map_0`: at least 2 agents | `lb_async_map` | `one_agent_fails` |
| `optimal_agents_async_map`: two | `optimal_agents_async_map` | `two_agents_solve_st_coded`, `stNumbering_exists`, `one_agent_fails` |

Non-vacuity: in both models two agents solve **every** instance, so the lower bounds are
tight, not vacuous.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Generated

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel MobilityMatters.Assemble.BlackHole
open MobilityMatters.Survey.BlackHoleSearch.Models

/-! ## Rings (`async-ring`): the agents know `n` -/

/-- The two-agent ring algorithm: on two ports, the ring protocol of the size; elsewhere,
waiting. -/
noncomputable def ringAlgo : KnownAlgo .async where
  P n D := if h : D = 2 then h ▸ Papers.BlackHoleRingTwoAgents.ringProtocolCoded n
    else Proofs.waitProtocol D
  k := 2

/-- **Two agents solve every ring instance of the generated model.** -/
theorem ringAlgo_solves (w : RingInst) :
    SolvesAt axes_async_ring (ringAlgo : Algo axes_async_ring) w := by
  intro b hb
  exact Papers.BlackHoleRingTwoAgents.two_agents_solve_ringL_coded w.n w.hn w.lab w.h b hb

/-- **One agent solves no ring instance** (`one_agent_fails`, with the two neighbours of the
home base as the candidate positions). -/
theorem ring_needs_two (alg : Algo axes_async_ring) (w : RingInst)
    (hsol : SolvesAt axes_async_ring alg w) : 2 ≤ team axes_async_ring alg := by
  by_contra hlt
  push Not at hlt
  change ∀ b, b ≠ w.h → Solves (Papers.BlackHoleRingTwoAgents.ringL w.n w.hn w.lab) w.h b
    ((alg : KnownAlgo .async).P w.n 2) (alg : KnownAlgo .async).k at hsol
  change (alg : KnownAlgo .async).k < 2 at hlt
  have h1 : w.h + 1 ≠ w.h := by
    intro h; have : ((1 : ℕ) : ZMod w.n) = 0 := by push_cast; linear_combination h
    exact zmod_natCast_ne_zero (by norm_num) (by have := w.hn; omega) this
  have h2 : w.h - 1 ≠ w.h := by
    intro h; have : ((1 : ℕ) : ZMod w.n) = 0 := by push_cast; linear_combination -h
    exact zmod_natCast_ne_zero (by norm_num) (by have := w.hn; omega) this
  have h12 : w.h + 1 ≠ w.h - 1 := by
    intro h; have : ((2 : ℕ) : ZMod w.n) = 0 := by push_cast; linear_combination h
    exact zmod_natCast_ne_zero (by norm_num) (by have := w.hn; omega) this
  interval_cases hk : (alg : KnownAlgo .async).k
  · exact not_solves_zero _ _ _ _ (hsol _ h1)
  · obtain ⟨b, hb, hf⟩ := one_agent_fails (Papers.BlackHoleRingTwoAgents.ringL w.n w.hn w.lab)
      (Papers.BlackHoleRingTwoAgents.ringL_noLoops w.hn _) _ w.h _ _ h1 h2 h12
    exact not_solves_of_fails hf (hsol b hb)

/-- **The survey's lower bound [Dobrev2007Ring] for `async-ring`: at least two agents —
PROVED in the generated model.** -/
theorem lb_async_ring :
    Claims.black_hole_search.obligation_lb_Dobrev2007Ring_async_ring_0 model_async_ring
      model_async_ring_assumptions := by
  intro alg w _ hlt hsol
  have := ring_needs_two alg w hsol
  change team axes_async_ring alg < 2 at hlt
  omega

/-- **The survey's optimality of `agents` for `async-ring`: two — PROVED in the generated
model** (every ring, every port labelling, `n` known). -/
theorem optimal_agents_async_ring :
    Claims.black_hole_search.obligation_optimal_agents_async_ring model_async_ring
      model_async_ring_assumptions :=
  ⟨⟨(ringAlgo : Algo axes_async_ring), le_rfl,
      ⟨⟨3, le_rfl, fun _ => 0, 0, fun _ => 0⟩, fun h => nomatch h⟩, fun w _ => ringAlgo_solves w⟩,
    fun alg hall => ring_needs_two alg ⟨3, le_rfl, fun _ => 0, 0, fun _ => 0⟩
      (hall ⟨3, le_rfl, fun _ => 0, 0, fun _ => 0⟩ (fun h => nomatch h))⟩

/-! ## Graphs with a map (`async-map`) -/

/-- The two-agent algorithm with a map: the st-numbering protocol of the instance. -/
noncomputable def mapAlgo : MapAlgo .arbitrary .async where
  P w := Papers.BlackHoleMapTwoAgents.stProtocolCoded (w : GraphInst).G (w : GraphInst).h
    (Classical.choice (Papers.BlackHoleStNumbering.stNumbering_exists (w : GraphInst).G
      (w : GraphInst).twoConnected (w : GraphInst).h))
  k := 2

/-- **Two agents with a map solve every instance of the generated model.** -/
theorem mapAlgo_solves (w : GraphInst) :
    SolvesAt axes_async_map (mapAlgo : Algo axes_async_map) w := by
  intro b hb
  change Solves w.G w.h b (Papers.BlackHoleMapTwoAgents.stProtocolCoded w.G w.h
    (Classical.choice (Papers.BlackHoleStNumbering.stNumbering_exists w.G w.twoConnected w.h))) 2
  exact Papers.BlackHoleMapTwoAgents.two_agents_solve_st_coded (V := Fin w.n) _ _ _ b hb

/-- **One agent solves no instance** (`one_agent_fails`). -/
theorem map_needs_two (alg : Algo axes_async_map) (w : GraphInst)
    (hsol : SolvesAt axes_async_map alg w) : 2 ≤ team axes_async_map alg := by
  by_contra hlt
  push Not at hlt
  change ∀ b, b ≠ w.h → Solves w.G w.h b ((alg : MapAlgo .arbitrary .async).P w)
    (alg : MapAlgo .arbitrary .async).k at hsol
  change (alg : MapAlgo .arbitrary .async).k < 2 at hlt
  have hcard := w.twoConnected.1
  rw [Fintype.card_fin] at hcard
  obtain ⟨u, v, hu, hv, huv⟩ := Proofs.two_others hcard w.h
  interval_cases hk : (alg : MapAlgo .arbitrary .async).k
  · exact not_solves_zero _ _ _ _ (hsol u hu)
  · obtain ⟨b, hb, hf⟩ := one_agent_fails w.G w.noLoops _ w.h u v hu hv huv
    exact not_solves_of_fails hf (hsol b hb)

/-- The triangle, as an instance of the generated model. -/
def triangleGraphInst : GraphInst where
  n := 3
  D := 2
  G := ring 3 le_rfl 2 le_rfl
  h := 0
  noLoops := ring_noLoops (n := 3) le_rfl le_rfl
  twoConnected := ring_twoConnected (n := 3) le_rfl le_rfl

/-- **The survey's lower bound [Dobrev2006Searching] for `async-map`: at least two agents —
PROVED in the generated model.** -/
theorem lb_async_map :
    Claims.black_hole_search.obligation_lb_Dobrev2006Searching_async_map_0 model_async_map
      model_async_map_assumptions := by
  intro alg w _ hlt hsol
  have := map_needs_two alg w hsol
  change team axes_async_map alg < 2 at hlt
  omega

/-- **The survey's optimality of `agents` for `async-map`: two — PROVED in the generated
model** (every simple 2-connected graph, the agents having its map). -/
theorem optimal_agents_async_map :
    Claims.black_hole_search.obligation_optimal_agents_async_map model_async_map
      model_async_map_assumptions :=
  ⟨⟨(mapAlgo : Algo axes_async_map), le_rfl, ⟨triangleGraphInst, fun h => nomatch h⟩,
      fun w _ => mapAlgo_solves w⟩,
    fun alg hall => map_needs_two alg triangleGraphInst (hall triangleGraphInst (fun h => nomatch h))⟩

/-! ## Synchronous agents with a map (`sync-map`) -/

/-- The two-agent synchronous algorithm with a map: the prober and the waiter of
`BlackHoleSyncModel.syncMapProtocolCoded`, on the st-numbering of the instance. -/
noncomputable def syncMapAlgo : MapAlgo .arbitrary .sync where
  P w := Papers.BlackHoleSyncModel.syncMapProtocolCoded (w : GraphInst).G (w : GraphInst).h
    (Classical.choice (Papers.BlackHoleStNumbering.stNumbering_exists (w : GraphInst).G
      (w : GraphInst).twoConnected (w : GraphInst).h))
  k := 2

/-- **Discarding the writes of a protocol that never changes a whiteboard changes nothing.** -/
theorem unmark_sync_of_board {D : ℕ} (Q : Papers.BlackHoleSyncModel.SProtocol ℕ ℕ D)
    (hQ : ∀ s v, (Q.act s v).2.1 = v.board) : unmark .sync (D := D) Q = Q := by
  obtain ⟨i, b0, act⟩ := Q
  show Papers.BlackHoleSyncModel.SProtocol.mk i b0
    (fun s v => ((act s v).1, v.board, (act s v).2.2)) = ⟨i, b0, act⟩
  congr 1
  funext s v
  have := hQ s v
  ext <;> simp_all

/-- **Two synchronous agents with a map solve every instance of the generated model**: the
variant has no marking, and the protocol writes nothing. -/
theorem syncMapAlgo_solves (w : GraphInst) :
    SolvesAt axes_sync_map (syncMapAlgo : Algo axes_sync_map) w := by
  change ∀ b : Fin w.n, b ≠ w.h → Papers.BlackHoleSyncModel.SSolves w.G w.h b
    (unmark .sync (Papers.BlackHoleSyncModel.syncMapProtocolCoded w.G w.h
      (Classical.choice (Papers.BlackHoleStNumbering.stNumbering_exists w.G w.twoConnected
        w.h)))) 2
  intro b hb
  rw [unmark_sync_of_board _ (Papers.BlackHoleSyncModel.syncMapProtocolCoded_board _)]
  exact Papers.BlackHoleSyncModel.two_agents_solve_sync_map_coded (V := Fin w.n) _ _ _ b hb

/-- **One synchronous agent solves no instance** (`sync_one_agent_fails`). -/
theorem sync_map_needs_two (alg : Algo axes_sync_map) (w : GraphInst)
    (hsol : SolvesAt axes_sync_map alg w) : 2 ≤ team axes_sync_map alg := by
  by_contra hlt
  push Not at hlt
  change ∀ b, b ≠ w.h → Papers.BlackHoleSyncModel.SSolves w.G w.h b
    (unmark .sync ((alg : MapAlgo .arbitrary .sync).P w)) (alg : MapAlgo .arbitrary .sync).k
    at hsol
  change (alg : MapAlgo .arbitrary .sync).k < 2 at hlt
  have hcard := w.twoConnected.1
  rw [Fintype.card_fin] at hcard
  obtain ⟨u, v, hu, hv, huv⟩ := Proofs.two_others hcard w.h
  interval_cases hk : (alg : MapAlgo .arbitrary .sync).k
  · exact absurd (hsol u hu).1 (lt_irrefl 0)
  · obtain ⟨b, hb, hf⟩ := Papers.BlackHoleSyncModel.sync_one_agent_fails w.G w.noLoops _ w.h
      u v hu hv huv
    exact hf (hsol b hb)

/-- **The survey's optimality of `agents` for `sync-map`: two — PROVED in the generated
model** (synchronous agents with a map, no marking, every simple 2-connected graph). -/
theorem optimal_agents_sync_map :
    Claims.black_hole_search.obligation_optimal_agents_sync_map model_sync_map
      model_sync_map_assumptions :=
  ⟨⟨(syncMapAlgo : Algo axes_sync_map), le_rfl, ⟨triangleGraphInst, fun h => nomatch h⟩,
      fun w _ => syncMapAlgo_solves w⟩,
    fun alg hall => sync_map_needs_two alg triangleGraphInst (hall triangleGraphInst (fun h => nomatch h))⟩

#print axioms optimal_agents_sync_map

/-! ## Tokens and a map (`tokens-map`) -/

/-- **One agent with tokens does not suffice**: a token protocol is a protocol of the
papers' model (`tokenize`), and `one_agent_fails` holds for every protocol. -/
theorem tokens_map_needs_two (alg : Algo axes_tokens_map) (w : GraphInst)
    (hsol : SolvesAt axes_tokens_map alg w) : 2 ≤ team axes_tokens_map alg := by
  by_contra hlt
  push Not at hlt
  change ∀ b : Fin w.n, b ≠ w.h → Solves w.G w.h b (proto axes_tokens_map alg w)
    (alg : MapAlgo .arbitrary .async).k at hsol
  change (alg : MapAlgo .arbitrary .async).k < 2 at hlt
  have hcard := w.twoConnected.1
  rw [Fintype.card_fin] at hcard
  obtain ⟨u, v, hu, hv, huv⟩ := Proofs.two_others hcard w.h
  interval_cases hk : (alg : MapAlgo .arbitrary .async).k
  · exact not_solves_zero _ _ _ _ (hsol u hu)
  · obtain ⟨b, hb, hf⟩ := one_agent_fails w.G w.noLoops (proto axes_tokens_map alg w) w.h
      u v hu hv huv
    exact not_solves_of_fails hf (hsol b hb)

/-- **The survey's lower bound [Dobrev2006Searching] for `tokens-map`: at least two agents —
PROVED in the generated model** (tokens conserved, a map). -/
theorem lb_tokens_map :
    Claims.black_hole_search.obligation_lb_Dobrev2006Searching_tokens_map_0 model_tokens_map
      model_tokens_map_assumptions := by
  intro alg w _ hlt hsol
  have := tokens_map_needs_two alg w hsol
  change team axes_tokens_map alg < 2 at hlt
  omega

#print axioms lb_tokens_map

#print axioms lb_async_ring
#print axioms optimal_agents_async_ring
#print axioms lb_async_map
#print axioms optimal_agents_async_map

end MobilityMatters.Survey.BlackHoleSearch.Generated
