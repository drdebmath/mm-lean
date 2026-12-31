module

public import MobilityMatters.Survey.BlackHoleSearch.Models
public import MobilityMatters.Papers.Dobrev2006Searching
public import MobilityMatters.Papers.Dobrev2007Ring
public import MobilityMatters.Papers.BlackHoleRingTwoAgents
public import MobilityMatters.Papers.BlackHoleMapTwoAgents
public import MobilityMatters.Papers.BlackHoleStNumberingExists
public import MobilityMatters.Survey.BlackHoleSearch.Lemmas.Encode

@[expose] public section

/-!
# The obligations of the survey's family `black-hole-search`

`MobilityMatters.Formalization.Claims` states, for every variant of the survey's problem
*Black hole search*, the results, the lower bounds, the optimality claims and the open
questions as propositions over a model of the family.  This file records what the generated
models `Models.model_<variant>` can and cannot carry, and discharges the lower bounds of
[Dobrev2006Searching] and [Dobrev2007Ring] in a model of the variants built on the
**papers' own model** (`MobilityMatters.Papers.BlackHoleModel`), as the family
`oblivious-exploration` does with `paperRingModel`.

## The generated models (since 4 Nov 2026)

The generated models `Models.model_<variant>` are assembled by `Assemble/BlackHole.lean`,
which is built on the papers' model itself (writable whiteboards in mutual exclusion, a
home base, transit on the links, the destructive black hole, termination with a reported
path).  The obligations proved over them are in `Generated.lean`.  Before, the family was
assembled by the graph-agents engine, whose whiteboards are read-only and whose goal was
"an agent stands on the black hole" (met by one agent walking in); the diagnosis of that
model (`generated_goal_met_by_one_agent`, `reach_admitted`) was removed with it.  The
models below, built on the same semantics by hand, remain: they carry the variants and
readings the generated models do not (no `n` known, classes of graphs, `sod`, tokens).

## The papers' model, read for the variants

* `paperGraphModel asm Cls`: an instance is a simple 2-connected port-labelled graph (on
  `Fin n`) with a home base, in the class `Cls`; an algorithm is a protocol of
  `BlackHoleModel` (states and whiteboard contents coded by natural numbers, one protocol for
  every bound on the degrees) and a team of `k` agents; the algorithm *solves* an instance
  when it locates the black hole, against every fair schedule, **wherever** the black hole
  is (`BlackHoleModel.Solves` for every `b ≠ h`).  The algorithm is one object for all the
  instances, so it does not know `n`.
* `paperClassModel asm`: an instance is a *class* -- all the simple 2-connected graphs of
  `n` nodes and maximum degree at most `Δ`, `3 ≤ Δ ≤ n - 4` -- and the algorithm solves it
  when it solves every graph of the class, every home base and every black hole (the
  reading of Theorem 3.4 of [Dobrev2006Searching], "even if `Δ` and `n` are known").

The models are not degenerate: two agents solve the triangle (`BlackHoleModel.triangle_solves`,
transported to the coded protocols by `solves_encode`), which is an instance of both classes
of `paperGraphModel` used below (`paperGraphModel_nonvacuous`).  Theorem 3.7 of
[Dobrev2006Searching] (`Δ + 1` agents suffice) is formalised since hub task 399 over the
**generated** model `model_async_whiteboards`, with the repaired protocol Ignorance-R
(`GeneratedIgnoranceR.result_async_whiteboards`; with the lower bound
`GeneratedWhiteboards.lb_async_whiteboards`, the optimality row
`RowsAsyncWhiteboards.obligation_optimal_agents_async_whiteboards`), but **not** over
`paperClassModel`: no algorithm of `paperClassModel` is shown to solve a class.  So the bound
proved there keeps its name `lb_agents_async_whiteboards_theorem3_4_vacuous`, by the library's
naming rule for a lower bound over a model with no proved solver (the name is relied on by the
trackers; the bound itself is not known to be vacuous).

## What is discharged

| obligation | Lean name | status |
|---|---|---|
| `lb_Dobrev2006Searching_async_whiteboards_0` (`Δ + 1` agents; uniform `QuestionOn` for every `d ≥ 3` since the audit of 24 Oct) | `lb_agents_async_whiteboards_theorem3_4_vacuous` | PROVED in `paperClassModel` (name kept for compatibility; not known to be vacuous) |
| `lb_Dobrev2006Searching_async_sod_0` (2 agents) | `lb_agents_async_sod` | PROVED (PAPER MODEL) |
| `lb_Dobrev2006Searching_async_map_0` (2 agents) | `lb_agents_async_map` | PROVED (PAPER MODEL) |
| `lb_Dobrev2006Searching_tokens_map_0` (2 agents) | `lb_agents_tokens_map` | PROVED (PAPER MODEL) |
| `lb_Dobrev2007Ring_async_ring_0` (2 agents) | `lb_agents_async_ring` | PROVED (PAPER MODEL) |
| `lb_Dobrev2007Ring_async_ring_2` (impossible if `n` is unknown) | `lb_unknown_n_async_ring` | PROVED (PAPER MODEL) |
| `lb_Dobrev2006Searching_async_whiteboards_1`, `lb_Dobrev2007Ring_async_ring_1` (moves) | -- | not in this file (`lb_Dobrev2007Ring_async_ring_1` is proved over the generated model, `GeneratedRingLower.lb_async_ring_time`) |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Proofs

set_option linter.unusedVariables false

open MobilityMatters.Formalization

section PaperModel

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

/-! ### Coding the states and the whiteboards by natural numbers

The paper's protocols have arbitrary state and whiteboard types; the algorithms of a
`Model` form a type, so the model codes them by natural numbers.  A protocol with coded
states runs exactly as the protocol it codes (`run_encode`), and solves the same instances
(`solves_encode`). -/

variable {V S W : Type*} {D k : ℕ}

/- `encConfig`, `encProtocol`, `step_encode`, `run_encode`: the one copy is
`Lemmas/Encode.lean` (hub task 451), re-exported here under the old names. -/
export MobilityMatters.Survey.BlackHoleSearch.Encode (encConfig encProtocol step_encode
  run_encode)

/-- **The coded protocol solves the instances the protocol solves.** -/
theorem solves_encode (P : Protocol S W D) (f : S → ℕ) (g : ℕ → S) (f' : W → ℕ)
    (g' : ℕ → W) (hg : ∀ s, g (f s) = s) (hg' : ∀ x, g' (f' x) = x) (G : PortGraph V D)
    (h b : V) (hs : Solves G h b P k) : Solves G h b (encProtocol P f g f' g') k := by
  refine ⟨hs.1, fun σ hσ => ?_⟩
  obtain ⟨T, hT⟩ := hs.2 σ hσ
  refine ⟨T, ?_⟩
  rw [run_encode P f g f' g' hg hg']
  exact hT

/-- **The coded protocol solves the instances the protocol solves, for any output criterion**
(the coded run has the same positions and statuses; 10 Nov 2026). -/
theorem solvesBy_encode (Ok : Net V D → V → V → List (Fin D) → Prop) (P : Protocol S W D)
    (f : S → ℕ) (g : ℕ → S) (f' : W → ℕ) (g' : ℕ → W) (hg : ∀ s, g (f s) = s)
    (hg' : ∀ x, g' (f' x) = x) (G : PortGraph V D) (h b : V) (hs : SolvesBy Ok G h b P k) :
    SolvesBy Ok G h b (encProtocol P f g f' g') k := by
  refine ⟨hs.1, fun σ hσ => ?_⟩
  obtain ⟨T, hT⟩ := hs.2 σ hσ
  refine ⟨T, ?_⟩
  rw [run_encode P f g f' g' hg hg']
  exact hT

/-- **The coded protocol solves, for the covering goal, the instances the protocol solves.** -/
theorem solvesCover_encode (P : Protocol S W D) (f : S → ℕ) (g : ℕ → S) (f' : W → ℕ)
    (g' : ℕ → W) (hg : ∀ s, g (f s) = s) (hg' : ∀ x, g' (f' x) = x) (G : PortGraph V D)
    (h b : V) (hs : SolvesCover G h b P k) : SolvesCover G h b (encProtocol P f g f' g') k :=
  solvesBy_encode CoversSafe P f g f' g' hg hg' G h b hs

/-! ### The models -/

/-- An **algorithm** of the papers' model: a protocol for every bound `D` on the degrees
(states and whiteboard contents coded by natural numbers), and the size `k` of the team. -/
structure PaperAlgo where
  /-- the protocol, for every bound on the degrees -/
  P : ∀ D, Protocol ℕ ℕ D
  /-- the number of agents -/
  k : ℕ

/-- An **instance** of the papers' model: a port-labelled graph on `n` anonymous nodes, with
ports `Fin D`, and the home base `h`.  The black hole is chosen by the adversary
(`PaperAlgo.SolvesAt`). -/
structure PaperInst where
  /-- the number of nodes -/
  n : ℕ
  /-- the bound on the degrees -/
  D : ℕ
  /-- the network -/
  G : PortGraph (Fin n) D
  /-- the home base -/
  h : Fin n

/-- The algorithm **solves** the instance: wherever the black hole is (`b ≠ h`), every fair
execution of its team reaches a configuration in which a survivor reports the black hole
and every survivor has terminated (`BlackHoleModel.Solves`). -/
def PaperAlgo.SolvesAt (alg : PaperAlgo) (w : PaperInst) : Prop :=
  ∀ b, b ≠ w.h → Solves w.G w.h b (alg.P w.D) alg.k

/-- The graphs of [Dobrev2006Searching], §2.1: **simple and 2-connected**. -/
def SimpleTwoConnected (w : PaperInst) : Prop := NoLoops w.G ∧ TwoConnected w.G

/-- The **rings** ([Dobrev2007Ring], §2.1): simple 2-connected graphs whose every node has
two ports (every port labelling). -/
def RingClass (w : PaperInst) : Prop := SimpleTwoConnected w ∧ ∀ x, w.G.degree x = 2

/-- **The papers' model, read for a variant** with the assumptions `asm`, on the instances
of the class `Cls`.  The memory, the colours and the time are not measured (the papers'
cost measures are not formalised); the instance carries no team, and the edges are not
counted. -/
def paperGraphModel (asm : Assumptions) (Cls : PaperInst → Prop) : Model where
  assumptions := asm
  World := {w : PaperInst // Cls w}
  Algo := PaperAlgo
  goal alg w := alg.SolvesAt w.1
  Solves alg w := alg.SolvesAt w.1
  team _ := 0
  size w := w.1.n
  edges _ := 0
  degree w := w.1.D
  agents alg := alg.k
  colours _ := 1
  bits _ _ := 0
  time _ _ := 0

/-! ### Non-degeneracy: two agents solve the triangle -/

/-- The protocol that waits for ever. -/
def waitProtocol (D : ℕ) : Protocol ℕ ℕ D where
  init _ := 0
  board0 := 0
  act s _ := (s, 0, .wait)

/-- Decoding a state of the triangle protocol. -/
def decodeFin2 (m : ℕ) : Fin 2 := ⟨m % 2, Nat.mod_lt _ (by norm_num)⟩

/-- The **triangle algorithm**: two agents running the coded `triangleProtocol` on graphs of
two ports, and waiting on the others. -/
noncomputable def triangleAlgo : PaperAlgo where
  P := fun D => match D with
    | 2 => encProtocol triangleProtocol Fin.val decodeFin2 (fun _ => 0) (fun _ => ())
    | D => waitProtocol D
  k := 2

/-- The **triangle** as an instance: the ring of three nodes with two ports, home base `0`. -/
def triangleInst : PaperInst := ⟨3, 2, ring 3 le_rfl 2 le_rfl, 0⟩

/-- The triangle is a ring. -/
theorem triangleInst_ring : RingClass triangleInst :=
  ⟨⟨ring_noLoops (n := 3) le_rfl le_rfl, ring_twoConnected (n := 3) le_rfl le_rfl⟩,
    fun _ => rfl⟩

/-- **Two agents solve the triangle**, wherever the black hole is
(`BlackHoleModel.triangle_solves`, transported to the coded protocol). -/
theorem triangleAlgo_solves : triangleAlgo.SolvesAt triangleInst := by
  intro b hb
  exact solves_encode triangleProtocol Fin.val decodeFin2 (fun _ => 0) (fun _ => ())
    (fun s => Fin.ext (Nat.mod_eq_of_lt s.isLt)) (fun _ => rfl) _ _ _
    (triangle_solves (ring 3 le_rfl 2 le_rfl) 0 b (by rfl) (fun _ => rfl)
      (ring_noLoops (n := 3) le_rfl le_rfl) hb)

/-- **The papers' model is not degenerate**, on the simple 2-connected graphs and on the
rings: an algorithm of a single agent is admitted on every instance (the smaller values
exist), and some algorithm meets the goal in some instance -- two agents on the triangle. -/
theorem paperGraphModel_nonvacuous (asm : Assumptions) (Cls : PaperInst → Prop)
    (hCls : Cls triangleInst) :
    (∀ w : (paperGraphModel asm Cls).World,
      ∃ alg, (paperGraphModel asm Cls).admits alg w ∧ (paperGraphModel asm Cls).agents alg = 1) ∧
    ∃ alg w, (paperGraphModel asm Cls).admits alg w ∧ (paperGraphModel asm Cls).Solves alg w :=
  ⟨fun _ => ⟨⟨waitProtocol, 1⟩, trivial, rfl⟩,
    triangleAlgo, ⟨triangleInst, hCls⟩, trivial, triangleAlgo_solves⟩

/-! ### At least two agents -/

/-- On a graph of at least three nodes, two nodes other than the home base. -/
theorem two_others {n : ℕ} (hn : 3 ≤ n) (h : Fin n) : ∃ u v : Fin n, u ≠ h ∧ v ≠ h ∧ u ≠ v := by
  have hcard : 1 < ((Finset.univ : Finset (Fin n)).erase h).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard
  exact ⟨u, v, Finset.ne_of_mem_erase hu, Finset.ne_of_mem_erase hv, huv⟩

/-- **At least two agents** ([Dobrev2006Searching], §2.2.2; [Dobrev2007Ring], Lemma 1), in
the papers' model on any class of simple 2-connected graphs: an algorithm with fewer than two
agents does not solve any instance (`BlackHoleModel.one_agent_fails`). -/
theorem paperGraph_needs_two (asm : Assumptions) (Cls : PaperInst → Prop)
    (hCls : ∀ w, Cls w → SimpleTwoConnected w) :
    Needs (paperGraphModel asm Cls) (fun alg _ => (paperGraphModel asm Cls).agents alg) 2 := by
  rintro alg ⟨w, hw⟩ - hlt hsol
  obtain ⟨hloops, hcard, -⟩ := hCls w hw
  rw [Fintype.card_fin] at hcard
  obtain ⟨u, v, hu, hv, huv⟩ := two_others hcard w.h
  change alg.k < 2 at hlt
  change alg.SolvesAt w at hsol
  interval_cases hk : alg.k
  · exact not_solves_zero w.G w.h u (alg.P w.D) (hk ▸ hsol u hu)
  · obtain ⟨b, hb, hf⟩ := one_agent_fails w.G hloops (alg.P w.D) w.h u v hu hv huv
    exact not_solves_of_fails hf (hk ▸ hsol b hb)

/-- The simple 2-connected graphs are simple and 2-connected. -/
theorem simpleTwoConnected_self (w : PaperInst) (hw : SimpleTwoConnected w) :
    SimpleTwoConnected w := hw

/-- **The survey's lower bound [Dobrev2006Searching] for the variant "Whiteboards and sense of
direction": at least two agents — PROVED (PAPER MODEL).**  The papers' model has no separate
sense of direction: the lower bound holds for every protocol on every simple 2-connected graph,
whatever its port labelling, so in particular on the graphs with a sense of direction. -/
theorem lb_agents_async_sod :
    Claims.black_hole_search.obligation_lb_Dobrev2006Searching_async_sod_0
      (paperGraphModel Claims.black_hole_search.assumptions_async_sod SimpleTwoConnected) rfl :=
  paperGraph_needs_two _ _ simpleTwoConnected_self

/-- **The survey's lower bound [Dobrev2006Searching] for the variant "Whiteboards and a map":
at least two agents — PROVED (PAPER MODEL).**  The bound is per instance and for every
protocol, so it holds for the protocols that know the graph (a map). -/
theorem lb_agents_async_map :
    Claims.black_hole_search.obligation_lb_Dobrev2006Searching_async_map_0
      (paperGraphModel Claims.black_hole_search.assumptions_async_map SimpleTwoConnected) rfl :=
  paperGraph_needs_two _ _ simpleTwoConnected_self

/-- **The survey's lower bound [Dobrev2006Searching] for the variant "Tokens and a map": at
least two agents — PROVED (PAPER MODEL).**  The model has whiteboards; a token is a mark on
a whiteboard, so the protocols with tokens are among the protocols of the model, and the
impossibility for the latter is an impossibility for the former. -/
theorem lb_agents_tokens_map :
    Claims.black_hole_search.obligation_lb_Dobrev2006Searching_tokens_map_0
      (paperGraphModel Claims.black_hole_search.assumptions_tokens_map SimpleTwoConnected) rfl :=
  paperGraph_needs_two _ _ simpleTwoConnected_self

/-- **The survey's lower bound [Dobrev2007Ring] for the variant "Asynchronous agents with
whiteboards in a ring": at least two agents (Lemma 1) — PROVED (PAPER MODEL)**, on every ring
(every port labelling). -/
theorem lb_agents_async_ring :
    Claims.black_hole_search.obligation_lb_Dobrev2007Ring_async_ring_0
      (paperGraphModel Claims.black_hole_search.assumptions_async_ring RingClass) rfl :=
  paperGraph_needs_two _ _ (fun _ hw => hw.1)

/-- The ring of five nodes as an instance. -/
def ring5Inst : PaperInst := ⟨5, 2, ring 5 (by norm_num) 2 le_rfl, 0⟩

/-- The ring of five nodes is a ring. -/
theorem ring5Inst_ring : RingClass ring5Inst :=
  ⟨⟨ring_noLoops (n := 5) (by norm_num) le_rfl, ring_twoConnected (n := 5) (by norm_num) le_rfl⟩,
    fun _ => rfl⟩

/-- **The survey's impossibility [Dobrev2007Ring] for the variant "Asynchronous agents with
whiteboards in a ring": if `n` is unknown, no protocol locates the black hole (Lemma 2) —
PROVED (PAPER MODEL).**  The algorithm of the model is one object for every ring -- it does
not know `n` -- and no algorithm, with any team, solves both the ring of three nodes and the
ring of five nodes (`Dobrev2007Ring.lemma2`).  Each instance alone is solvable: the triangle
is (`triangleAlgo_solves`), so the impossibility is the uniformity, as in the paper. -/
theorem lb_unknown_n_async_ring :
    Question (paperGraphModel Claims.black_hole_search.assumptions_async_ring RingClass)
      Bound.finite Bound.finite Bound.finite Bound.finite := by
  rintro ⟨alg, -, -, -, -, -, hall⟩
  rcases Papers.Dobrev2007Ring.lemma2 2 le_rfl (alg.P 2) alg.k with h3 | ⟨b, hb, h5⟩
  · exact h3 (hall ⟨triangleInst, triangleInst_ring⟩ trivial (1 : Fin 3)
      (by decide : (1 : Fin 3) ≠ 0))
  · exact h5 (hall ⟨ring5Inst, ring5Inst_ring⟩ trivial b hb)

/-! ### Two agents on the rings of known size: the agent complexity of `async-ring`

[Dobrev2007Ring] works with `n` known ("$n$ known", the survey's record of the result), and
the impossibility without it is `lb_unknown_n_async_ring`.  The model below reads the
variant with `n` known: an instance is a ring size and a home base, and an algorithm is a
protocol **for every size** (it is told `n`).  The ring carries **any port labelling**
(`BlackHoleRingTwoAgents.ringL n hn lab`: at `x` the port `lab x` leads to `x + 1`, the
other to `x - 1`; these are all the labellings of the `n`-cycle), which the agents do not
know: the survey's rings are unoriented. -/

/-- An **algorithm** for the rings of known size: a protocol for every size, and a team. -/
structure KnownRingAlgo where
  /-- the protocol the agents run on the ring of `n` nodes -/
  P : ℕ → Protocol ℕ ℕ 2
  /-- the number of agents -/
  k : ℕ

/-- An **instance**: the ring of `n ≥ 3` nodes with a port labelling, and a home base.  The black hole is
the adversary's (`KnownRingAlgo.SolvesAt`). -/
structure KnownRingInst where
  /-- the number of nodes -/
  n : ℕ
  hn : 3 ≤ n
  /-- the port labelling: at `x` the port `lab x` leads to `x + 1` -/
  lab : ZMod n → Fin 2
  /-- the home base -/
  h : ZMod n

/-- The algorithm **solves** the instance: wherever the black hole is (not on the home
base), every fair execution reaches a solved configuration. -/
def KnownRingAlgo.SolvesAt (alg : KnownRingAlgo) (w : KnownRingInst) : Prop :=
  ∀ b, b ≠ w.h → Solves (Papers.BlackHoleRingTwoAgents.ringL w.n w.hn w.lab) w.h b (alg.P w.n) alg.k

/-- **The papers' model on the rings of known size**, every port labelling, for the assumptions `asm`.
Memory, colours and time are not measured. -/
def paperKnownRingModel (asm : Assumptions) : Model where
  assumptions := asm
  World := KnownRingInst
  Algo := KnownRingAlgo
  goal alg w := alg.SolvesAt w
  Solves alg w := alg.SolvesAt w
  team _ := 0
  size w := w.n
  edges w := w.n
  degree _ := 2
  agents alg := alg.k
  colours _ := 1
  bits _ _ := 0
  time _ _ := 0

/-- **Two agents suffice** on every ring of known size, for every port labelling and every
home base (`BlackHoleRingTwoAgents.two_agents_solve_ringL_coded`). -/
theorem knownRing_two_agents_solve (w : KnownRingInst) :
    (⟨Papers.BlackHoleRingTwoAgents.ringProtocolCoded, 2⟩ : KnownRingAlgo).SolvesAt w :=
  fun b hb => Papers.BlackHoleRingTwoAgents.two_agents_solve_ringL_coded w.n w.hn w.lab w.h b hb

/-- **One agent does not suffice** on the oriented ring of three nodes (`lab = 0`)
(`BlackHoleModel.one_agent_fails`, the papers' argument). -/
theorem knownRing_needs_two (alg : KnownRingAlgo)
    (hsol : alg.SolvesAt ⟨3, le_rfl, fun _ => 0, 0⟩) : 2 ≤ alg.k := by
  by_contra hlt
  push Not at hlt
  change ∀ b, b ≠ (0 : ZMod 3) →
    Solves (Papers.BlackHoleRingTwoAgents.ringL 3 le_rfl (fun _ => 0)) 0 b (alg.P 3) alg.k at hsol
  interval_cases hk : alg.k
  · have h0 := hsol 1 (by decide)
    exact not_solves_zero _ _ _ _ h0
  · obtain ⟨b, hb, hf⟩ := one_agent_fails (Papers.BlackHoleRingTwoAgents.ringL 3 le_rfl (fun _ => 0))
      (Papers.BlackHoleRingTwoAgents.ringL_noLoops (n := 3) le_rfl _) (alg.P 3) 0 1 2 (by decide)
      (by decide) (by decide)
    have h1 := hsol b hb
    exact not_solves_of_fails hf h1

/-- **The survey's optimality of `agents` for the variant "Asynchronous agents with
whiteboards in a ring": two — PROVED (PAPER MODEL, `n` known).**  Two agents
locate the black hole on every ring of the model (`knownRing_two_agents_solve`), and no
algorithm with fewer agents does (`knownRing_needs_two`, already on the 3-node ring). -/
theorem optimal_agents_async_ring_knownRing :
    Claims.black_hole_search.obligation_optimal_agents_async_ring
      (paperKnownRingModel Claims.black_hole_search.assumptions_async_ring) rfl :=
  ⟨⟨⟨Papers.BlackHoleRingTwoAgents.ringProtocolCoded, 2⟩, le_rfl,
      ⟨⟨3, le_rfl, fun _ => 0, 0⟩, trivial⟩, fun w _ => knownRing_two_agents_solve w⟩,
    fun alg hall => knownRing_needs_two alg (hall ⟨3, le_rfl, fun _ => 0, 0⟩ trivial)⟩

/-- **The lower bound of `async-ring` holds in this model too, and is not vacuous here**:
fewer than two agents solve no instance, and two agents solve every instance. -/
theorem lb_agents_async_ring_knownRing :
    Claims.black_hole_search.obligation_lb_Dobrev2007Ring_async_ring_0
      (paperKnownRingModel Claims.black_hole_search.assumptions_async_ring) rfl := by
  rintro alg w - hlt hsol
  change alg.k < 2 at hlt
  change alg.SolvesAt w at hsol
  have h1 : w.h + 1 ≠ w.h := by
    intro h; have : ((1 : ℕ) : ZMod w.n) = 0 := by push_cast; linear_combination h
    exact zmod_natCast_ne_zero (by norm_num) (by have := w.hn; omega) this
  have h2 : w.h - 1 ≠ w.h := by
    intro h; have : ((1 : ℕ) : ZMod w.n) = 0 := by push_cast; linear_combination -h
    exact zmod_natCast_ne_zero (by norm_num) (by have := w.hn; omega) this
  have h12 : w.h + 1 ≠ w.h - 1 := by
    intro h; have : ((2 : ℕ) : ZMod w.n) = 0 := by push_cast; linear_combination h
    exact zmod_natCast_ne_zero (by norm_num) (by have := w.hn; omega) this
  interval_cases hk : alg.k
  · exact not_solves_zero _ _ _ _ (hk ▸ hsol _ h1)
  · obtain ⟨b, hb, hf⟩ := one_agent_fails (Papers.BlackHoleRingTwoAgents.ringL w.n w.hn w.lab)
      (Papers.BlackHoleRingTwoAgents.ringL_noLoops w.hn _) (alg.P w.n) w.h _ _ h1 h2 h12
    exact not_solves_of_fails hf (hk ▸ hsol b hb)

#print axioms optimal_agents_async_ring_knownRing
#print axioms lb_agents_async_ring_knownRing

/-! ### Two agents with a map: the agent complexity of `async-map`

With a map the agents know the graph and their home base, not the black hole: an algorithm
is a protocol **for every instance**.  Every simple 2-connected graph has an st-numbering
from its home base (`BlackHoleStNumbering.stNumbering_exists`, Lempel–Even–Cederbaum), and
with it two agents locate the black hole (`BlackHoleMapTwoAgents.two_agents_solve_st_coded`:
one explores the numbering forwards, the other backwards, and they report at home). -/

/-- An **algorithm with a map**: a protocol for every instance (the graph and the home base
are known), and a team. -/
structure MapAlgo where
  /-- the protocol the agents run on the instance -/
  P : (w : PaperInst) → Protocol ℕ ℕ w.D
  /-- the number of agents -/
  k : ℕ

/-- The algorithm **solves** the instance, wherever the black hole is. -/
def MapAlgo.SolvesAt (alg : MapAlgo) (w : PaperInst) : Prop :=
  ∀ b, b ≠ w.h → Solves w.G w.h b (alg.P w) alg.k

/-- **The papers' model with a map**, on the instances of the class `Cls`. -/
def paperMapModel (asm : Assumptions) (Cls : PaperInst → Prop) : Model where
  assumptions := asm
  World := {w : PaperInst // Cls w}
  Algo := MapAlgo
  goal alg w := alg.SolvesAt w.1
  Solves alg w := alg.SolvesAt w.1
  team _ := 0
  size w := w.1.n
  edges _ := 0
  degree w := w.1.D
  agents alg := alg.k
  colours _ := 1
  bits _ _ := 0
  time _ _ := 0

/-- **The two-agent algorithm with a map**: on a 2-connected instance, the st-numbering
protocol of the instance; elsewhere, waiting. -/
noncomputable def mapTwoAgents : MapAlgo where
  P w := @dite _ (TwoConnected w.G) (Classical.propDecidable _)
    (fun hw => Papers.BlackHoleMapTwoAgents.stProtocolCoded w.G w.h
        (Classical.choice (Papers.BlackHoleStNumbering.stNumbering_exists w.G hw w.h)))
    (fun _ => waitProtocol w.D)
  k := 2

/-- **Two agents with a map solve every 2-connected instance.** -/
theorem mapTwoAgents_solves (w : PaperInst) (hw : SimpleTwoConnected w) :
    mapTwoAgents.SolvesAt w := by
  intro b hb
  show Solves w.G w.h b (@dite _ (TwoConnected w.G) (Classical.propDecidable _) _ _) 2
  rw [dite_eq_left_of_eq_true (eq_true hw.2)]
  exact Papers.BlackHoleMapTwoAgents.two_agents_solve_st_coded _ _ _ b hb

/-- **One agent with a map does not suffice**: on any simple 2-connected instance, the
papers' argument (`one_agent_fails`) applies to every protocol, the map-made ones included. -/
theorem map_needs_two (alg : MapAlgo) (w : PaperInst) (hw : SimpleTwoConnected w)
    (hsol : alg.SolvesAt w) : 2 ≤ alg.k := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hloops, hcard, -⟩ := hw
  rw [Fintype.card_fin] at hcard
  obtain ⟨u, v, hu, hv, huv⟩ := two_others hcard w.h
  change ∀ b, b ≠ w.h → Solves w.G w.h b (alg.P w) alg.k at hsol
  interval_cases hk : alg.k
  · exact not_solves_zero w.G w.h u (alg.P w) (hsol u hu)
  · obtain ⟨b, hb, hf⟩ := one_agent_fails w.G hloops (alg.P w) w.h u v hu hv huv
    exact not_solves_of_fails hf (hsol b hb)

/-- **The survey's optimality of `agents` for the variant "Whiteboards and a map": two —
PROVED (PAPER MODEL).**  Two agents with a map locate the black hole on every simple
2-connected graph (`mapTwoAgents_solves`), and one agent does not, already on the triangle
(`map_needs_two`). -/
theorem optimal_agents_async_map_paper :
    Claims.black_hole_search.obligation_optimal_agents_async_map
      (paperMapModel Claims.black_hole_search.assumptions_async_map SimpleTwoConnected) rfl :=
  ⟨⟨mapTwoAgents, le_rfl, ⟨⟨triangleInst, triangleInst_ring.1⟩, trivial⟩,
      fun w _ => mapTwoAgents_solves w.1 w.2⟩,
    fun alg hall => map_needs_two alg triangleInst triangleInst_ring.1
      (hall ⟨triangleInst, triangleInst_ring.1⟩ trivial)⟩

/-- **The lower bound of `async-map` in the map model**, where it is tight. -/
theorem lb_agents_async_map_paperMap :
    Claims.black_hole_search.obligation_lb_Dobrev2006Searching_async_map_0
      (paperMapModel Claims.black_hole_search.assumptions_async_map SimpleTwoConnected) rfl := by
  rintro alg ⟨w, hw⟩ - hlt hsol
  have := map_needs_two alg w hw hsol
  change alg.k < 2 at hlt
  omega

#print axioms optimal_agents_async_map_paper
#print axioms lb_agents_async_map_paperMap

/-! ### Theorem 3.4: `Δ + 1` agents -/

/-- An **instance class** of Theorem 3.4 of [Dobrev2006Searching]: the simple 2-connected
graphs of `n` nodes and maximum degree at most `Δ`, with `3 ≤ Δ ≤ n - 4`. -/
structure ClassInst where
  /-- the number of nodes -/
  n : ℕ
  /-- the bound on the degrees -/
  Δ : ℕ
  hΔ : 3 ≤ Δ
  hn : Δ + 4 ≤ n

/-- The algorithm **solves the class**: on every simple 2-connected graph of the class (ports
`Fin Δ`), for every home base and every black hole. -/
def ClassInst.SolvedBy (w : ClassInst) (alg : PaperAlgo) : Prop :=
  ∀ (V : Type) (_ : Fintype V) (G : PortGraph V w.Δ) (h b : V),
    Fintype.card V = w.n → TwoConnected G → MaxDegreeLE G w.Δ → NoLoops G → b ≠ h →
      Solves G h b (alg.P w.Δ) alg.k

/-- **The papers' model, read on classes of graphs** (Theorem 3.4 of [Dobrev2006Searching]:
the agents may know `n` and `Δ`). -/
def paperClassModel (asm : Assumptions) : Model where
  assumptions := asm
  World := ClassInst
  Algo := PaperAlgo
  goal alg w := w.SolvedBy alg
  Solves alg w := w.SolvedBy alg
  team _ := 0
  size w := w.n
  edges _ := 0
  degree w := w.Δ
  agents alg := alg.k
  colours _ := 1
  bits _ _ := 0
  time _ _ := 0

/-- **`Δ + 1` agents, per instance**, in `paperClassModel`, whose instances are the *classes* of
Theorem 3.4 of [Dobrev2006Searching]: no protocol with at most `Δ` agents solves every graph of
the class (`Dobrev2006Searching.theorem3_4`: the adversary builds a graph of the class on which
it fails).  This is the statement the generated obligation had before the audit of 24 Oct. -/
theorem lb_agents_async_whiteboards_theorem3_4_perClass (alg : PaperAlgo) (w : ClassInst)
    (hlt : alg.k < w.Δ + 1) : ¬ w.SolvedBy alg := by
  intro hsol
  obtain ⟨V, inst, G, h, b, h1, h2, h3, -, h5, h6, h7⟩ :=
    Papers.Dobrev2006Searching.theorem3_4 w.n w.Δ w.Δ w.hΔ w.hn le_rfl (alg.P w.Δ) alg.k
      (by omega)
  exact h7 (hsol V inst G h b h1 h2 h3 h5 h6)

/-- **The survey's lower bound [Dobrev2006Searching] for the variant "Asynchronous agents with
whiteboards": at least `Δ + 1` agents (Theorem 3.4, `3 ≤ Δ ≤ n - 4`) — PROVED** in
`paperClassModel` (the name keeps `_vacuous` for compatibility; the bound is not known to be
vacuous).  Since the audit of 24 Oct the obligation is the uniform one: for every
`d ≥ 3` (the range of the theorem), no algorithm with at most `d` agents meets the goal in every
admitted instance of maximum degree at most `d`; the class of `d + 4` nodes and degree `d`
defeats it (`lb_agents_async_whiteboards_theorem3_4_perClass`).  The name says `_vacuous` by the
rule of the library: no algorithm of `paperClassModel` is shown to solve a class (the matching
upper bound, Theorem 3.7, is formalised over the generated model `model_async_whiteboards` since
hub task 399, `GeneratedIgnoranceR.result_async_whiteboards`, not over this model); the bound is
not known to be vacuous -- the paper proves that `Δ + 1` agents suffice. -/
theorem lb_agents_async_whiteboards_theorem3_4_vacuous :
    Claims.black_hole_search.obligation_lb_Dobrev2006Searching_async_whiteboards_0
      (paperClassModel Claims.black_hole_search.assumptions_async_whiteboards) rfl := by
  refine ⟨3, fun d hd => ?_⟩
  rintro ⟨alg, ha, -, -, -, ⟨w, -, -⟩, hall⟩
  have hk : alg.k ≤ d := ha w
  have hsol := hall (⟨d + 4, d, hd, le_rfl⟩ : ClassInst) trivial (le_refl d)
  exact lb_agents_async_whiteboards_theorem3_4_perClass alg ⟨d + 4, d, hd, le_rfl⟩
    (by show alg.k < d + 1; omega) hsol

end PaperModel

end MobilityMatters.Survey.BlackHoleSearch.Proofs
