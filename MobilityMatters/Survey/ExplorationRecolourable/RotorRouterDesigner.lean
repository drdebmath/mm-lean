module

public import MobilityMatters.Survey.ExplorationRecolourable.RotorRouter
public import MobilityMatters.Formalization.Claims.ExplorationRecolourable.RotorRouterDesigner

@[expose] public section

/-!
# The rotor-router with pointers set by a designer: an Euler tour from the first move (hub task #6793)

HAND-WRITTEN.  The variant `rotor-router-designer` of the family `exploration-recolourable`: every
node has a pointer to one of its ports, the agent leaves by the pointer and advances it, and a
designer chooses the first pointers.

## Source

[Bampas2009LockIn] Sect. 2.1, "Cases with Lock-in Time Θ(m)", p. 427 (Table 1, p. 425).  A player `P`
who helps the agent sets both the ports and the pointers (case `P`-all), or an adversary `A` sets the
ports and `P` answers with the pointers (case `A()P(f)`).  In both cases, for every graph, the agent
locks in to an Euler tour of the arcs in time `O(m)`.  `P` knows the ports and the start node (p. 425),
and its computing power is unlimited and not counted (pp. 424–425).

**The source only asserts this.**  It gives neither the pointers nor a proof for case `A()P(f)`, where
the cyclic order of the ports is the adversary's, so that `P` cannot simply follow any Euler tour it
likes.  The statement is true.  **The pointer construction `tourPointers` and its proof are ours**: each
node other than the start points to the port *after* a port that leads closer to the start, so its last
unused port leads towards the start; the pointer of the start node is arbitrary.

## The model `model_rotor_router_designer`

* `World = PortWorld`: a finite connected simple graph, any port numbers, any start node.
* `Algo = DesignedAgent`: an agent of the class of `RotorRouter.lean` (one state, no entry port, always
  leaves), and the designer, a function from the graph, its ports and the start node to the first
  colours.
* `Solves` (= `goal`): from the designer's colours every node is visited infinitely often.
* `time`: the **node cover time** from the designer's colours; `timeBounded` says that it exists.  It is
  **not** the lock-in time, which is the separate theorem `designer_lockin`.  A step is a move (on one
  node there is no move and the time is `0`).
* `size = n`, `edges = m` (undirected edges), `degree`, `diameter`: of the graph.  `team = agents = 1`.
* `bits = ⌈log₂ (number of states)⌉`, which is `0` because the class has one state (`bits_eq_zero`).
* `coloursAt`: the largest number of colours of a node of the instance.  **The designer's information
  is written in these colours, so it is counted here**, and not in `bits`.  `colours` is
  `PortAgent.palette`, the junk value `0` for the rotor-router, whose palette grows with the degree.
  **No row of this variant reads `colours`**; none may be stated on it here.

Deviations: simple graphs only; the class is wider than the rotor-router (any rule without memory).
The designer's computation is free, as in the source.

## Rows and theorems

`m` is the number of undirected edges, `Δ` the maximum degree.

| Source | Lean name | Status |
|---|---|---|
| generated row `obligation_Bampas2009LockIn_rotor_router_designer_0` | `Bampas2009LockIn_rotor_router_designer_0_at_model` | PROVED; the row leaves the colours `finite` |
| generated row `obligation_optimal_memory_rotor_router_designer` | `optimal_memory_rotor_router_designer_at_model` | PROVED (same statement) |
| the claim with its bounds: time `≤ 2m`, colours `≤ max(Δ, 1)`, `0` bits | `rotor_router_designer_2m_at_model` | PROVED, same algorithm |
| [Bampas2009LockIn] Sect. 2.1, case `A()P(f)`: an Euler tour of the arcs from the first move | `designer_lockin` | PROVED (simple graphs; construction ours) |
| [Bampas2009LockIn] Sect. 2.1, case `P`-all | `P_all_lockin` | PROVED (simple graphs) |
| all arcs need `2m` moves, for any pointers (lower half of `Θ(m)`, for the arcs only) | `arcs_need_two_m` | PROVED |
| every node within `2m - 1` moves | `designer_covered`, `designedRotor_time` | PROVED |
| open question: the fewest moves to visit every node (Hamiltonian graphs) | none | NOT STATED; no lower bound on the node cover time is claimed |
| the survey's `colours` and `time` optimality (both "unknown") | none | NOT STATED (no generated proposition) |
| an instance; a solver of every instance | `pathThree`, `designedRotor_solves` | PROVED |
| an algorithm that fails for every designer (always port `0`) | `firstPort_designed_fails` | PROVED |

## Proof

The first phase of the walk (`RotorWalk.Phase`, from `RotorRouter.lean`) is a closed walk from the
start without a repeated arc, and it leaves the start by every port.  By strong induction on the
distance to the start, it leaves every node `v` by every port (`first_phase_full`): the neighbour of
`v` closer to the start is left by every port, so it is entered from `v`; that move uses the port just
before the first pointer of `v`, so the pointer of `v` has made a full turn.  So the first phase is an
Euler tour of the arcs, and it repeats (`Phase.length`, `Phase.periodic`).
-/

namespace MobilityMatters.Survey.ExplorationRecolourable

open MobilityMatters.Formalization

namespace PortWorld

/-- With a neighbour closer to `x`, a node has a port that leads closer to `x`. -/
theorem exists_closer (w : PortWorld) {v x : Fin w.n} (h : v ≠ x) :
    ∃ p : Fin (w.deg v), w.G.dist (w.next v p) x < w.G.dist v x := by
  obtain ⟨q, hq⟩ := (w.conn.preconnected v x).exists_walk_length_eq_dist
  cases q with
  | nil => exact absurd rfl h
  | @cons _ u _ hvu q =>
    obtain ⟨p, hp⟩ := w.ports.surjective v u hvu
    refine ⟨p, ?_⟩
    rw [SimpleGraph.Walk.length_cons] at hq
    change w.G.dist (w.ports.neighbour v p) x < _
    rw [hp]
    exact lt_of_le_of_lt (SimpleGraph.dist_le q) (by omega)

/-- The port of `v` that leads closer to the start node (`0` at the start node). -/
noncomputable def homePort (w : PortWorld) (v : Fin w.n) : ℕ :=
  open Classical in if h : v ≠ w.start then (w.exists_closer h).choose.1 else 0

/-- `homePort` is a port, and it leads closer to the start node. -/
theorem homePort_spec (w : PortWorld) {v : Fin w.n} (h : v ≠ w.start) :
    ∃ hp : w.homePort v < w.deg v,
      w.G.dist (w.next v ⟨w.homePort v, hp⟩) w.start < w.G.dist v w.start := by
  have e : w.homePort v = (w.exists_closer h).choose.1 := by
    unfold homePort; rw [dite_eq_left h]
  refine ⟨e ▸ (w.exists_closer h).choose.2, ?_⟩
  have := (w.exists_closer h).choose_spec
  rwa [w.next_congr (q := (w.exists_closer h).choose) rfl e]

end PortWorld

/-- **The designer's pointers**: each node points to the port after its `homePort`. -/
noncomputable def tourPointers (w : PortWorld) : rotorRouter.1.Colouring w := fun v =>
  ⟨(w.homePort v + 1) % max (w.deg v) 1, Nat.mod_lt _ (by omega)⟩

/-- In the first phase every node is left by every port. -/
theorem first_phase_full (w : PortWorld) (R : RotorWalk w) (h0 : R.pos 0 = w.start)
    (hR : ∀ v, R.ptr 0 v = (w.homePort v + 1) % w.deg v) {b : ℕ} (hb : R.Phase 0 b) :
    ∀ k v, w.G.dist v w.start = k → w.deg v ≤ R.exits 0 b v := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v hk
    by_cases hv : v = w.start
    · rw [hv, ← h0]; exact hb.base_full
    · obtain ⟨hp, hd⟩ := w.homePort_spec hv
      obtain ⟨r, -, hrb, hr, hr'⟩ := hb.entered (ih _ (hk ▸ hd) _ rfl) (w.next_adj v _).symm
      have h1 : R.ptr r v = w.homePort v := by
        have := R.move r
        rw [hr'] at this
        have h2 := w.port_eq hr this.symm
        change R.ptr r (R.pos r) = _ at h2
        rwa [hr] at h2
      have h3 := R.ptr_eq (Nat.zero_le r) v
      rw [h1, hR v, Nat.mod_add_mod] at h3
      have h4 : w.homePort v + (1 + R.exits 0 r v) ≡ w.homePort v + 0 [MOD w.deg v] := by
        unfold Nat.ModEq
        rw [← add_assoc, ← h3, add_zero, Nat.mod_eq_of_lt hp]
      have h5 := Nat.le_of_dvd (by omega)
        ((Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_left_cancel' _ h4))
      have h6 := R.exits_succ (Nat.zero_le r) v
      rw [hr, ite_eq_left rfl] at h6
      rw [R.exits_add (Nat.zero_le (r + 1)) hrb]
      omega

/-- **Locked in from the first move** ([Bampas2009LockIn] Sect. 2.1, case `A()P(f)`): for any ports,
moves `0` to `2m - 1` use every arc exactly once, and the walk repeats with period `2m`. -/
theorem designer_lockin (w : PortWorld) : LockedIn w (tourPointers w) 0 := by
  rcases subsingleton_or_nontrivial (Fin w.n) with h | h
  · refine ⟨fun t _ => ?_, fun v p hp => ?_⟩
    · rw [w.m_eq_zero]; rfl
    · rw [w.deg_eq_zero] at hp; omega
  · let R := rotorWalk w w.deg_pos (tourPointers w)
    obtain ⟨b, -, hb⟩ := R.exists_phase 0
    have hfull : ∀ v, w.deg v ≤ R.exits 0 b v := fun v =>
      first_phase_full w R rfl (fun v => by
        change (w.homePort v + 1) % max (w.deg v) 1 = _
        rw [max_eq_left (w.deg_pos v)]) hb _ v rfl
    have hlen := hb.length hfull
    refine ⟨fun t ht => ?_, fun v p hp => ?_⟩
    · obtain ⟨h1, h2⟩ := hb.periodic hfull t ht
      refine Prod.ext h1 ?_
      change R.ptr _ (R.pos _) = R.ptr _ (R.pos _)
      rw [h1, h2]
    · obtain ⟨r, h1, h2, h3⟩ := hb.used (hfull v) hp
      refine ⟨r, ⟨h1, by omega, h3⟩, ?_⟩
      rintro s ⟨hs1, hs2, hs3⟩
      exact hb.inj ⟨hs1, by omega⟩ ⟨h1, h2⟩ (hs3.trans h3.symm)

/-- Every node is visited within `2m - 1` moves. -/
theorem designer_covered (w : PortWorld) :
    rotorRouter.1.CoveredBy w (tourPointers w) (2 * w.m - 1) := by
  rcases subsingleton_or_nontrivial (Fin w.n) with h | h
  · exact fun v => ⟨0, Nat.zero_le _, Subsingleton.elim _ _⟩
  · intro v
    obtain ⟨t, ⟨-, h2, h3⟩, -⟩ := (designer_lockin w).2 v 0 (w.deg_pos v)
    exact ⟨t, by omega, congrArg Prod.fst h3⟩

/-- For any pointers, all arcs need `2m` moves: the lower half of `Θ(m)` for lock-in. -/
theorem arcs_need_two_m (w : PortWorld) (c₀ : rotorRouter.1.Colouring w) {T : ℕ}
    (h : ∀ v, ∀ p < w.deg v, ∃ t < T, rotorArc w c₀ t = (v, p)) : 2 * w.m ≤ T := by
  choose f hf hf' using fun x : Σ v : Fin w.n, Fin (w.deg v) => h x.1 x.2.1 x.2.2
  have hc := Fintype.card_le_of_injective (fun x => (⟨f x, hf x⟩ : Fin T)) (by
    rintro ⟨u, p⟩ ⟨v, q⟩ hxy
    have h1 : f ⟨u, p⟩ = f ⟨v, q⟩ := congrArg Fin.val hxy
    have h2 := hf' ⟨u, p⟩
    rw [h1, hf'] at h2
    obtain ⟨rfl, h4⟩ := Prod.mk.inj h2
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h4.symm)))
  simp only [Fintype.card_sigma, Fintype.card_fin] at hc
  rwa [w.sum_deg] at hc

/-- [Bampas2009LockIn] Sect. 2.1, case `P`-all: the player sets the ports as well. -/
theorem P_all_lockin (g : GraphWorld) : ∃ (P : MobilityMatters.Graphs.PortLabelling g.G)
    (c₀ : rotorRouter.1.Colouring ⟨g, P⟩), LockedIn ⟨g, P⟩ c₀ 0 := by
  obtain ⟨P⟩ := MobilityMatters.Graphs.PortLabelling.exists (G := g.G)
  exact ⟨P, _, designer_lockin ⟨g, P⟩⟩

/-- An agent together with its designer. -/
structure DesignedAgent where
  /-- the agent -/
  agent : ObliviousPortAgent
  /-- the designer: the first colours, from the graph, the ports and the start node -/
  pointers : (w : PortWorld) → agent.1.Colouring w

/-- **The model** of the variant `rotor-router-designer`; see the module docstring for each measure. -/
noncomputable def model_rotor_router_designer : Model where
  assumptions := [("colouring", "designer"), ("direction", "undirected"), ("dynamics", "static"),
    ("memory", "oblivious"), ("ports", "ports"), ("recolouring", "unrestricted"),
    ("termination", "perpetual"), ("view", "own")]
  World := PortWorld
  Algo := DesignedAgent
  goal a w := a.agent.1.Perpetual w (a.pointers w)
  Solves a w := a.agent.1.Perpetual w (a.pointers w)
  team _ := 1
  size w := w.n
  edges w := w.m
  degree w := w.G.maxDegree
  agents _ := 1
  colours a := a.agent.1.palette
  coloursAt a w := a.agent.1.paletteAt w
  bits a _ := Nat.clog 2 a.agent.1.mem
  time a w := a.agent.1.coverTime w (a.pointers w)
  timeBounded a w := ∃ T, a.agent.1.CoveredBy w (a.pointers w) T
  diameter w := w.D

/-- The model has the assumptions of the survey's variant. -/
theorem model_rotor_router_designer_assumptions : model_rotor_router_designer.assumptions = Claims.exploration_recolourable.assumptions_rotor_router_designer := rfl

/-- The rotor-router with the designer `tourPointers`. -/
noncomputable def designedRotor : DesignedAgent := ⟨rotorRouter, tourPointers⟩

/-- The designed rotor-router solves every instance. -/
theorem designedRotor_solves (w : PortWorld) :
    model_rotor_router_designer.Solves designedRotor w := rotorRouter_solves w (tourPointers w)

/-- Its node cover time is at most `2m - 1`. -/
theorem designedRotor_time (w : PortWorld) :
    model_rotor_router_designer.time designedRotor w ≤ 2 * w.m - 1 :=
  PortAgent.coverTime_le (designer_covered w)

/-- The agent that always takes port `0` fails, whatever the designer does. -/
theorem firstPort_designed_fails (f : (w : PortWorld) → firstPort.1.Colouring w) :
    ¬ model_rotor_router_designer.Solves ⟨firstPort, f⟩ pathThree := by
  intro h
  refine firstPort_fails fun c₀ => ?_
  have : c₀ = f pathThree := funext fun v => Subsingleton.elim (α := Fin 1) _ _
  rw [this]; exact h

/-- **Row** [Bampas2009LockIn], Sect. 2.1, p. 427: `0` bits and `O(m)` moves. -/
theorem Bampas2009LockIn_rotor_router_designer_0_at_model :
    Claims.exploration_recolourable.obligation_Bampas2009LockIn_rotor_router_designer_0
      model_rotor_router_designer model_rotor_router_designer_assumptions :=
  ⟨designedRotor, 0, ⟨pathThree, trivial, trivial⟩, trivial, fun w _ => bits_eq_zero rotorRouter w,
    ⟨⟨2, fun w _ => (designedRotor_time w).trans
      ((Nat.sub_le _ _).trans (Nat.le_add_right _ 2))⟩,
      fun w _ => ⟨_, designer_covered w⟩⟩,
    fun w _ => designedRotor_solves w⟩

/-- **Row** "optimal memory": zero bits (the same statement as the row above). -/
theorem optimal_memory_rotor_router_designer_at_model :
    Claims.exploration_recolourable.obligation_optimal_memory_rotor_router_designer
      model_rotor_router_designer model_rotor_router_designer_assumptions :=
  Bampas2009LockIn_rotor_router_designer_0_at_model

/-- The row with its bounds written in. -/
theorem rotor_router_designer_2m_at_model :
    ClaimT model_rotor_router_designer Bound.finite
      (Bound.atMost fun w => max (model_rotor_router_designer.degree w) 1) (Bound.exact 0)
      (Bound.atMost fun w => 2 * model_rotor_router_designer.edges w) :=
  ⟨designedRotor, 0, ⟨pathThree, trivial, trivial⟩, fun w _ => rotorRouter_coloursAt w,
    fun w _ => bits_eq_zero rotorRouter w,
    ⟨fun w _ => (designedRotor_time w).trans (Nat.sub_le _ _), fun w _ => ⟨_, designer_covered w⟩⟩,
    fun w _ => designedRotor_solves w⟩

end MobilityMatters.Survey.ExplorationRecolourable
