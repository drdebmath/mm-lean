module

public import MobilityMatters.Survey.BlackHoleSearch.GeneratedSod
public import MobilityMatters.Papers.BlackHoleEmergingThree
public import MobilityMatters.Survey.BlackHoleSearch.Shared.EsolvesNotOne

@[expose] public section

/-!
# The eventually-emerging black hole: the obligations over the generated models

The generated models of `emerging-ring-sync` (a ring, a sense of direction, synchronous agents,
no marking) and `emerging-sync` (graphs, `n` known, synchronous agents, no marking) are
assembled with `appearance = eventual`: the adversary picks the node and the time of the
appearance (the home base only from time `1`), and the goal is `BlackHoleEmerging.ESolves`
([Bonnet2026Searching], explicit termination).

| obligation | theorem |
|---|---|
| `lb_Bonnet2026Searching_emerging_ring_sync_0`: at least 3 agents (uniform) | `lb_emerging_ring_sync` |
| `lb_Bonnet2026Searching_emerging_sync_0`: at least 3 agents (uniform) | `lb_emerging_sync` |
| `Bonnet2026Searching_emerging_ring_sync_0`: 3 agents, `O(n)` rounds after the appearance | `result_emerging_ring_sync` (`three_agents_solve_emerging_time`: at most `8n + 10` rounds) |
| `optimal_agents_emerging_ring_sync`: three | `optimal_agents_emerging_ring_sync` (`BlackHoleEmergingThree.three_agents_solve_emerging_home`: Algorithm A3) |

Both from Theorem 1 of [Bonnet2026Searching] (`BlackHoleEmerging.two_agents_fail_emerging`,
proved for every ring of at least five nodes), and, for teams of one agent, from the initial
black hole (`erun_zero`, `sync_one_agent_fails`).  Not vacuous: four agents solve the triangle
in both models (`triProtocol_solves`).
-/

namespace MobilityMatters.Survey.BlackHoleSearch.GeneratedEmerging

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel MobilityMatters.Papers.BlackHoleSyncModel
open MobilityMatters.Papers.BlackHoleEmerging MobilityMatters.Assemble.BlackHole
open MobilityMatters.Survey.BlackHoleSearch.Models

/-! ## Teams of at most two agents fail -/

/-- **No agent, or one agent, fails with an eventually-emerging black hole**: a black hole that
is there from time `0` is the initial one (`erun_zero`), and one agent never suffices for it
(`sync_one_agent_fails`). -/
theorem esolves_not_one {V : Type} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (hG : NoLoops G)
    (P : SProtocol ℕ ℕ D) (h u v : V) (hu : u ≠ h) (hv : v ≠ h) (huv : u ≠ v) (k : ℕ)
    (hk : k < 2) : ¬ ESolves G h P k :=
  Shared.EsolvesNotOne.esolves_not_one G hG P h u v hu hv huv k hk

/-- On the ring of five nodes, no team of at most two agents solves the problem. -/
theorem ring5_fails (P : SProtocol ℕ ℕ 2) (k : ℕ) (hk : k ≤ 2) :
    ¬ ESolves (ring 5 (by norm_num) 2 le_rfl) 0 P k := by
  rcases Nat.lt_or_eq_of_le hk with hk | rfl
  · exact esolves_not_one _ (ring_noLoops (n := 5) (by norm_num) le_rfl) P 0 1 2 (by decide)
      (by decide) (by decide) k hk
  · exact two_agents_fail_emerging 5 le_rfl P

/-- `ESolves` reads the graph only through its network. -/
theorem esolves_net {V : Type} [DecidableEq V] {D : ℕ} {G G' : PortGraph V D}
    (hGG : net G = net G') (h : V) (P : SProtocol ℕ ℕ D) (k : ℕ) :
    ESolves G h P k ↔ ESolves G' h P k := by
  unfold ESolves; rw [hGG]

/-! ## The displacement coding of an oriented ring is a sense of direction -/

/-- The displacement of a port sequence on an oriented ring. -/
def dispN (n : ℕ) (ps : List (Fin 2)) : ZMod n :=
  (ps.map (fun p => if p.val = 0 then (1 : ZMod n) else -1)).sum

/-- The displacement coding. -/
def dispCode (n : ℕ) (ps : List (Fin 2)) : ℕ := (dispN n ps).val

theorem follow_ringL0 (n : ℕ) (hn : 3 ≤ n) (x : ZMod n) (ps : List (Fin 2)) :
    follow (net (Papers.BlackHoleRingTwoAgents.ringL n hn (fun _ => 0))) x ps =
      some (x + dispN n ps) := by
  induction ps generalizing x with
  | nil => simp [follow, dispN]
  | cons p ps ih =>
    have hp : p.val < (net (Papers.BlackHoleRingTwoAgents.ringL n hn (fun _ => 0))).degree x :=
      p.isLt
    simp only [follow, hp, ite_true]
    rw [ih]
    congr 1
    fin_cases p <;>
      simp [net, Papers.BlackHoleRingTwoAgents.ringL, dispN] <;> ring

/-- **The displacement coding is a weak sense of direction** of the oriented ring. -/
theorem dispCode_sod (n : ℕ) (hn : 3 ≤ n) :
    WeakSoD (Papers.BlackHoleRingTwoAgents.ringL n hn (fun _ => 0)) (dispCode n) := by
  have : NeZero n := ⟨by omega⟩
  intro x p q y z hp hq
  rw [follow_ringL0] at hp hq
  cases hp; cases hq
  constructor
  · intro h
    have : dispN n p = dispN n q := ZMod.val_injective n h
    rw [this]
  · intro h
    have : dispN n p = dispN n q := by linear_combination h
    simp [dispCode, this]

/-! ## `emerging-ring-sync` -/

/-- The oriented ring of five nodes with its sense of direction. -/
def ring5Sod : RingInst := ⟨5, by norm_num, fun _ => 0, 0, dispCode 5⟩

/-- **The survey's lower bound [Bonnet2026Searching] for `emerging-ring-sync`: at least three
agents — PROVED in the generated model** (uniform: no algorithm with at most two agents solves
every admitted instance; it fails on the oriented ring of five nodes). -/
theorem lb_emerging_ring_sync :
    Claims.black_hole_search.obligation_lb_Bonnet2026Searching_emerging_ring_sync_0
      model_emerging_ring_sync model_emerging_ring_sync_assumptions := by
  rintro ⟨alg, ha, -, -, -, -, hall⟩
  have hk : team axes_emerging_ring_sync alg ≤ 2 := ha ring5Sod
  have hsol := hall ring5Sod (fun _ => ⟨dispCode_sod 5 (by norm_num), fun _ => rfl⟩) trivial
  change ESolves (Papers.BlackHoleRingTwoAgents.ringL 5 (by norm_num) (fun _ => 0)) 0
    (proto axes_emerging_ring_sync (alg : Algo axes_emerging_ring_sync) ring5Sod)
    (team axes_emerging_ring_sync alg) at hsol
  exact ring5_fails _ _ hk
    ((esolves_net (Papers.BlackHoleRingTwoAgents.net_ring_eq (n := 5) (by norm_num)) _ _ _).mpr
      hsol)

/-! ## `emerging-sync` -/

/-- The ring of five nodes, as a graph instance. -/
def ring5Graph : GraphInst where
  n := 5
  D := 2
  G := ring 5 (by norm_num) 2 le_rfl
  h := 0
  noLoops := ring_noLoops (n := 5) (by norm_num) le_rfl
  twoConnected := ring_twoConnected (n := 5) (by norm_num) le_rfl

/-- **The survey's lower bound [Bonnet2026Searching] for `emerging-sync`: at least three agents
— PROVED in the generated model** (a ring is a graph: the algorithms fail on the ring of five
nodes). -/
theorem lb_emerging_sync :
    Claims.black_hole_search.obligation_lb_Bonnet2026Searching_emerging_sync_0
      model_emerging_sync model_emerging_sync_assumptions := by
  rintro ⟨alg, ha, -, -, -, -, hall⟩
  have hk : team axes_emerging_sync alg ≤ 2 := ha ring5Graph
  have hsol := hall ring5Graph (fun h => nomatch h) trivial
  change ESolves (ring 5 (by norm_num) 2 le_rfl) (0 : ZMod 5)
    (proto axes_emerging_sync (alg : Algo axes_emerging_sync) ring5Graph)
    (team axes_emerging_sync alg) at hsol
  exact ring5_fails _ _ hk hsol

/-! ## Non-vacuity: four agents solve the triangle -/

/-- **Four agents solve the triangle** (the protocol of `emerging_solver_triangle`). -/
theorem triProtocol_solves : ESolves (ring 3 le_rfl 2 le_rfl) 0 triProtocol 4 := by
  refine ⟨by norm_num, fun u t₀ _ => ⟨t₀ + 6, ?_⟩⟩
  show SSolved N3 u (XR u t₀ (t₀ + 6))
  refine ⟨?_, fun i hi => ?_⟩
  · by_cases hu : u = 1
    · refine ⟨1, follower_alive u t₀ 1 (by decide) ?_ _⟩
      rw [hu]; decide
    · exact ⟨0, follower_alive u t₀ 0 (by decide) (by simpa [yN, eq_comm] using hu) _⟩
  · by_cases hi2 : i.val < 2
    · have hnh := follower_not_here u t₀ i hi2
      rcases hs : (XR u t₀ (t₀ + 6)).status i with _ | _ | o
      · exact absurd hs hnh
      · exact absurd hs hi
      · refine ⟨o, rfl, ?_⟩
        obtain ⟨s, hs1, hs2, hs3⟩ := xr_done_origin u t₀ _ i o hs
        have hpos : (XR u t₀ (t₀ + 6)).pos i = yN i := by
          rw [hs3]
          show (pmove N3 triProtocol (XR u t₀ s) i).1 = _
          rw [xr_pmove u t₀ s i hs1]
          simp [path, hi2]
        rw [hpos]
        exact xr_sound u t₀ s i hi2 hs1 o hs2
    · exact absurd (leader_dead_late u t₀ i (by omega) _ (by omega)) hi

/-- The protocol writes back the whiteboard it reads, so discarding its writes changes
nothing. -/
theorem unmark_tri : unmark .sync triProtocol = triProtocol := rfl

/-- A protocol that waits. -/
def waitS (D : ℕ) : SProtocol ℕ ℕ D := ⟨fun _ => 0, 0, fun s v => (s, v.board, .wait)⟩

/-- The triangle protocol on two ports, waiting elsewhere. -/
def triOn (D : ℕ) : SProtocol ℕ ℕ D :=
  if hD : D = 2 then hD ▸ triProtocol else waitS D

/-- **`emerging-sync` is not vacuous.** -/
theorem emerging_sync_nonvacuous :
    ∃ alg w, (model_emerging_sync).admits alg w ∧ (model_emerging_sync).Solves alg w := by
  refine ⟨(({ P := fun _ D => triOn D, k := 4 } : KnownAlgo .sync) : Algo axes_emerging_sync),
    Generated.triangleGraphInst, (fun h => nomatch h), ?_⟩
  exact triProtocol_solves

/-- The triangle, oriented, with its sense of direction. -/
def ring3Sod : RingInst := ⟨3, le_rfl, fun _ => 0, 0, dispCode 3⟩

/-- **`emerging-ring-sync` is not vacuous.** -/
theorem emerging_ring_sync_nonvacuous :
    ∃ alg w, (model_emerging_ring_sync).admits alg w ∧ (model_emerging_ring_sync).Solves alg w := by
  refine ⟨(({ P := fun _ D _ => triOn D, k := 4 } : SodAlgo .sync) : Algo axes_emerging_ring_sync),
    ring3Sod, (fun _ => ⟨dispCode_sod 3 le_rfl, fun _ => rfl⟩), ?_⟩
  exact (esolves_net (Papers.BlackHoleRingTwoAgents.net_ring_eq (n := 3) le_rfl) _ _ _).mp
    triProtocol_solves

/-! ## Three agents suffice on the oriented rings (`emerging-ring-sync`) -/

/-- Algorithm A3 of [Bonnet2026Searching] on two ports, waiting elsewhere. -/
def threeOn (n D : ℕ) : SProtocol ℕ ℕ D :=
  if hD : D = 2 then hD ▸ Papers.BlackHoleEmergingThree.threeProtocol n else waitS D

/-- The three-agent algorithm: it reads `n` (not the coding). -/
def threeAlgo : SodAlgo .sync where
  P n D _ := threeOn n D
  k := 3

/-- **Three agents solve every admitted instance**: an admitted ring is consistently oriented
(`OrientedOf`), so it is the ring `ring n` of `BlackHoleEmergingThree`, for every home base. -/
theorem threeAlgo_solves (w : RingInst) (hor : ∀ x, w.lab x = 0) :
    SolvesAt axes_emerging_ring_sync (threeAlgo : Algo axes_emerging_ring_sync) w := by
  have hlab : w.lab = fun _ => 0 := funext hor
  obtain ⟨n, hn, lab, h, code⟩ := w
  change lab = _ at hlab
  clear hor
  change ESolves (Papers.BlackHoleRingTwoAgents.ringL n hn lab) h
    (unmark .sync (Papers.BlackHoleEmergingThree.threeProtocol n)) 3
  rw [hlab]
  rw [Generated.unmark_sync_of_board _ (Papers.BlackHoleEmergingThree.threeProtocol_board n)]
  exact (esolves_net (Papers.BlackHoleRingTwoAgents.net_ring_eq (n := n) hn) _ _ _).mp
    (Papers.BlackHoleEmergingThree.three_agents_solve_emerging_home n hn h)

/-- **The survey's optimality of `agents` for `emerging-ring-sync`: three — PROVED in the
generated model.**  Three agents solve every admitted instance (`threeAlgo_solves`), and no
algorithm with at most two agents solves the oriented ring of five nodes (`ring5_fails`). -/
theorem optimal_agents_emerging_ring_sync :
    Claims.black_hole_search.obligation_optimal_agents_emerging_ring_sync
      model_emerging_ring_sync model_emerging_ring_sync_assumptions := by
  refine ⟨⟨(threeAlgo : Algo axes_emerging_ring_sync), le_rfl, ⟨ring5Sod, fun _ => ⟨dispCode_sod 5 (by norm_num), fun _ => rfl⟩⟩,
    fun w hw => threeAlgo_solves w (hw rfl).2⟩, fun alg hall => ?_⟩
  by_contra hlt
  push Not at hlt
  have hsol := hall ring5Sod (fun _ => ⟨dispCode_sod 5 (by norm_num), fun _ => rfl⟩)
  change ESolves (Papers.BlackHoleRingTwoAgents.ringL 5 (by norm_num) (fun _ => 0)) 0
    (proto axes_emerging_ring_sync (alg : Algo axes_emerging_ring_sync) ring5Sod)
    (team axes_emerging_ring_sync alg) at hsol
  exact ring5_fails _ _ (by change team axes_emerging_ring_sync alg < 3 at hlt; omega)
    ((esolves_net (Papers.BlackHoleRingTwoAgents.net_ring_eq (n := 5) (by norm_num)) _ _ _).mpr
      hsol)

#print axioms optimal_agents_emerging_ring_sync

/-- **A3 is fast**: on an admitted ring, every run is solved at most `8n + 10` rounds after the
appearance (`three_agents_solve_emerging_time`). -/
theorem threeAlgo_cost (w : RingInst) (hor : ∀ x, w.lab x = 0) :
    CostBound axes_emerging_ring_sync (threeAlgo : Algo axes_emerging_ring_sync) w
      (8 * w.n + 10) := by
  have hlab : w.lab = fun _ => 0 := funext hor
  obtain ⟨n, hn, lab, h, code⟩ := w
  change lab = _ at hlab
  clear hor
  change ∀ u t₀, (u = h → 1 ≤ t₀) → ∃ T, T ≤ t₀ + (8 * n + 10) ∧
    SSolved (net (Papers.BlackHoleRingTwoAgents.ringL n hn lab)) u
      (erun (k := 3) (net (Papers.BlackHoleRingTwoAgents.ringL n hn lab)) u t₀ h
        (unmark .sync (Papers.BlackHoleEmergingThree.threeProtocol n)) T)
  rw [hlab, Generated.unmark_sync_of_board _ (Papers.BlackHoleEmergingThree.threeProtocol_board n),
    ← Papers.BlackHoleRingTwoAgents.net_ring_eq (n := n) hn]
  intro u t₀ _
  obtain ⟨T, hT, hs⟩ := Papers.BlackHoleEmergingThree.three_agents_solve_emerging_time n hn h u t₀
  exact ⟨T, by omega, hs⟩

/-- **The survey's result [Bonnet2026Searching] for `emerging-ring-sync`: three agents,
`O(n)` rounds after the appearance — PROVED in the generated model** (Algorithm A3; the cost
of the model is the number of rounds after the appearance, at most `8n + 10`). -/
theorem result_emerging_ring_sync :
    Claims.black_hole_search.obligation_Bonnet2026Searching_emerging_ring_sync_0
      model_emerging_ring_sync model_emerging_ring_sync_assumptions := by
  classical
  refine MobilityMatters.Formalization.Claim.claimT_of_admitted (fun _ _ h => by first | rfl | exact h.1)
    (fun _ _ _ => rfl) ?_
  refine ⟨(threeAlgo : Algo axes_emerging_ring_sync), fun _ => le_rfl, trivial, trivial,
    ⟨⟨10, fun w => ?_⟩, fun w hw => ⟨_, threeAlgo_cost w (hw rfl).2⟩⟩, ⟨ring5Sod, fun _ => ⟨dispCode_sod 5 (by norm_num), fun _ => rfl⟩⟩,
    fun w hw => threeAlgo_solves w (hw rfl).2⟩
  change cost axes_emerging_ring_sync (threeAlgo : Algo axes_emerging_ring_sync) w ≤
    10 * w.n + 10
  by_cases hadm : Admitted axes_emerging_ring_sync w
  · have := cost_le axes_emerging_ring_sync (threeAlgo : Algo axes_emerging_ring_sync)
      (w : RingInst) _ (threeAlgo_cost w (hadm rfl).2)
    omega
  · unfold cost
    simp [hadm]

#print axioms result_emerging_ring_sync
#print axioms lb_emerging_ring_sync
#print axioms lb_emerging_sync
#print axioms emerging_sync_nonvacuous
#print axioms emerging_ring_sync_nonvacuous

end MobilityMatters.Survey.BlackHoleSearch.GeneratedEmerging
