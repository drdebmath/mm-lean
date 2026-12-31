module

public import MobilityMatters.Survey.DecidingAgents.Problems
public import MobilityMatters.Survey.DecidingAgents.Proofs
public import MobilityMatters.Formalization.Previews.DecidingAgents.SingleSize
public import MobilityMatters.Formalization.Previews.DecidingAgents.SingleMap
public import MobilityMatters.Formalization.Claims.DecidingAgents.SingleSize
public import MobilityMatters.Formalization.Claims.DecidingAgents.SingleMap

@[expose] public section


/-!
# Deciding agents: the restated `single-size` and `single-map` rows (hub task 346)

Fraigniaud & Pelc, "Decidability classes for mobile agents computing", arXiv 1011.2719 v1
(`papers/Fraigniaud2017Decidability`), §4, Thm 4.3, p.14, and Figure 1 (c), (d). Hub task 192
restated the rows over the concrete models (ruling of 18 Nov 2026, Q1 and Q2).

* **single-size** (one agent that knows `n`): Thm 4.3, p.14, "map ∉ MAD1^#nodes ... there exist
  non-isomorphic graphs with the same size and the same quotient (Figure 1 (c) and (d))". With
  `H = trianglesG` (Fig. 1(d), two oriented triangles joined by port 2 at `0 – 3`), the lone agent
  started at node `0` of `hexG` (Fig. 1(c), oriented six-cycle with the chord `0 – 3`, the same six
  nodes) sees the same views and decides the same as on `trianglesG`
  (`Proofs.equal_size_simulation`), and is told the same `n = 6`; `hexG` is not `isoProb trianglesG`
  (`hex_not_piso_triangles`), nor even isomorphic to `trianglesG` as a plain graph
  (`hex_not_graphIso_triangles`). Both graphs are valid, connected and simple, so both instances
  are in the class `w.prob = isoProb trianglesG ∧ w.c.g.Simple`, and the agent errs on one.
* **single-map** (one agent with a map): the source's "MAD1^map = Δ1" (Thm 4.3, p.14; proof:
  "if the map G is given to the agent then it can compute its starting position s ∈ V(G) (up to
  automorphism)") is a SOURCE ERROR of arXiv v1. The agent is told the port graph `c.g` and nothing
  else (`knowOf_single_map`; a `PGraph` has no start node, and the knowledge depends on the graph
  only, `knowOf_single_map_of_graph`): the paper's "an agent with a map of the graph" not knowing
  its position. On `mapCheckG` (oriented eight-cycle plus the port-2 matching 02, 14, 36, 57;
  simple) the starts `0` and `1` give the same run (`Proofs.mapCheck_simulation`), and
  `rootChordProblem` holds at `0` and fails at `1`, so no algorithm decides every problem on the
  simple instances (`lone_map_fails`).

| source | Lean | status |
|---|---|---|
| Thm 4.3 p.14, single-size lower bound (time impossible) | `obligation_lb_Fraigniaud2017Decidability_single_size_0` | PROVED |
| same, optimality of memory (impossible) | `obligation_optimal_memory_single_size` | PROVED |
| same, optimality of time (impossible) | `obligation_optimal_time_single_size` | PROVED |
| Thm 4.3 p.14, "MAD1^map = Δ1" (single-map result 0) | `refuted_obligation_Fraigniaud2017Decidability_single_map_0` (`¬` of the row) | REFUTED (SOURCE ERROR, arXiv v1), proved |
| p.13, the map is the graph, not the position (review point (a) of #192) | `knowOf_single_map`, `knowOf_single_map_of_graph`, `knowOf_mapCheck` | PROVED |
| `isoProb` reading of `G = H` (plain-graph isomorphism also fails) | `hex_not_graphIso_triangles` | PROVED |

Model notes: one agent; the view is (degree, entry port, `∅`); programs are arbitrary
deterministic functions with unbounded state (a superset of the paper's Turing machines), so the
impossibilities are at least as strong as the paper's; problems read no identifiers (engine
finding D3); the restated classes carry `w.c.g.Simple` (D1) and fix the problem (D2). The JPDC
2017 version of Thm 4.3 is not checked here (coordinator).
-/

namespace MobilityMatters.Survey.DecidingAgents.RestatedProofsSingle

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DecidingAgents
open MobilityMatters.Survey.DecidingAgents.Models
open MobilityMatters.Survey.DecidingAgents.Problems
open MobilityMatters.Survey.DecidingAgents.Proofs

/-! ## Single-size -/

/-- `hexG` has no closed port-0 walk of length three, so it is not port-preservingly isomorphic
to `trianglesG`, which has one (`0 → 1 → 2 → 0`). -/
theorem hex_not_piso_triangles : ¬ Nonempty (PIso hexG trianglesG) := by
  rintro ⟨f⟩
  let g := f.symm
  have d : ∀ v : Fin 6, 0 < hexG.deg (g.e v) := fun v => by
    rw [g.deg]; dsimp [trianglesG]; split_ifs <;> omega
  refine hex_no ⟨g.e 0, g.e 1, g.e 2, d 0, d 1, d 2, ?_, ?_, ?_⟩
  · show hexG.nbr (g.e 0) 0 = g.e 1
    rw [g.nbr 0 0 (by decide)]; rfl
  · show hexG.nbr (g.e 1) 0 = g.e 2
    rw [g.nbr 1 0 (by decide)]; rfl
  · show hexG.nbr (g.e 2) 0 = g.e 0
    rw [g.nbr 2 0 (by decide)]; rfl

/-- The adjacency of `hexG` through a port below three (every port of `hexG` is below three). -/
theorem hex_adj_iff (u v : Fin 6) :
    hexG.Adj u v ↔ ∃ p : Fin 3, p.val < hexG.deg u ∧ hexG.nbr u p.val = v := by
  constructor
  · rintro ⟨p, hp, h⟩
    have hp3 : p < 3 := by dsimp [hexG] at hp; split_ifs at hp <;> omega
    exact ⟨⟨p, hp3⟩, hp, h⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨p.val, hp, h⟩

/-- The adjacency of `trianglesG` through a port below three (every port of `trianglesG` is below three); the analogue of `hex_adj_iff`, proved the same way. -/
theorem triangles_adj_iff (u v : Fin 6) :
    trianglesG.Adj u v ↔ ∃ p : Fin 3, p.val < trianglesG.deg u ∧ trianglesG.nbr u p.val = v := by
  constructor
  · rintro ⟨p, hp, h⟩
    have hp3 : p < 3 := by dsimp [trianglesG] at hp; split_ifs at hp <;> omega
    exact ⟨⟨p, hp3⟩, hp, h⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨p.val, hp, h⟩

/-- `hexG` (the six-cycle with the chord `0 – 3`) has no triangle. -/
theorem hex_triangle_free : ∀ u v w : Fin 6,
    ¬ ((PGraph.graph hexG).Adj u v ∧ (PGraph.graph hexG).Adj v w ∧ (PGraph.graph hexG).Adj w u) := by
  have key : ∀ u v w : Fin 6,
      ¬ ((u ≠ v ∧ ((∃ p : Fin 3, p.val < hexG.deg u ∧ hexG.nbr u p.val = v) ∨
            (∃ p : Fin 3, p.val < hexG.deg v ∧ hexG.nbr v p.val = u))) ∧
         (v ≠ w ∧ ((∃ p : Fin 3, p.val < hexG.deg v ∧ hexG.nbr v p.val = w) ∨
            (∃ p : Fin 3, p.val < hexG.deg w ∧ hexG.nbr w p.val = v))) ∧
         (w ≠ u ∧ ((∃ p : Fin 3, p.val < hexG.deg w ∧ hexG.nbr w p.val = u) ∨
            (∃ p : Fin 3, p.val < hexG.deg u ∧ hexG.nbr u p.val = w)))) := by
    decide
  intro u v w h
  simp only [PGraph.graph, SimpleGraph.fromRel_adj, hex_adj_iff] at h
  exact key u v w h

/-- **The witnesses are not isomorphic as plain graphs either**: the simple graph underlying
`hexG` is not isomorphic to that of `trianglesG` (the latter has the triangle `0, 1, 2`). -/
theorem hex_not_graphIso_triangles :
    ¬ Nonempty (PGraph.graph hexG ≃g PGraph.graph trianglesG) := by
  rintro ⟨f⟩
  have adj : ∀ u v : Fin 6, u ≠ v → trianglesG.Adj u v → (PGraph.graph trianglesG).Adj u v :=
    fun u v hne h => by
      rw [PGraph.graph, SimpleGraph.fromRel_adj]; exact ⟨hne, Or.inl h⟩
  have h01 := adj 0 1 (by decide) ⟨0, by decide, by decide⟩
  have h12 := adj 1 2 (by decide) ⟨0, by decide, by decide⟩
  have h20 := adj 2 0 (by decide) ⟨0, by decide, by decide⟩
  refine hex_triangle_free (f.symm 0) (f.symm 1) (f.symm 2) ⟨?_, ?_, ?_⟩
  · exact f.symm.map_rel_iff.mpr h01
  · exact f.symm.map_rel_iff.mpr h12
  · exact f.symm.map_rel_iff.mpr h20

/-- A lone agent that knows `n` errs on `isoProb trianglesG` over the simple graphs: it cannot
tell `hexCfg` (a no-instance) from `trianglesCfg` (a yes-instance). -/
theorem lone_size_iso_fails (alg : Problem → Program) :
    ¬ ∀ w, InstanceOk axes_single_size w → (w.prob = isoProb trianglesG ∧ w.c.g.Simple) →
      DSolves axes_single_size alg w := by
  intro hall
  have hok : axes_single_size.team.ok 1 := rfl
  have hK : ∀ c : Config, c.g.n = 6 → knowOf axes_single_size c = ⟨some 6, none, none⟩ := by
    intro c hc
    simp [knowOf, axes_single_size, hc]
  set prog := alg (isoProb trianglesG)
  have hC := hall ⟨isoProb trianglesG, hexCfg, fun _ => 0⟩
    ⟨hex_valid, hex_connected, hok, fun i j _ => Subsingleton.elim i j⟩
    ⟨rfl, Previews.deciding_agents.hex_simple⟩
  obtain ⟨-, -, -, hno⟩ := hC
  obtain ⟨i, T, hT⟩ := hno hex_not_piso_triangles
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have hP := hall ⟨isoProb trianglesG, trianglesCfg, fun _ => 0⟩
    ⟨triangles_valid, triangles_connected, hok, fun i j _ => Subsingleton.elim i j⟩
    ⟨rfl, Previews.deciding_agents.triangles_simple⟩
  obtain ⟨-, -, hyes, -⟩ := hP
  have hsim := (equal_size_simulation prog ⟨some 6, none, none⟩ T).2.2.1
  have hT' : (run prog ⟨some 6, none, none⟩ hexCfg (fun _ => 0) T 0).dec = some false := by
    simpa only [runOf, hK hexCfg rfl] using hT
  have := hyes ⟨PIso.refl trianglesG⟩ 0 T false (by
    simp only [runOf, hK trianglesCfg rfl]
    rw [← hsim, hT'])
  exact absurd this (by decide)

/-- **The restated single-size proposition** (`Previews.deciding_agents.restated_single_size`),
with the witness `H = trianglesG`. -/
theorem restated_single_size_proved : Previews.deciding_agents.restated_single_size := by
  refine ⟨trianglesG, triangles_valid, triangles_connected,
    Previews.deciding_agents.triangles_simple, ?_⟩
  rintro ⟨alg, C, -, -, -, -, hall⟩
  exact lone_size_iso_fails alg fun w hw hP => hall w ⟨⟨hw, trivial⟩, hP⟩

/-- The single-size lower bound (time: impossible, Thm 4.3, p.14) for `model_single_size`, obtained from `restated_single_size_proved` through the generated `restated_single_size_generated` equivalence. -/
theorem obligation_lb_Fraigniaud2017Decidability_single_size_0 :
    Claims.deciding_agents.obligation_lb_Fraigniaud2017Decidability_single_size_0
      model_single_size rfl :=
  ((Previews.deciding_agents.restated_single_size_generated model_single_size).1 rfl).2
    restated_single_size_proved

/-- Optimality of memory for `model_single_size` (impossible): the same restated proposition `restated_single_size_proved`, transported through `restated_single_size_generated`. -/
theorem obligation_optimal_memory_single_size :
    Claims.deciding_agents.obligation_optimal_memory_single_size model_single_size rfl :=
  ((Previews.deciding_agents.restated_single_size_generated model_single_size).2.1 rfl).2
    restated_single_size_proved

/-- Optimality of time for `model_single_size` (impossible): the same restated proposition `restated_single_size_proved`, transported through `restated_single_size_generated`. -/
theorem obligation_optimal_time_single_size :
    Claims.deciding_agents.obligation_optimal_time_single_size model_single_size rfl :=
  ((Previews.deciding_agents.restated_single_size_generated model_single_size).2.2 rfl).2
    restated_single_size_proved

/-! ## Single-map -/

/-- **The map withholds the start** (review point (a) of hub task 192): in `model_single_map`
the agent is told the port graph `c.g` and nothing else (no size, no team size), and a `PGraph`
carries no start node. -/
theorem knowOf_single_map (c : Config) : knowOf axes_single_map c = ⟨none, some c.g, none⟩ := by
  simp [knowOf, axes_single_map]

/-- The knowledge of the agent in `model_single_map` depends on the graph only: two
configurations on the same graph (whatever their starts, team and inputs) give the same
knowledge. -/
theorem knowOf_single_map_of_graph (c c' : Config) (h : c.g = c'.g) :
    knowOf axes_single_map c = knowOf axes_single_map c' := by
  rw [knowOf_single_map, knowOf_single_map, h]

/-- In particular the two starts `0` and `1` of `mapCheckG` get the same map. -/
theorem knowOf_mapCheck : knowOf axes_single_map (mapCheckCfg 0) =
    knowOf axes_single_map (mapCheckCfg 1) :=
  knowOf_single_map_of_graph _ _ rfl

/-- A lone agent with the map errs on `rootChordProblem` over the simple graphs: it cannot tell
the start `1` of `mapCheckG` (a no-instance) from the start `0` (a yes-instance). -/
theorem lone_map_fails (alg : Problem → Program) :
    ¬ ∀ w, InstanceOk axes_single_map w → w.c.g.Simple → DSolves axes_single_map alg w := by
  intro hall
  have hn := hall ⟨rootChordProblem, mapCheckCfg 1, fun _ => 0⟩ (mapCheck_admitted alg 1)
    Previews.deciding_agents.mapCheck_simpleG
  obtain ⟨_, _, _, hno⟩ := hn
  obtain ⟨i, T, hT⟩ := hno mapCheck_no
  have hi : i = 0 := Subsingleton.elim i 0
  subst i
  have hy := hall ⟨rootChordProblem, mapCheckCfg 0, fun _ => 0⟩ (mapCheck_admitted alg 0)
    Previews.deciding_agents.mapCheck_simpleG
  obtain ⟨_, _, hyes, _⟩ := hy
  have hsim := (mapCheck_simulation (alg rootChordProblem) ⟨none, some mapCheckG, none⟩ T).2.2
  have hT' : (run (alg rootChordProblem) ⟨none, some mapCheckG, none⟩
      (mapCheckCfg 1) (fun _ => 0) T 0).dec = some false := by
    simpa only [runOf, knowOf_single_map] using hT
  have : false = true := hyes mapCheck_yes 0 T false (by
    simp only [runOf, knowOf_single_map]
    rw [hsim, hT'])
  contradiction

/-- **REFUTED (SOURCE ERROR, arXiv v1 Thm 4.3 "MAD1^map = Δ1")**: no algorithm decides every
problem on every simple instance of `model_single_map`. -/
theorem refuted_obligation_Fraigniaud2017Decidability_single_map_0 :
    ¬ Claims.deciding_agents.obligation_Fraigniaud2017Decidability_single_map_0
      model_single_map rfl := by
  rintro ⟨alg, C, -, -, -, -, hall⟩
  exact lone_map_fails alg fun w hw hs => hall w ⟨⟨hw, trivial⟩, hs⟩

end MobilityMatters.Survey.DecidingAgents.RestatedProofsSingle
