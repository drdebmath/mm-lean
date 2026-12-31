module

public import MobilityMatters.Survey.BroadcastAgents.TeamShapes
public import MobilityMatters.Survey.BroadcastAgents.Models.Assumptions.Static

@[expose] public section

/-!
# The distance lower bound `⌈D/2⌉` for broadcast on a static graph

[Moses2026Broadcasting], Lemma 22 and Theorem 23: the adversary places the source agent and an
ignorant agent at distance `D`; every agent moves along at most one edge per round, and the
message travels only with the agents, so after `r` rounds the message is within `r` of the
source's start and every agent within `r` of its own start.  An ignorant agent `D` away from the
source is therefore informed no earlier than round `⌈D/2⌉ = (D + 1) / 2`.

The instance: the path of `N + 2` nodes (`pathGraph`), of diameter at least `N + 1`, with the
two agents on a diametral pair.  The bound holds for **every** program, so the hypothesis of the
generated row (the program solves the admitted instances) is not used; it is met
(`lb_static_nonvacuous`) by the two-agent program of row 1 (`TeamShapes.static_two_time`).
-/

namespace MobilityMatters.Survey.BroadcastAgents.DiameterLower

open MobilityMatters.Formalization
open MobilityMatters.Assemble.BroadcastAgents
open MobilityMatters.Survey.BroadcastAgents.Models
open MobilityMatters.Survey.BroadcastAgents.Core
open MobilityMatters.Survey.BroadcastAgents.TeamShapes

/-- One round moves an agent at most one edge of `G`, when the snapshot is a subgraph of `G`. -/
theorem next_pos_dist_le (alg : BAlgorithm) {n : ℕ} (G H : SimpleGraph (Fin n)) (hH : H ≤ G)
    (s : BState n alg.agents) (i : Fin alg.agents) :
    G.dist (s.pos i) ((s.next alg G H).pos i) ≤ 1 := by
  simp only [BState.next]
  rcases moveTo_cases H (s.pos i) (alg.step n G ⟨H, s.pos, s.informed⟩ s.hist i) with
    ⟨hadj, heq⟩ | heq
  · rw [heq]; exact (SimpleGraph.dist_eq_one_iff_adj.mpr (hH hadj)).le
  · rw [heq]; simp

/-- **Every agent stays within `r` of its start** after `r` rounds. -/
theorem run_dist_start_le (alg : BAlgorithm) {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.Connected) (start : Fin alg.agents → Fin n) (adv : BAdversary n alg.agents)
    (hadv : ∀ s, adv s ≤ G) (i : Fin alg.agents) :
    ∀ r, G.dist (start i) ((run alg G start adv r).pos i) ≤ r
  | 0 => by simp [run, initState]
  | r + 1 => by
    have ih := run_dist_start_le alg G hG start adv hadv i r
    have hstep := next_pos_dist_le alg G _ (hadv (run alg G start adv r))
      (run alg G start adv r) i
    rw [run_succ]
    have := hG.dist_triangle (u := start i) (v := (run alg G start adv r).pos i)
      (w := ((run alg G start adv r).next alg G (adv (run alg G start adv r))).pos i)
    omega

/-- **The message stays within `r` of the source's start** after `r` rounds: an informed agent
is within `r` of the start of the source agent `0`. -/
theorem informed_near_source (alg : BAlgorithm) {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.Connected) (start : Fin alg.agents → Fin n) (adv : BAdversary n alg.agents)
    (hadv : ∀ s, adv s ≤ G) :
    ∀ r i, (run alg G start adv r).informed i →
      ∃ j : Fin alg.agents, j.val = 0 ∧ G.dist ((run alg G start adv r).pos i) (start j) ≤ r
  | 0, i, hi => ⟨i, hi, by simp [run, initState]⟩
  | r + 1, i, hi => by
    set s := run alg G start adv r with hs
    have hrun : run alg G start adv (r + 1) = s.next alg G (adv s) := by rw [run_succ]
    rw [hrun] at hi ⊢
    rcases hi with hi | ⟨j, hj, hpos⟩
    · obtain ⟨j0, hj0, hd⟩ := informed_near_source alg G hG start adv hadv r i hi
      rw [← hs] at hd
      refine ⟨j0, hj0, ?_⟩
      have h1 := next_pos_dist_le alg G _ (hadv s) s i
      have := hG.dist_triangle (u := (s.next alg G (adv s)).pos i) (v := s.pos i) (w := start j0)
      rw [SimpleGraph.dist_comm] at h1
      omega
    · obtain ⟨j0, hj0, hd⟩ := informed_near_source alg G hG start adv hadv r j hj
      rw [← hs] at hd
      have hpos' : (s.next alg G (adv s)).pos j = (s.next alg G (adv s)).pos i := hpos
      refine ⟨j0, hj0, ?_⟩
      have h1 := next_pos_dist_le alg G _ (hadv s) s j
      have := hG.dist_triangle (u := (s.next alg G (adv s)).pos j) (v := s.pos j) (w := start j0)
      rw [SimpleGraph.dist_comm] at h1
      rw [← hpos']
      omega

/-- **The bottleneck of distance**: an agent informed by round `r` started at most `2 r` from
the source agent. -/
theorem informed_dist_le (alg : BAlgorithm) {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.Connected) (start : Fin alg.agents → Fin n) (adv : BAdversary n alg.agents)
    (hadv : ∀ s, adv s ≤ G) (r : ℕ) (i : Fin alg.agents)
    (hi : (run alg G start adv r).informed i) :
    ∃ j : Fin alg.agents, j.val = 0 ∧ G.dist (start i) (start j) ≤ 2 * r := by
  obtain ⟨j, hj, hd⟩ := informed_near_source alg G hG start adv hadv r i hi
  have h1 := run_dist_start_le alg G hG start adv hadv i r
  have := hG.dist_triangle (u := start i) (v := (run alg G start adv r).pos i) (w := start j)
  exact ⟨j, hj, by omega⟩

/-! ## The path instance -/

/-- A walk of the path graph changes the label by at most its length. -/
theorem pathGraph_walk_val_le {n : ℕ} {a b : Fin n} (p : (SimpleGraph.pathGraph n).Walk a b) :
    b.val ≤ a.val + p.length := by
  induction p with
  | nil => simp
  | cons h q ih =>
    rw [SimpleGraph.pathGraph_adj] at h
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- The path of `N + 2` nodes has diameter at least `N + 1`. -/
theorem pathGraph_diam_ge (N : ℕ) : N + 1 ≤ (SimpleGraph.pathGraph (N + 2)).diam := by
  have hG : (SimpleGraph.pathGraph (N + 2)).Connected := SimpleGraph.pathGraph_connected (N + 1)
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist (0 : Fin (N + 2)) (Fin.last (N + 1))
  have h1 := pathGraph_walk_val_le p
  have h2 := dist_le_graphDiameter hG (0 : Fin (N + 2)) (Fin.last (N + 1))
  simp only [Fin.val_last, Fin.val_zero] at h1
  unfold graphDiameter at h2
  omega

/-- The diametral pair of the path of `N + 2` nodes. -/
theorem pathGraph_diametral (N : ℕ) :
    ∃ u v : Fin (N + 2), u ≠ v ∧
      (SimpleGraph.pathGraph (N + 2)).dist u v = (SimpleGraph.pathGraph (N + 2)).diam := by
  obtain ⟨u, v, huv⟩ := (SimpleGraph.pathGraph (N + 2)).exists_dist_eq_diam
  refine ⟨u, v, ?_, huv⟩
  rintro rfl
  have := pathGraph_diam_ge N
  simp at huv
  omega

/-- The start of the two agents on a diametral pair. -/
def pairStart {n : ℕ} (u v : Fin n) : Fin 2 → Fin n := fun i => if i.val = 0 then u else v

theorem pairStart_injective {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    Function.Injective (pairStart u v) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [pairStart]

/-- The first node of the diametral pair. -/
noncomputable def pu (N : ℕ) : Fin (N + 2) := (pathGraph_diametral N).choose

/-- The second node of the diametral pair. -/
noncomputable def pv (N : ℕ) : Fin (N + 2) := (pathGraph_diametral N).choose_spec.choose

theorem pu_ne_pv (N : ℕ) : pu N ≠ pv N := (pathGraph_diametral N).choose_spec.choose_spec.1

theorem dist_pv_pu (N : ℕ) :
    (SimpleGraph.pathGraph (N + 2)).dist (pv N) (pu N) = (SimpleGraph.pathGraph (N + 2)).diam := by
  rw [SimpleGraph.dist_comm]; exact (pathGraph_diametral N).choose_spec.choose_spec.2

/-- **The path instance**: the path of `N + 2` nodes, two agents on a diametral pair. -/
noncomputable def pathInstance (N : ℕ) : BInstance :=
  ⟨N + 2, SimpleGraph.pathGraph (N + 2), 2, pairStart (pu N) (pv N)⟩

theorem pathInstance_ok (ax : BroadcastAxes) (hax : ax.topology = .arbitrary) (N : ℕ) :
    InstanceOk ax (pathInstance N) := by
  refine ⟨SimpleGraph.pathGraph_connected (N + 1), ?_, le_rfl, ?_⟩
  · rw [hax]; trivial
  · exact pairStart_injective (pu_ne_pv N)

/-- **The fixed-team lower bound on the path instance**: every algorithm of the team two either
has no uniform time bound or takes at least `⌈D/2⌉` rounds, `D` the diameter. -/
theorem path_time_ge (ax : BroadcastAxes) (alg : BAlgorithm) (N : ℕ)
    (hTB : (assemble ax broadcastGoal).timeBounded alg (pathInstance N)) :
    ((assemble ax broadcastGoal).diameter (pathInstance N) + 1) / 2 ≤
      (assemble ax broadcastGoal).time alg (pathInstance N) := by
  classical
  obtain ⟨h, T, hT⟩ := hTB
  have hG : (pathInstance N).G.Connected := SimpleGraph.pathGraph_connected (N + 1)
  have hex : ∃ T, TimeBound ax alg (pathInstance N) h T := ⟨T, hT⟩
  change (graphDiameter (pathInstance N).G + 1) / 2 ≤ instanceTime ax alg (pathInstance N)
  unfold instanceTime
  rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true hex)]
  set T₀ := Nat.find hex
  obtain ⟨r, hr, hb⟩ := Nat.find_spec hex (fun _ => (pathInstance N).G)
    (fun _ => ⟨le_rfl, hG, fun _ => rfl⟩)
  let i1 : Fin alg.agents := ⟨1, by rw [h]; show 1 < 2; omega⟩
  obtain ⟨j, hj, hd⟩ := informed_dist_le alg _ hG (startOf alg (pathInstance N) h)
    (fun _ => (pathInstance N).G) (fun _ => le_rfl) r i1 (hb i1)
  have hs1 : startOf alg (pathInstance N) h i1 = pv N := by
    show pairStart (pu N) (pv N) (Fin.cast h i1) = _
    rfl
  have hs0 : startOf alg (pathInstance N) h j = pu N := by
    show pairStart (pu N) (pv N) (Fin.cast h j) = _
    simp only [pairStart]
    split
    · rfl
    · rename_i hc; exact absurd hj hc
  rw [hs1, hs0] at hd
  change (SimpleGraph.pathGraph (N + 2)).dist (pv N) (pu N) ≤ 2 * r at hd
  rw [dist_pv_pu] at hd
  change ((SimpleGraph.pathGraph (N + 2)).diam + 1) / 2 ≤ T₀
  omega

/-- **`obligation_lb_Moses2026Broadcasting_static_0`, as generated**: every program (in
particular every program that solves the admitted instances) takes at least `⌈D/2⌉` rounds, or
has no uniform time bound, on an admitted instance of every large diameter. -/
theorem lb_static :
    Claims.broadcast_agents.obligation_lb_Moses2026Broadcasting_static_0 model_static
      model_static_assumptions := by
  intro u _ N
  refine ⟨pathInstance N, ?_, ?_, ?_⟩
  · exact (assembleT_admits _ _ _ _).2 (pathInstance_ok axes_static rfl N)
  · change N ≤ graphDiameter (SimpleGraph.pathGraph (N + 2))
    have := pathGraph_diam_ge N
    unfold graphDiameter
    omega
  · by_cases hTB : model_static.timeBounded u (pathInstance N)
    · exact Or.inr (path_time_ge axes_static _ N hTB)
    · exact Or.inl hTB

/-! ## Non-vacuity: every agent walks towards the source agent

The hypothesis of the row asks for a program that solves **every** admitted instance, of every
team `k ≥ 2`; the two-agent program of row 1 (`uniformOf meetAlg`) only solves the team two.
`walkProgram` is [Das2026Broadcast], Observation 3.1, for every team: the source agent `0`
stays, every other agent steps to a neighbour closer to the source agent.  On a static
connected graph every agent reaches the source agent within the diameter, so broadcast holds by
round `D + 1`. -/

/-- The step of `walkProgram`. -/
noncomputable def walkStep (n k : ℕ) (_G : SimpleGraph (Fin n)) (o : Obs n k)
    (_past : List (Obs n k)) (i : Fin k) : Fin n := by
  classical
  exact
    if i.val = 0 then o.pos i
    else if hw : ∃ v, o.snap.Adj (o.pos i) v ∧
        o.snap.dist v (o.pos ⟨0, i.pos⟩) < o.snap.dist (o.pos i) (o.pos ⟨0, i.pos⟩)
      then hw.choose
    else o.pos i

/-- **The program `walkProgram`**: every agent walks towards the source agent. -/
noncomputable def walkProgram : BUniformProgram := ⟨walkStep⟩

/-- `walkProgram` run by a team of `m ≥ 2` agents. -/
@[reducible] noncomputable def walkAlg (m : ℕ) (hm : 2 ≤ m) : BAlgorithm where
  agents := m
  two_le := hm
  step := fun n G o h i => walkStep n m G o h i

theorem walkProgram_run (k : ℕ) :
    walkProgram.runAlgorithm k = walkAlg (max 2 k) (Nat.le_max_left 2 k) := rfl

/-- The source agent of a team of `m ≥ 2`. -/
def srcOf {m : ℕ} (hm : 2 ≤ m) : Fin m := ⟨0, by omega⟩

/-- **The source agent stays.** -/
theorem walk_src_stays {m : ℕ} (hm : 2 ≤ m) {n : ℕ} (G H : SimpleGraph (Fin n))
    (s : BState n (walkAlg m hm).agents) :
    (s.next _ G H).pos (srcOf hm) = s.pos (srcOf hm) := by
  simp [BState.next, walkStep, srcOf]

/-- **Every other agent gets one edge closer to the source agent**, or is on its node. -/
theorem walk_dist_next {m : ℕ} (hm : 2 ≤ m) {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.Connected) (s : BState n (walkAlg m hm).agents) (i : Fin m) :
    G.dist ((s.next _ G G).pos i) (s.pos (srcOf hm)) ≤ G.dist (s.pos i) (s.pos (srcOf hm)) - 1 := by
  classical
  by_cases h0 : i.val = 0
  · have hi : i = srcOf hm := Fin.ext h0
    subst hi
    rw [walk_src_stays]; simp
  · have hsrc : (⟨0, i.pos⟩ : Fin m) = srcOf hm := rfl
    show G.dist (moveTo G (s.pos i) (walkStep n m G ⟨G, s.pos, s.informed⟩ s.hist i)) _ ≤ _
    simp only [walkStep, h0, ite_false, hsrc]
    by_cases heq : s.pos i = s.pos (srcOf hm)
    · have hw : ¬ ∃ v, G.Adj (s.pos i) v ∧
          G.dist v (s.pos (srcOf hm)) < G.dist (s.pos i) (s.pos (srcOf hm)) := by
        rintro ⟨v, -, hv⟩; rw [heq] at hv; simp at hv
      rw [dite_eq_right hw, moveTo_self, heq]
      simp
    · have hw := exists_closer hG heq
      rw [dite_eq_left hw, moveTo_of_adj hw.choose_spec.1]
      have := hw.choose_spec.2
      omega

/-- The source agent stays on its start for the whole run. -/
theorem walk_run_src {m : ℕ} (hm : 2 ≤ m) {n : ℕ} (G : SimpleGraph (Fin n))
    (start : Fin m → Fin n) (adv : BAdversary n m) :
    ∀ r, (run (walkAlg m hm) G start adv r).pos (srcOf hm) = start (srcOf hm)
  | 0 => rfl
  | r + 1 => by rw [run_succ, walk_src_stays]; exact walk_run_src hm G start adv r

/-- The distance to the source agent drops by one per round (static adversary). -/
theorem walk_run_dist {m : ℕ} (hm : 2 ≤ m) {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.Connected) (start : Fin m → Fin n) (adv : BAdversary n m) (hadv : ∀ s, adv s = G)
    (i : Fin m) :
    ∀ r, G.dist ((run (walkAlg m hm) G start adv r).pos i) (start (srcOf hm)) ≤
      G.dist (start i) (start (srcOf hm)) - r
  | 0 => by simp [run, initState]
  | r + 1 => by
    have ih := walk_run_dist hm G hG start adv hadv i r
    have h := walk_dist_next hm G hG (run (walkAlg m hm) G start adv r) i
    rw [walk_run_src] at h
    rw [run_succ, hadv]
    omega

/-- **`walkProgram` broadcasts by round `D + 1`** on a static connected graph. -/
theorem walk_broadcast {m : ℕ} (hm : 2 ≤ m) {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.Connected) (start : Fin m → Fin n) (adv : BAdversary n m) (hadv : ∀ s, adv s = G) :
    Broadcast (run (walkAlg m hm) G start adv (graphDiameter G + 1)) := by
  set s := run (walkAlg m hm) G start adv (graphDiameter G) with hs
  have hrun : run (walkAlg m hm) G start adv (graphDiameter G + 1) = s.next _ G G := by
    rw [run_succ, hadv]
  have hsrc : (s.next _ G G).pos (srcOf hm) = start (srcOf hm) := by
    rw [← hrun]; exact walk_run_src hm G start adv _
  rw [hrun]
  intro i
  right
  refine ⟨srcOf hm, run_informed_zero (walkAlg m hm) G start adv (srcOf hm) rfl _, ?_⟩
  have h := walk_run_dist hm G hG start adv hadv i (graphDiameter G + 1)
  have hD := dist_le_graphDiameter hG (start i) (start (srcOf hm))
  rw [hrun] at h
  have h0 : G.dist ((s.next _ G G).pos i) (start (srcOf hm)) = 0 := by omega
  have hi : (s.next _ G G).pos i = start (srcOf hm) :=
    (SimpleGraph.Reachable.dist_eq_zero_iff (hG.preconnected _ _)).mp h0
  change (s.next _ G G).pos (srcOf hm) = (s.next _ G G).pos i
  rw [hsrc, hi]

/-- **The row is not vacuous**: `walkProgram` solves every admitted instance of the static
variant, of every team. -/
theorem lb_static_nonvacuous :
    ∃ u : model_static.Algo, ∀ w, model_static.admits u w → model_static.Solves u w := by
  refine ⟨walkProgram, fun w hw => ?_⟩
  have hi : InstanceOk axes_static w := (assembleT_admits _ _ _ w).1 hw
  have ht : max 2 w.team = w.team := Nat.max_eq_right hi.2.2.1
  change BSolves axes_static (walkProgram.runAlgorithm w.team) w
  rw [walkProgram_run]
  exact ⟨hi, ht, fun adv hadv => ⟨_, walk_broadcast _ w.G hi.1 _ adv
    (fun s => (hadv s).2.2 rfl)⟩⟩

end MobilityMatters.Survey.BroadcastAgents.DiameterLower
