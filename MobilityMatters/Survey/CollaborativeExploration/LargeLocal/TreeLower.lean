module

public import MobilityMatters.Survey.CollaborativeExploration.Models.LargeLocal
public import MobilityMatters.Assemble.CollaborativeExplorationTree
public import MobilityMatters.Assemble.GraphAgents.Execution
public import MobilityMatters.Survey.CollaborativeExploration.LargeTeam.BlindAvoidance
public import MobilityMatters.Survey.CollaborativeExploration.LargeTeam.BlindProgress
public import MobilityMatters.Survey.CollaborativeExploration.LargeTeam.BlindAsymptotics

@[expose] public section

/-!
# Collaborative exploration, `large_local`: the large-team tree lower bound ([Dereniowski2015Fast] Thm 4.1 (ii))

Subtask of hub task 404 (`obligation_lb_Dereniowski2015Fast_large_local_0`, pinned at
`treeMeasures axes_large_local`).  [Dereniowski2015Fast] Thm 4.1 (ii) (p.47, proof sketched p.48,
"similarly as in the previous part"): for every increasing `f` with `log f(n) = o(log n)` there are
trees in `T_{n,D}`, `D = Θ(f)`, on which every strategy with local communication and `D n^c` agents
needs `D (1 + 2/c - o(1))` rounds.  The engine's agents are local and see no neighbour identifiers
(GA-nbr-ids), so they are no stronger than the source's local strategies and the bound transfers;
the statement is for real `c ≥ 1` (`0 < c < 1` is not admitted under `team = large`).

| Source | Lean name | Status |
|---|---|---|
| [Dereniowski2015Fast] Thm 4.1 (ii), pp. 47–48 | `largeLocal_largeTeamDepthLower` | PROVED (28 Nov 2026), from the blind-arrival, counting, delay and asymptotics pieces (BlindAvoidance, BlindProgress, BlindAsymptotics). |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LargeLocalTreeLower

open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Assemble.CollaborativeExploration

open MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- The hard instance is admitted by the variant when `n ≤ k`. -/
theorem hardInst_ok (D Δ κ k : ℕ) (hD : 1 ≤ D) (hΔ : 1 ≤ Δ) (hk : 1 ≤ k) (q : ℕ → Fin Δ)
    (hkn : hN D Δ κ ≤ k) :
    parts_large_local.instanceOk axes_large_local (hardInst D Δ κ k hD hΔ hk q) := by
  have hc := (hardInst_isTree D Δ κ k hD hΔ hk q).1
  refine ⟨hk, fun a b hab => Fin.ext hab, fun i => by show i.val < k + 0; have : i.val < k := i.isLt; omega,
    ⟨hk, le_rfl, fun _ => rfl⟩, fun a b => rfl, hc, fun _ => hc,
    fun _ _ _ h => h.symm, hkn, inferInstanceAs (Countable (Fin (hN D Δ κ))), rfl, trivial⟩

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
/-- The canonical (fully synchronous, fault-free) run (as `LargeLocalDepthLower.canon`). -/
noncomputable def canon (u : GraphUniformProgram) (w : GraphAgentInstance) :
    GraphAgentExecution (u.runAlgorithm w.team) w :=
  (graphAgentExecution w (u.runProgram w.team)
    (parts_large_local.initialConf w (u.runProgram w.team) (Nat.max_eq_right w.hteam))).toRelaxed

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose
  MobilityMatters.Schedule in
theorem canon_admitted (u : GraphUniformProgram) (w : GraphAgentInstance) :
    parts_large_local.timing.predicate (canon u w).sched ∧
    (canon u w).conf 0 =
      parts_large_local.initialConf w (u.runProgram w.team) (Nat.max_eq_right w.hteam) ∧
    parts_large_local.execOk axes_large_local w (Nat.max_eq_right w.hteam) (canon u w) ∧
    execDelay (canon u w) = 0 := by
  have hf : IsFSync (canon u w).sched := by intro t; rfl
  refine ⟨hf, rfl, ?_, execDelay_of_FSync _ hf⟩
  refine ⟨MobilityMatters.Common.Execution.noFaults _, ?_, ?_, ?_⟩
  · intro _ t v; rfl
  · intro _; rfl
  · intro h
    exact absurd h (by decide)

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- **The time bridge**: a bounded time covers the canonical run, so some agent is on a node of
the last level in a round `s ≤ time`. -/
theorem lastLevel_visited (alg : model_large_local.Algo) (D Δ κ k : ℕ) (hD : 1 ≤ D)
    (hΔ : 1 ≤ Δ) (hk : 1 ≤ k) (q : ℕ → Fin Δ)
    (hb : model_large_local.timeBounded alg (hardInst D Δ κ k hD hΔ hk q)) :
    ∃ s ≤ model_large_local.time alg (hardInst D Δ κ k hD hΔ hk q), ∃ i,
      hPos parts_large_local alg.1 D Δ κ k hD hΔ hk q s i = 1 + (D - 1) * Δ := by
  obtain ⟨h, t, ht⟩ := hb
  obtain ⟨htim, hconf, hok, hdel⟩ := canon_admitted alg.1 (hardInst D Δ κ k hD hΔ hk q)
  obtain ⟨r, hr, hgoal⟩ := leastTime_spec
    (B := parts_large_local.TimeBound axes_large_local
      (alg.1.runAlgorithm (hardInst D Δ κ k hD hΔ hk q).team) (hardInst D Δ κ k hD hΔ hk q))
    h ⟨t, ht⟩ (canon alg.1 (hardInst D Δ κ k hD hΔ hk q)) htim hconf hok
  rw [hdel, Nat.zero_add] at hr
  have hlt : 1 + (D - 1) * Δ < hN D Δ κ := by
    unfold hN
    have : (D - 1) * Δ + Δ = D * Δ := by
      rw [← Nat.succ_mul]; congr 1; omega
    omega
  obtain ⟨s, hs, a, ha⟩ := hgoal ⟨1 + (D - 1) * Δ, hlt⟩
  exact ⟨s, le_trans hs hr, a, congrArg Fin.val ha⟩


open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamWindow in
/-- Assemble the blind-arrival adversary with the canonical time bridge. -/
theorem largeTeamDepthLower_aux (c : ℝ) (hc : 1 ≤ c) :
    LargeTeamDepthLower model_large_local (treeMeasures axes_large_local (by decide)) 2 c := by
  intro f _ hf hlog
  obtain ⟨N1, hN1⟩ := depthOf_theta f hf
  refine ⟨depthOf f, 2, two_pos, N1, hN1, ?_⟩
  intro ε hε
  let b := ⌊c⌋₊
  have hb : 1 ≤ b := by
    change 1 ≤ ⌊c⌋₊
    simpa using (Nat.floor_le_floor hc)
  have hbc : (b : ℝ) ≤ c := Nat.floor_le (by linarith)
  have hcb : c < (b : ℝ) + 1 := Nat.lt_floor_add_one _
  obtain ⟨N0, hN0⟩ := blind_asymptotics f hf hlog c hc b hb hbc hcb ε hε
  refine ⟨max N0 1, fun n hn alg _ => ?_⟩
  obtain ⟨hΔ2, hMass, hT⟩ := hN0 n (le_of_max_le_left hn)
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hD : 1 ≤ depthOf f n := le_max_left _ _
  have hΔ : 1 ≤ (n - 1) / depthOf f n := le_trans one_le_two hΔ2
  have hsize : hN (depthOf f n) ((n - 1) / depthOf f n) ((n - 1) % depthOf f n) = n := by
    unfold hN
    have := Nat.div_add_mod (n - 1) (depthOf f n)
    omega
  have hkn : n ≤ ⌈(depthOf f n : ℝ) * (n : ℝ) ^ c⌉₊ := by
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ c := by
      have := Real.rpow_le_rpow_of_exponent_le hn1' hc
      rwa [Real.rpow_one] at this
    have hD' : (1 : ℝ) ≤ depthOf f n := by exact_mod_cast hD
    have h2 : (n : ℝ) ^ c ≤ (depthOf f n : ℝ) * (n : ℝ) ^ c :=
      le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) hD'
    have h3 := Nat.le_ceil ((depthOf f n : ℝ) * (n : ℝ) ^ c)
    exact_mod_cast le_trans h1 (le_trans h2 h3)
  have hk : 1 ≤ ⌈(depthOf f n : ℝ) * (n : ℝ) ^ c⌉₊ := le_trans hn1 hkn
  let H : HCtx :=
    ⟨parts_large_local, alg.1, depthOf f n, (n - 1) / depthOf f n,
      (n - 1) % depthOf f n, ⌈(depthOf f n : ℝ) * (n : ℝ) ^ c⌉₊, hD, hΔ, hk⟩
  have hX : H.XOk := fun _ _ _ => rfl
  have hcard : Fintype.card (Fin (H.u.runProgram H.k).agents) = H.k := by
    rw [Fintype.card_fin]
    exact Nat.max_eq_right H.hk
  obtain ⟨q, hq⟩ := exists_avoid_blind_intervals (T := 3 * H.D) (L := b + 1) hΔ
    (fun q j a t => H.BlindFirst q j a t)
    (fun q q' j a t hj hjD hprefix => H.blindFirst_unique hX hj hjD hprefix a)
    (by rw [hcard]; exact hMass)
  refine ⟨hardInst (depthOf f n) ((n - 1) / depthOf f n) ((n - 1) % depthOf f n)
    ⌈(depthOf f n : ℝ) * (n : ℝ) ^ c⌉₊ hD hΔ hk q, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · exact (composeU_admits axes_large_local familyGoal false parts_large_local alg _).2
      (hardInst_ok _ _ _ _ hD hΔ hk q (hsize.symm ▸ hkn))
  · exact hardInst_isTree _ _ _ _ hD hΔ hk q
  · exact hsize
  · exact hardInst_depth _ _ _ _ hD hΔ hk q
  · by_cases bounded : model_large_local.timeBounded alg (hardInst (depthOf f n)
      ((n - 1) / depthOf f n) ((n - 1) % depthOf f n) ⌈(depthOf f n : ℝ) * (n : ℝ) ^ c⌉₊ hD hΔ hk q)
    · right
      obtain ⟨s, hs, i, hi⟩ := lastLevel_visited alg (depthOf f n) ((n - 1) / depthOf f n)
        ((n - 1) % depthOf f n) ⌈(depthOf f n : ℝ) * (n : ℝ) ^ c⌉₊ hD hΔ hk q bounded
      have hlevel : H.lv q s i = H.D := by
        change hLev (depthOf f n) ((n - 1) / depthOf f n)
          (hPos parts_large_local alg.1 _ _ _ _ hD hΔ hk q s i) = depthOf f n
        rw [hi]
        apply hLev_top hΔ hD le_rfl
        have e : (depthOf f n - 1) * ((n - 1) / depthOf f n) + (n - 1) / depthOf f n =
            depthOf f n * ((n - 1) / depthOf f n) := by
          rw [← Nat.succ_mul]
          congr 1
          omega
        omega
      have htime := hT s (by
        by_cases hshort : s ≤ 3 * H.D
        · exact Or.inr (H.delay_of_avoid_blind q hb hq hshort i hlevel)
        · exact Or.inl (Nat.lt_of_not_ge hshort))
      exact le_trans htime (by exact_mod_cast hs)
    · left; exact bounded


/-- [Dereniowski2015Fast] Thm 4.1 (ii) at the variant's model and the family's tree measures, for
every real `c ≥ 1`. -/
theorem largeLocal_largeTeamDepthLower (c : ℝ) (hc : 1 ≤ c) :
    LargeTeamDepthLower model_large_local (treeMeasures axes_large_local (by decide)) 2 c := by
  exact largeTeamDepthLower_aux c hc

end MobilityMatters.Survey.CollaborativeExploration.LargeLocalTreeLower
