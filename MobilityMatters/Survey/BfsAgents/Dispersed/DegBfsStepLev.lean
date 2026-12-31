module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import MobilityMatters.Survey.BfsAgents.Shared.DslPred
public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsCoreDefs
public import MobilityMatters.Survey.BfsAgents.Shared.DslInfMem

@[expose] public section

/-!
# bfs-agents / dispersed: one phase, levels (subtask of hub task 3046)

Proves `DbStepLev` (DegBfsCoreDefs.lean) from the shape of the run `DbShape`. Phase `k`
(rounds `k λ .. (k+1) λ`): a level, once set, never changes (with its parent port); a level is
set only by discovery at an odd exploration offset `2p+1 < 2 dg`, from a visitor that left its
home at offset `2p` with level `k` (`lev = k + 1`), hence a neighbour at distance `k`; so during
the phase the agents at distance `≤ k` keep their levels, those at distance `≥ k+2` have none,
and those at distance `k+1` have none or level `k+1` with a parent port to distance `k`
(`dsl_inv`). Liveness: a node at distance `k+1` has a neighbour at distance `k` that reaches it
by some port `p < degree ≤ dg` at offset `2p` (nobody is stopped in the phase, since the stop
needs `k ≥ 2e+2`), so it is discovered at offset `2p+1`.

| source | Lean name | status |
|---|---|---|
| one step: level, parent, stop and departures of `dbStep` | `dsl_lev`, `dsl_par`, `dsl_stop`, `dsl_go` | PROVED |
| one round of the run | `dsl_run` | PROVED |
| [Chand2025Trees] §5 after [8], one phase, levels | `db_stepLev` | PROVED (from `DbShape`) |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- If the infimum of a multiset in `WithTop ℕ` equals the finite value `k`, then `k` is a member of the multiset (the infimum of a nonempty multiset of this order is attained; an empty multiset has infimum `⊤ ≠ k`). -/
theorem dsl_inf_mem (s : Multiset (WithTop ℕ)) (k : ℕ) (h : s.inf = (k : WithTop ℕ)) :
    (k : WithTop ℕ) ∈ s :=
  Shared.withTop_inf_mem s k h

/-- The least arrival port is one of the arrival ports. -/
theorem dsl_first_mem (obs : Multiset (ℕ × ℕ)) (h : dbExplorers obs ≠ 0) :
    dbFirstPort obs ∈ dbExplorers obs := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h
  have hle : ((dbExplorers obs).map fun c : ℕ => (c : WithTop ℕ)).inf ≤ (a : WithTop ℕ) :=
    Multiset.inf_le (Multiset.mem_map_of_mem _ ha)
  have hne : ((dbExplorers obs).map fun c : ℕ => (c : WithTop ℕ)).inf ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hle
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
  have hmem := dsl_inf_mem _ k hk.symm
  obtain ⟨b, hb, hbk⟩ := Multiset.mem_map.mp hmem
  have e : dbFirstPort obs = k := by
    unfold dbFirstPort; rw [← hk]; rfl
  have hbk' : b = k := WithTop.coe_inj.mp hbk
  rw [e, ← hbk']
  exact hb

/-- Membership in the explorer ports seen by agent `i`: `x` is in `dbExplorers (absObs w c i)` iff some other agent `b ≠ i` is at the same node as `i`, is away (`away ≠ 0`) with a nonzero level, and its arrival port is `away - 1 = x`. -/
theorem dsl_mem_expl (w : GraphAgentInstance) (c : Fin w.team → Fin w.n × ℕ) (i : Fin w.team)
    (x : ℕ) :
    x ∈ dbExplorers (absObs w c i) ↔ ∃ b, b ≠ i ∧ (c b).1 = (c i).1 ∧
      (dbView (c b).2).away ≠ 0 ∧ (dbView (c b).2).lev ≠ 0 ∧ (dbView (c b).2).away - 1 = x := by
  unfold dbExplorers absObs
  rw [Multiset.mem_filterMap]
  constructor
  · rintro ⟨p, hp, hpx⟩
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hp
    simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    by_cases hc : (dbView (c b).2).away ≠ 0 ∧ (dbView (c b).2).lev ≠ 0
    · rw [if_pos hc] at hpx
      exact ⟨b, hb.1, hb.2, hc.1, hc.2, Option.some.inj hpx⟩
    · rw [if_neg hc] at hpx
      exact absurd hpx (by simp)
  · rintro ⟨b, hb, hpos, h1, h2, rfl⟩
    refine ⟨(w.labels b, (c b).2), Multiset.mem_map.mpr ⟨b, ?_, rfl⟩, ?_⟩
    · simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hb, hpos⟩
    · simp only
      rw [if_pos ⟨h1, h2⟩]

/-- The level after `dbRead` at exploration offset `j` of phase `ph`: it becomes `ph + 2` exactly when the agent is home (`away = 0`), `j` is odd and `< 2 * dg`, it has no level yet, and some explorer is seen; otherwise it is unchanged. -/
theorem dsl_read_lev (dg j ph : ℕ) (s : DbState) (obs : Multiset (ℕ × ℕ)) :
    (dbRead dg j ph s obs).lev =
      if s.away = 0 ∧ j % 2 = 1 ∧ j < 2 * dg ∧ s.lev = 0 ∧ dbExplorers obs ≠ 0
      then ph + 2 else s.lev := by
  unfold dbRead
  split_ifs <;> simp_all

/-- The parent port after `dbRead` at offset `j` of phase `ph`: it becomes `dbFirstPort obs` under the same discovery condition as in `dsl_read_lev` (home, odd `j < 2 * dg`, no level, an explorer seen); otherwise it is unchanged. -/
theorem dsl_read_par (dg j ph : ℕ) (s : DbState) (obs : Multiset (ℕ × ℕ)) :
    (dbRead dg j ph s obs).par =
      if s.away = 0 ∧ j % 2 = 1 ∧ j < 2 * dg ∧ s.lev = 0 ∧ dbExplorers obs ≠ 0
      then dbFirstPort obs else s.par := by
  unfold dbRead
  split_ifs <;> simp_all

/-- For an exploration offset `j < 2 * dg`, `dbRead` leaves the stop flag unchanged. -/
theorem dsl_read_stop (dg j ph : ℕ) (s : DbState) (obs : Multiset (ℕ × ℕ)) (hj : j < 2 * dg) :
    (dbRead dg j ph s obs).stop = s.stop := by
  unfold dbRead
  split_ifs <;> first | rfl | omega

/-- A step that is not frozen and not a stopped agent at home: level and parent are those of
the reading, the stop flag that of the reading or the root's decision. -/
theorem dsl_core (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h1 : ¬ dbCut (dbView r).info ≤ (dbView r).clk)
    (h2 : ¬ ((dbView r).stop = true ∧ (dbView r).away = 0)) :
    (dbView (dbStep d arr l r obs).1).lev =
        (dbRead (dbDeg (dbView r).info) ((dbView r).clk % dbPer (dbView r).info)
          ((dbView r).clk / dbPer (dbView r).info) (dbView r) obs).lev ∧
      (dbView (dbStep d arr l r obs).1).par =
        (dbRead (dbDeg (dbView r).info) ((dbView r).clk % dbPer (dbView r).info)
          ((dbView r).clk / dbPer (dbView r).info) (dbView r) obs).par ∧
      ((dbView r).clk % dbPer (dbView r).info ≠ dbPer (dbView r).info - 1 →
        (dbView (dbStep d arr l r obs).1).stop =
          (dbRead (dbDeg (dbView r).info) ((dbView r).clk % dbPer (dbView r).info)
            ((dbView r).clk / dbPer (dbView r).info) (dbView r) obs).stop) := by
  unfold dbStep
  dsimp only
  rw [if_neg h1, if_neg h2]
  split_ifs <;> (try split) <;> (try split_ifs) <;> simp_all [dbView_dbCode]

/-- Level after one `dbStep`, assuming the agent is not frozen (`¬ dbCut ≤ clk`): the level becomes `clk / per + 2` exactly when the agent is not stopped, is home, has odd offset `clk % per < 2 * deg`, has no level yet and sees an explorer; otherwise it is unchanged. A stopped agent at home keeps its level. -/
theorem dsl_lev (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h1 : ¬ dbCut (dbView r).info ≤ (dbView r).clk) :
    (dbView (dbStep d arr l r obs).1).lev =
      if (dbView r).stop = false ∧ (dbView r).away = 0 ∧
          (dbView r).clk % dbPer (dbView r).info % 2 = 1 ∧
          (dbView r).clk % dbPer (dbView r).info < 2 * dbDeg (dbView r).info ∧
          (dbView r).lev = 0 ∧ dbExplorers obs ≠ 0
      then (dbView r).clk / dbPer (dbView r).info + 2 else (dbView r).lev := by
  by_cases h2 : (dbView r).stop = true ∧ (dbView r).away = 0
  · unfold dbStep
    dsimp only
    rw [if_neg h1, if_pos h2, dbView_dbCode]
    simp [h2.1]
  · rw [(dsl_core d arr l r obs h1 h2).1, dsl_read_lev]
    by_cases ha : (dbView r).away = 0
    · have hs : (dbView r).stop = false := by simpa [ha] using h2
      simp [hs, ha]
    · simp [ha]

/-- Parent port after one `dbStep`, assuming the agent is not frozen (`¬ dbCut ≤ clk`): it becomes `dbFirstPort obs` under the same discovery condition as in `dsl_lev` (not stopped, home, odd offset `< 2 * deg`, no level, an explorer seen); otherwise it is unchanged. -/
theorem dsl_par (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h1 : ¬ dbCut (dbView r).info ≤ (dbView r).clk) :
    (dbView (dbStep d arr l r obs).1).par =
      if (dbView r).stop = false ∧ (dbView r).away = 0 ∧
          (dbView r).clk % dbPer (dbView r).info % 2 = 1 ∧
          (dbView r).clk % dbPer (dbView r).info < 2 * dbDeg (dbView r).info ∧
          (dbView r).lev = 0 ∧ dbExplorers obs ≠ 0
      then dbFirstPort obs else (dbView r).par := by
  by_cases h2 : (dbView r).stop = true ∧ (dbView r).away = 0
  · unfold dbStep
    dsimp only
    rw [if_neg h1, if_pos h2, dbView_dbCode]
    simp [h2.1]
  · rw [(dsl_core d arr l r obs h1 h2).2.1, dsl_read_par]
    by_cases ha : (dbView r).away = 0
    · have hs : (dbView r).stop = false := by simpa [ha] using h2
      simp [hs, ha]
    · simp [ha]

/-- Stop flag after one `dbStep`, assuming the agent is not frozen and its offset `clk % per` is `< 2 * deg` (an exploration offset): the flag is unchanged. -/
theorem dsl_stop (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h1 : ¬ dbCut (dbView r).info ≤ (dbView r).clk)
    (hj : (dbView r).clk % dbPer (dbView r).info < 2 * dbDeg (dbView r).info) :
    (dbView (dbStep d arr l r obs).1).stop = (dbView r).stop := by
  by_cases h2 : (dbView r).stop = true ∧ (dbView r).away = 0
  · unfold dbStep
    dsimp only
    rw [if_neg h1, if_pos h2, dbView_dbCode]
  · have hP : (dbView r).clk % dbPer (dbView r).info ≠ dbPer (dbView r).info - 1 := by
      unfold dbPer at hj ⊢; omega
    rw [(dsl_core d arr l r obs h1 h2).2.2 hP, dsl_read_stop _ _ _ _ _ hj]

/-- The departure decision `dbGo` applied to the reading `dbRead dg j ph s obs`, for a home agent (`s.away = 0`) at exploration offset `j < 2 * dg`: it is `some (j / 2)` when `j` is even, `s.lev = ph + 1` and `j / 2 < d`, and `none` otherwise. -/
theorem dsl_go_read (d dg j ph : ℕ) (s : DbState) (obs : Multiset (ℕ × ℕ)) (hj : j < 2 * dg)
    (hA : s.away = 0) :
    dbGo d dg j ph (dbRead dg j ph s obs) =
      if j % 2 = 0 ∧ s.lev = ph + 1 ∧ j / 2 < d then some (j / 2) else none := by
  unfold dbGo dbRead
  split_ifs <;> simp_all

/-- Departures at an exploration offset. -/
theorem dsl_go (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h1 : ¬ dbCut (dbView r).info ≤ (dbView r).clk) (hA : (dbView r).away = 0)
    (hj : (dbView r).clk % dbPer (dbView r).info < 2 * dbDeg (dbView r).info) :
    (dbStep d arr l r obs).2 =
        (if (dbView r).stop = false ∧ (dbView r).clk % dbPer (dbView r).info % 2 = 0 ∧
            (dbView r).lev = (dbView r).clk / dbPer (dbView r).info + 1 ∧
            (dbView r).clk % dbPer (dbView r).info / 2 < d ∧
            (dbView r).clk + 2 ≤ dbCut (dbView r).info
          then some ((dbView r).clk % dbPer (dbView r).info / 2) else none) ∧
      (dbView (dbStep d arr l r obs).1).away =
        (if (dbView r).stop = false ∧ (dbView r).clk % dbPer (dbView r).info % 2 = 0 ∧
            (dbView r).lev = (dbView r).clk / dbPer (dbView r).info + 1 ∧
            (dbView r).clk % dbPer (dbView r).info / 2 < d ∧
            (dbView r).clk + 2 ≤ dbCut (dbView r).info
          then arr ((dbView r).clk % dbPer (dbView r).info / 2) + 1 else 0) := by
  by_cases hst : (dbView r).stop = true
  · unfold dbStep
    dsimp only
    rw [if_neg h1, if_pos ⟨hst, hA⟩, dbView_dbCode]
    simp [hst, hA]
  · have hst' : (dbView r).stop = false := by simpa using hst
    have hP : (dbView r).clk % dbPer (dbView r).info ≠ dbPer (dbView r).info - 1 := by
      unfold dbPer at hj ⊢; omega
    unfold dbStep
    dsimp only
    rw [if_neg h1, if_neg (fun h => hst h.1), if_neg (fun h => h hA), if_neg hP,
      dsl_go_read _ _ _ _ _ _ hj hA]
    by_cases hc : (dbView r).clk % dbPer (dbView r).info % 2 = 0 ∧
        (dbView r).lev = (dbView r).clk / dbPer (dbView r).info + 1 ∧
        (dbView r).clk % dbPer (dbView r).info / 2 < d
    · rw [if_pos hc]
      dsimp only
      by_cases hR : (dbView r).clk + 2 ≤ dbCut (dbView r).info
      · rw [if_pos hR, dbView_dbCode, if_pos ⟨hst', hc.1, hc.2.1, hc.2.2, hR⟩,
          if_pos ⟨hst', hc.1, hc.2.1, hc.2.2, hR⟩]
        exact ⟨rfl, rfl⟩
      · rw [if_neg hR, dbView_dbCode, if_neg (fun h => hR h.2.2.2.2),
          if_neg (fun h => hR h.2.2.2.2)]
        refine ⟨rfl, ?_⟩
        show (dbRead _ _ _ (dbView r) obs).away = 0
        unfold dbRead; split_ifs <;> exact hA
    · rw [if_neg hc]
      dsimp only
      rw [dbView_dbCode, if_neg (fun h => hc ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩),
        if_neg (fun h => hc ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩)]
      refine ⟨rfl, ?_⟩
      show (dbRead _ _ _ (dbView r) obs).away = 0
      unfold dbRead; split_ifs <;> exact hA

/-- **One round of the run** at a round `t < R`: level, parent, stop flag and departures. -/
theorem dsl_run (hS : DbShape) {w : GraphAgentInstance} (hw : Admitted w)
    {info : Fin w.team → LeaderInfo} (hpost : LeaderPost w info) (t : ℕ) (a : Fin w.team)
    {dg : ℕ} (hdg : (info a).deg = dg) (ht : t < dbR (info a)) :
    ((dbSt w info (t + 1) a).lev =
      if (dbSt w info t a).stop = false ∧ (dbSt w info t a).away = 0 ∧
          t % (2 * dg + 4) % 2 = 1 ∧ t % (2 * dg + 4) < 2 * dg ∧ (dbSt w info t a).lev = 0 ∧
          dbExplorers (absObs w (dbRun w info t) a) ≠ 0
      then t / (2 * dg + 4) + 2 else (dbSt w info t a).lev) ∧
    ((dbSt w info (t + 1) a).par =
      if (dbSt w info t a).stop = false ∧ (dbSt w info t a).away = 0 ∧
          t % (2 * dg + 4) % 2 = 1 ∧ t % (2 * dg + 4) < 2 * dg ∧ (dbSt w info t a).lev = 0 ∧
          dbExplorers (absObs w (dbRun w info t) a) ≠ 0
      then dbFirstPort (absObs w (dbRun w info t) a) else (dbSt w info t a).par) ∧
    (t % (2 * dg + 4) < 2 * dg → (dbSt w info (t + 1) a).stop = (dbSt w info t a).stop) ∧
    ((dbSt w info t a).away = 0 → t % (2 * dg + 4) < 2 * dg →
      ((dbSt w info (t + 1) a).away ≠ 0 ↔
        ((dbSt w info t a).stop = false ∧ t % (2 * dg + 4) % 2 = 0 ∧
          (dbSt w info t a).lev = t / (2 * dg + 4) + 1 ∧
          t % (2 * dg + 4) / 2 < w.G.degree (w.start a) ∧ t + 2 ≤ dbR (info a))) ∧
      ((dbSt w info t a).stop = false → t % (2 * dg + 4) % 2 = 0 →
          (dbSt w info t a).lev = t / (2 * dg + 4) + 1 →
          t % (2 * dg + 4) / 2 < w.G.degree (w.start a) → t + 2 ≤ dbR (info a) →
        ∃ h : t % (2 * dg + 4) / 2 < w.D,
          (dbRun w info (t + 1) a).1 = w.G.nbr (w.start a) ⟨_, h⟩)) := by
  obtain ⟨hinfo, hclk, -, hdisj⟩ := hS w hw info hpost t a
  simp only [dbSt] at hinfo hclk hdisj ⊢
  have hclkt : (dbView (dbRun w info t a).2).clk = t := by
    rw [hclk]; exact Nat.min_eq_left ht.le
  have hP : dbPer (dbView (dbRun w info t a).2).info = 2 * dg + 4 := by
    rw [hinfo, dbPer_encInfo]; simp [dbLam, hdg]
  have hC : dbCut (dbView (dbRun w info t a).2).info = dbR (info a) := by
    rw [hinfo, dbCut_encInfo]
  have hD : dbDeg (dbView (dbRun w info t a).2).info = dg := by
    rw [hinfo, dbDeg_encInfo, hdg]
  have hnf : ¬ dbCut (dbView (dbRun w info t a).2).info ≤ (dbView (dbRun w info t a).2).clk := by
    rw [hC, hclkt]; omega
  set arr : ℕ → ℕ := fun q => if h : q < w.D then
    (w.G.rev (dbRun w info t a).1 ⟨q, h⟩).val else 0 with harr
  have hst : (dbRun w info (t + 1) a).2 = (dbStep (w.G.degree (dbRun w info t a).1) arr
      (w.labels a) (dbRun w info t a).2 (absObs w (dbRun w info t) a)).1 := rfl
  have hpos : (dbRun w info (t + 1) a).1 =
      (match (dbStep (w.G.degree (dbRun w info t a).1) arr
        (w.labels a) (dbRun w info t a).2 (absObs w (dbRun w info t) a)).2 with
      | some q => if h : q < w.D ∧ q < w.G.degree (dbRun w info t a).1 then
          w.G.nbr (dbRun w info t a).1 ⟨q, h.1⟩ else (dbRun w info t a).1
      | none => (dbRun w info t a).1) := rfl
  have hlev := dsl_lev (w.G.degree (dbRun w info t a).1) arr (w.labels a) (dbRun w info t a).2
    (absObs w (dbRun w info t) a) hnf
  have hpar := dsl_par (w.G.degree (dbRun w info t a).1) arr (w.labels a) (dbRun w info t a).2
    (absObs w (dbRun w info t) a) hnf
  rw [hP, hD, hclkt] at hlev hpar
  rw [hst]
  refine ⟨hlev, hpar, ?_, ?_⟩
  · intro hj
    apply dsl_stop _ _ _ _ _ hnf
    rw [hP, hD, hclkt]; exact hj
  · intro hA hj
    have hj' : (dbView (dbRun w info t a).2).clk % dbPer (dbView (dbRun w info t a).2).info <
        2 * dbDeg (dbView (dbRun w info t a).2).info := by
      rw [hP, hD, hclkt]; exact hj
    have hv : (dbRun w info t a).1 = w.start a := by
      rcases hdisj with h | ⟨_, _, q, hq, ha, _, _⟩
      · exact h.2
      · exact absurd (hA.symm.trans ha) (Nat.succ_ne_zero q).symm
    obtain ⟨hgo, haw⟩ := dsl_go (w.G.degree (dbRun w info t a).1) arr (w.labels a)
      (dbRun w info t a).2 (absObs w (dbRun w info t) a) hnf hA hj'
    rw [hP, hclkt, hC] at hgo haw
    refine ⟨?_, ?_⟩
    · rw [haw, hv]
      split_ifs with hc
      · exact ⟨fun _ => hc, fun _ => Nat.succ_ne_zero _⟩
      · exact ⟨fun h => absurd rfl h, fun h => absurd h hc⟩
    · intro h1 h2 h3 h4 h5
      have hcd : t % (2 * dg + 4) / 2 < w.D := lt_of_lt_of_le h4 (w.G.degree_le _)
      have h4' : t % (2 * dg + 4) / 2 < w.G.degree (dbRun w info t a).1 := by rw [hv]; exact h4
      refine ⟨hcd, ?_⟩
      rw [hpos, hgo, if_pos ⟨h1, h2, h3, h4', h5⟩]
      dsimp only
      rw [dif_pos ⟨hcd, h4'⟩]
      simp only [hv]

/-- A node at distance `k + 1` has a neighbour at distance `k`. -/
theorem dsl_pred {V : Type} {G : SimpleGraph V} (hc : G.Connected) (r u : V) (k : ℕ)
    (h : G.dist r u = k + 1) : ∃ v, G.Adj v u ∧ G.dist r v = k := by
  exact MobilityMatters.Survey.BfsAgents.Shared.dist_pred hc r u k h

/-- **One phase, levels**: exploration of phase `k` gives the levels and parent ports at the
boundary `(k+1) λ`. -/
theorem db_stepLev (hS : DbShape) : DbStepLev := by
  intro w hw info hpost i₀ hlead k hk hInv
  obtain ⟨⟨-, -, -, -, hinj, hc, -⟩, hteam⟩ := id hw
  obtain ⟨-, hsize, hedg, ⟨dg, hdg, hdeg, -, -⟩, -⟩ := id hpost
  have hsurj : ∀ v : Fin w.n, ∃ a, w.start a = v :=
    ((Fintype.bijective_iff_injective_and_card w.start).mpr ⟨hinj, by simp [hteam]⟩).2
  have hLam : ∀ a, dbLam (info a) = 2 * dg + 4 := fun a => by simp [dbLam, hdg a]
  have hRa : ∀ a, dbR (info a) = dbR (info i₀) := fun a => by simp [dbR, hsize, hedg]
  obtain ⟨hLev, -, hStop⟩ := hInv
  simp only [DbLevAt, DbStopAt, dbEcc, hLam] at hLev hStop
  rw [hLam] at hk
  generalize dbR (info i₀) = R at hk hRa hStop
  set L := 2 * dg + 4 with hL
  have hmod : ∀ j, j < L → (k * L + j) % L = j := fun j hj => by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt hj
  have hdiv : ∀ j, j < L → (k * L + j) / L = k := fun j hj => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  have hRt : ∀ j, j < L → ∀ a, k * L + j < dbR (info a) := fun j hj a => by
    rw [hRa]; have : (k + 1) * L = k * L + L := by ring
    omega
  have run := fun j (hj : j < L) (a : Fin w.team) =>
    dsl_run hS hw hpost (k * L + j) a (hdg a) (hRt j hj a)
  -- at an even offset every agent is home
  have hhome : ∀ j, j < L → j % 2 = 0 → ∀ a, (dbSt w info (k * L + j) a).away = 0 := by
    intro j hj he a
    by_contra hne
    obtain ⟨-, -, -, hd⟩ := hS w hw info hpost (k * L + j) a
    rcases hd with h | ⟨h, -⟩
    · exact hne h.1
    · rw [hLam, hmod j hj] at h; omega
  -- the agents away at an odd exploration offset left with level `k`
  have haw : ∀ j, j + 1 < 2 * dg → j % 2 = 0 → ∀ a,
      (dbSt w info (k * L + j + 1) a).away ≠ 0 →
      (dbSt w info (k * L + j) a).stop = false ∧ (dbSt w info (k * L + j) a).lev = k + 1 ∧
        (dbSt w info (k * L + j + 1) a).lev = k + 1 := by
    intro j hj he a hne
    obtain ⟨hl, -, -, hgo⟩ := run j (by omega) a
    rw [hmod j (by omega), hdiv j (by omega)] at hl hgo
    obtain ⟨hs, -, hlv, -, -⟩ := ((hgo (hhome j (by omega) he a) (by omega)).1).1 hne
    refine ⟨hs, hlv, ?_⟩
    rw [hl, if_neg (by omega), hlv]
  -- a level once set stays set
  have hmono : ∀ j, j < L → ∀ a, (dbSt w info (k * L + j) a).lev ≠ 0 →
      (dbSt w info (k * L + j + 1) a).lev ≠ 0 := by
    intro j hj a h
    rw [(run j hj a).1]
    split_ifs
    · omega
    · exact h
  -- the invariant during the phase
  have hinv : ∀ j, j ≤ L → ∀ a,
      (dbDist w i₀ a ≤ k →
        (dbSt w info (k * L + j) a).lev = dbDist w i₀ a + 1 ∧
        (dbSt w info (k * L + j) a).par = (dbSt w info (k * L) a).par) ∧
      (k + 2 ≤ dbDist w i₀ a → (dbSt w info (k * L + j) a).lev = 0) ∧
      (dbDist w i₀ a = k + 1 → (dbSt w info (k * L + j) a).lev = 0 ∨
        ((dbSt w info (k * L + j) a).lev = k + 2 ∧
          ∃ hp : (dbSt w info (k * L + j) a).par < w.D,
            (dbSt w info (k * L + j) a).par < w.G.degree (w.start a) ∧
            w.H.dist (w.start i₀) (w.G.nbr (w.start a) ⟨_, hp⟩) + 1 =
              dbDist w i₀ a)) := by
    intro j
    induction j with
    | zero =>
      intro _ a
      rw [Nat.add_zero]
      obtain ⟨h1, -⟩ := hLev a
      refine ⟨fun hd => ⟨by rw [h1, if_pos hd], rfl⟩, fun hd => by rw [h1, if_neg (by omega)],
        fun hd => Or.inl (by rw [h1, if_neg (by omega)])⟩
    | succ j ih =>
      intro hj a
      have IH := ih (by omega)
      obtain ⟨hl, hp, -, -⟩ := run j (by omega) a
      rw [hmod j (by omega), hdiv j (by omega)] at hl
      rw [hmod j (by omega)] at hp
      rw [show k * L + (j + 1) = k * L + j + 1 by omega, hl, hp]
      by_cases hCd : (dbSt w info (k * L + j) a).stop = false ∧
          (dbSt w info (k * L + j) a).away = 0 ∧ j % 2 = 1 ∧ j < 2 * dg ∧
          (dbSt w info (k * L + j) a).lev = 0 ∧
          dbExplorers (absObs w (dbRun w info (k * L + j)) a) ≠ 0
      · rw [if_pos hCd, if_pos hCd]
        obtain ⟨-, hA, hodd, hlt, hlev0, hex⟩ := hCd
        obtain ⟨b, hba, hpb, hawb, hlevb, hfp⟩ :=
          (dsl_mem_expl w _ a _).1 (dsl_first_mem _ hex)
        -- `b` left at offset `j - 1` with level `k`
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have hab := haw j' (by omega) (by omega) b
        simp only [dbSt] at hab
        rw [show k * L + j' + 1 = k * L + (j' + 1) by omega] at hab
        obtain ⟨-, -, hlb⟩ := hab hawb
        have hdb : dbDist w i₀ b = k := by
          obtain ⟨b1, b2, b3⟩ := IH b
          simp only [dbSt] at b1 b2 b3
          rcases Nat.lt_or_ge (dbDist w i₀ b) (k + 1) with h | h
          · have := (b1 (by omega)).1; omega
          · rcases Nat.lt_or_ge (dbDist w i₀ b) (k + 2) with h' | h'
            · rcases b3 (by omega) with h'' | ⟨h'', -⟩ <;> omega
            · have := b2 h'; omega
        obtain ⟨-, -, -, hdb'⟩ := hS w hw info hpost (k * L + (j' + 1)) b
        obtain ⟨-, -, -, hda⟩ := hS w hw info hpost (k * L + (j' + 1)) a
        have hposa : (dbRun w info (k * L + (j' + 1)) a).1 = w.start a := by
          rcases hda with h | ⟨_, _, q, hq, ha, _, _⟩
          · exact h.2
          · exact absurd (hA.symm.trans ha) (Nat.succ_ne_zero q).symm
        rcases hdb' with h | ⟨-, -, q, hq, hqa, hqd, hnb⟩
        · exact absurd h.1 hawb
        · simp only [dbSt] at hqa
          rw [hpb, hposa] at hqd hnb
          rw [hqa, Nat.add_sub_cancel] at hfp
          have hadj : w.H.Adj (w.start a) (w.start b) := (w.compat _ _).2 ⟨⟨q, hq⟩, hqd, hnb⟩
          have hda1 : dbDist w i₀ a = k + 1 := by
            have t1 : dbDist w i₀ a ≤
                dbDist w i₀ b + w.H.dist (w.start b) (w.start a) :=
              hc.dist_triangle (u := w.start i₀) (v := w.start b) (w := w.start a)
            rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm] at t1
            have t2 := (IH a).1
            by_contra hne
            have : dbDist w i₀ a ≤ k := by omega
            have := (t2 this).1; omega
          refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ => Or.inr ⟨rfl, ?_⟩⟩
          rw [← hfp]
          exact ⟨hq, hqd, by rw [hnb]; show dbDist w i₀ b + 1 = dbDist w i₀ a; rw [hdb, hda1]⟩
      · rw [if_neg hCd, if_neg hCd]
        exact IH a
  -- liveness: the nodes at distance `k + 1` are discovered
  have hlive : ∀ a, dbDist w i₀ a = k + 1 →
      (dbSt w info (k * L + L) a).lev ≠ 0 := by
    intro a hda
    obtain ⟨v, hadj, hdv⟩ := dsl_pred hc (w.start i₀) (w.start a) k hda
    obtain ⟨b, rfl⟩ := hsurj v
    have hdvb : dbDist w i₀ b = k := hdv
    obtain ⟨p, hpd, hpn⟩ := (w.compat _ _).1 hadj
    have hpdg : p.val < dg := lt_of_lt_of_le hpd (hdeg _)
    -- nobody is stopped during the exploration
    have he : k + 1 ≤ Finset.univ.sup fun i => dbDist w i₀ i := by
      rw [← hda]; exact Finset.le_sup (f := fun i => dbDist w i₀ i)
        (Finset.mem_univ a)
    have hns : ∀ j, j ≤ 2 * dg → ∀ c, (dbSt w info (k * L + j) c).stop = false := by
      intro j
      induction j with
      | zero =>
        intro _ c
        rw [Nat.add_zero, hStop c]
        simp only [decide_eq_false_iff_not, not_and]
        intro _; omega
      | succ j ih =>
        intro hj c
        obtain ⟨-, -, hs, -⟩ := run j (by omega) c
        rw [hmod j (by omega)] at hs
        rw [show k * L + (j + 1) = k * L + j + 1 by omega, hs (by omega)]
        exact ih (by omega) c
    have hb := (hinv (2 * p.val) (by omega) b).1 (by omega)
    obtain ⟨-, -, -, hgo⟩ := run (2 * p.val) (by omega) b
    rw [hmod _ (by omega), hdiv _ (by omega)] at hgo
    have hA0 := hhome (2 * p.val) (by omega) (by omega) b
    obtain ⟨hgo1, hgo2⟩ := hgo hA0 (by omega)
    have hcond : (dbSt w info (k * L + 2 * p.val) b).stop = false ∧ 2 * p.val % 2 = 0 ∧
        (dbSt w info (k * L + 2 * p.val) b).lev = k + 1 ∧
        2 * p.val / 2 < w.G.degree (w.start b) ∧ k * L + 2 * p.val + 2 ≤ dbR (info b) := by
      refine ⟨hns _ (by omega) b, by omega, by rw [hb.1, hdvb], by omega, ?_⟩
      rw [hRa]; have : (k + 1) * L = k * L + L := by ring
      omega
    have hawb1 := hgo1.2 hcond
    obtain ⟨hcd, hposb⟩ := hgo2 hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2
    have hfin : (⟨2 * p.val / 2, hcd⟩ : Fin w.D) = p := Fin.ext (by simp)
    rw [hfin, hpn] at hposb
    have hlevb1 := (haw (2 * p.val) (by omega) (by omega) b hawb1).2.2
    -- `a` at offset `2p + 1`
    have hstep : (dbSt w info (k * L + (2 * p.val + 1)) a).lev ≠ 0 ∨
        (dbSt w info (k * L + (2 * p.val + 2)) a).lev ≠ 0 := by
      by_cases h0 : (dbSt w info (k * L + (2 * p.val + 1)) a).lev = 0
      · right
        have hAa : (dbSt w info (k * L + (2 * p.val + 1)) a).away = 0 := by
          by_contra hne
          rw [show k * L + (2 * p.val + 1) = k * L + 2 * p.val + 1 by omega] at hne h0
          have := (haw (2 * p.val) (by omega) (by omega) a hne).2.2
          omega
        obtain ⟨-, -, -, hda'⟩ := hS w hw info hpost (k * L + (2 * p.val + 1)) a
        have hposa : (dbRun w info (k * L + (2 * p.val + 1)) a).1 = w.start a := by
          rcases hda' with h | ⟨_, _, q, hq, ha, _, _⟩
          · exact h.2
          · exact absurd (hAa.symm.trans ha) (Nat.succ_ne_zero q).symm
        have hex : dbExplorers (absObs w (dbRun w info (k * L + (2 * p.val + 1))) a) ≠ 0 := by
          intro h0
          have hm := (dsl_mem_expl w (dbRun w info (k * L + (2 * p.val + 1))) a
            ((dbSt w info (k * L + (2 * p.val + 1)) b).away - 1)).2 ?_
          · rw [h0] at hm; simp at hm
          refine ⟨b, ?_, ?_, ?_, ?_, rfl⟩
          · rintro rfl; omega
          · rw [hposa, show k * L + (2 * p.val + 1) = k * L + 2 * p.val + 1 by omega, hposb]
          · rw [show k * L + (2 * p.val + 1) = k * L + 2 * p.val + 1 by omega]; exact hawb1
          · rw [show k * L + (2 * p.val + 1) = k * L + 2 * p.val + 1 by omega]
            show (dbSt w info (k * L + 2 * p.val + 1) b).lev ≠ 0
            omega
        obtain ⟨hl, -, -, -⟩ := run (2 * p.val + 1) (by omega) a
        rw [hmod _ (by omega), hdiv _ (by omega)] at hl
        rw [show k * L + (2 * p.val + 2) = k * L + (2 * p.val + 1) + 1 by omega, hl,
          if_pos ⟨hns _ (by omega) a, hAa, by omega, by omega, h0, hex⟩]
        omega
      · left; exact h0
    have hup : ∀ j₀, j₀ ≤ L → (dbSt w info (k * L + j₀) a).lev ≠ 0 →
        ∀ j, j₀ ≤ j → j ≤ L → (dbSt w info (k * L + j) a).lev ≠ 0 := by
      intro j₀ _ h0 j hj hjL
      induction j, hj using Nat.le_induction with
      | base => exact h0
      | succ j hj ih =>
        rw [show k * L + (j + 1) = k * L + j + 1 by omega]
        exact hmono j (by omega) a (ih (by omega))
    rcases hstep with h | h
    · exact hup _ (by omega) h L (by omega) le_rfl
    · exact hup _ (by omega) h L (by omega) le_rfl
  -- the boundary `(k + 1) λ`
  intro i
  rw [hLam i₀, show (k + 1) * (2 * dg + 4) = k * L + L by rw [hL]; ring]
  obtain ⟨i1, i2, i3⟩ := hinv L le_rfl i
  rcases Nat.lt_or_ge (dbDist w i₀ i) (k + 1) with h | h
  · obtain ⟨e1, e2⟩ := i1 (by omega)
    refine ⟨by rw [e1, if_pos (by omega)], fun h1 _ => ?_⟩
    rw [e2]
    exact (hLev i).2 h1 (by omega)
  · rcases Nat.lt_or_ge (dbDist w i₀ i) (k + 2) with h' | h'
    · have hd : dbDist w i₀ i = k + 1 := by omega
      rcases i3 hd with h0 | ⟨hlv, hpp⟩
      · exact absurd h0 (hlive i hd)
      · exact ⟨by rw [hlv, if_pos (by omega)]; omega, fun _ _ => hpp⟩
    · exact ⟨by rw [i2 h', if_neg (by omega)], fun _ h2 => absurd h2 (by omega)⟩

end MobilityMatters.Survey.BfsAgents.DispersedAbs
