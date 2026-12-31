module

public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsCoreDefs
public import MobilityMatters.Survey.BfsAgents.Shared.DbmStepGoCommon
public import MobilityMatters.Survey.BfsAgents.Shared.DbmStepConvCommon
public import MobilityMatters.Survey.BfsAgents.Shared.DupDbmReadLevne
public import MobilityMatters.Survey.BfsAgents.Dispersed.Shared.Helpers21

@[expose] public section

/-!
# bfs-agents / dispersed: one phase, deepest levels (subtask of hub task 3046)

Proves `DbStepMx` (DegBfsCoreDefs.lean) from `DbShape` (a hypothesis, proved in its own piece).
Within phase `k` (rounds `k λ .. (k+1) λ`, all before the cutoff, so every counter equals the
round and every offset is `t mod λ`):
* `mx` changes only by discovery (`mx := k + 1` together with level `k + 2`; by `DbLevAt (k+1)`
  the node is at distance `k + 1 ≤ e`) and by the convergecast maximum over visitors, so
  `mx ≤ e` holds through the phase (`hP1` in the proof);
* nobody is stopped before the last offset (`DbStopAt k` and `k < 2e + 2`), so no reading is
  skipped;
* a node discovered in phase `k` knows itself from the round of its discovery;
* knowledge moves one level up: a node `y` at distance `a + 1` (level of parity opposite to its
  parent's) visits its parent `z` at offset `2dg` or `2dg + 2`, while `z` stays home, and `z`
  takes the maximum at offset `2dg + 1` or `2dg + 3`; so `2d - a ≤ k + 1` follows from
  `2d - (a + 1) ≤ k`. The parent node holds an agent because `start` is a bijection
  (dispersed, `k = n`).

| source | Lean name | status |
|---|---|---|
| the rule, split into reading and the root's decision | `dbmS2`, `dbm_step_eq`, `dbm_step_cases`, `dbStep_frozen` | PROVED |
| reading: levels kept, discovery, convergecast, stop flag | `dbm_read_levne`, `dbm_read_lev0`, `dbm_read_mx`, `dbm_read_conv`, `dbm_read_stop` | PROVED |
| one round: levels kept, discovery, `mx` bound, convergecast, stop flag, departure | `dbm_step_levne`, `dbm_step_lev0`, `dbm_step_mx`, `dbm_step_conv`, `dbm_step_stop`, `dbm_step_go`, `dbm_conv'`, `dbm_go'` | PROVED |
| moves and co-located agents | `dbm_loc_some`, `dbm_loc_none`, `dbm_obs_mem`, `dbm_obs_in`, `dbm_childMax_le`, `dbm_le_childMax` | PROVED |
| [Chand2025Trees] §5 after [8], one phase, deepest levels | `db_stepMx` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The state after reading and the root's decision, before moving. -/
def dbmS2 (s : DbState) (obs : Multiset (ℕ × ℕ)) : DbState :=
  if s.clk % dbPer s.info = dbPer s.info - 1 then
    { dbRead (dbDeg s.info) (s.clk % dbPer s.info) (s.clk / dbPer s.info) s obs with
      stop := (dbRead (dbDeg s.info) (s.clk % dbPer s.info) (s.clk / dbPer s.info) s obs).stop ||
        dbRootStop (dbPer s.info) (dbCut s.info) (s.clk / dbPer s.info)
          (dbRead (dbDeg s.info) (s.clk % dbPer s.info) (s.clk / dbPer s.info) s obs) }
  else dbRead (dbDeg s.info) (s.clk % dbPer s.info) (s.clk / dbPer s.info) s obs

/-- The root's end-of-phase decision in `dbmS2` changes only the `stop` flag: the `lev`, `par` and `mx` fields of `dbmS2 s obs` are those of the reading `dbRead (dbDeg s.info) (s.clk % dbPer s.info) (s.clk / dbPer s.info) s obs`, and away from the last offset `s.clk % dbPer s.info = dbPer s.info - 1` the `stop` flag is that of the reading as well. -/
theorem dbmS2_fields (s : DbState) (obs : Multiset (ℕ × ℕ)) :
    (dbmS2 s obs).lev =
        (dbRead (dbDeg s.info) (s.clk % dbPer s.info) (s.clk / dbPer s.info) s obs).lev ∧
      (dbmS2 s obs).par =
        (dbRead (dbDeg s.info) (s.clk % dbPer s.info) (s.clk / dbPer s.info) s obs).par ∧
      (dbmS2 s obs).mx =
        (dbRead (dbDeg s.info) (s.clk % dbPer s.info) (s.clk / dbPer s.info) s obs).mx ∧
      (s.clk % dbPer s.info ≠ dbPer s.info - 1 → (dbmS2 s obs).stop =
        (dbRead (dbDeg s.info) (s.clk % dbPer s.info) (s.clk / dbPer s.info) s obs).stop) := by
  unfold dbmS2
  split_ifs with h
  · exact ⟨rfl, rfl, rfl, fun h' => absurd h h'⟩
  · exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

/-- The reading and the root's decision do not move the agent: the `away` field of `dbmS2 s obs` is the `away` field of `s`. -/
theorem dbmS2_away (s : DbState) (obs : Multiset (ℕ × ℕ)) : (dbmS2 s obs).away = s.away := by
  unfold dbmS2
  split_ifs <;> (unfold dbRead; split_ifs <;> rfl)

/-- One round of `dbStep d arr l r obs`, when the cutoff `dbCut (dbView r).info` has not been reached (`h1`) and the state is not stopped at home (`h2`), unfolded: a state with `away ≠ 0` returns home, clearing `away` and moving by `away - 1`; a state at home follows `dbGo` on the read state `dbmS2 (dbView r) obs`, departing by port `q` with `away := arr q + 1` only when `clk + 2 ≤ dbCut`, and staying otherwise. The output record is `dbCode` of the updated state with `clk + 1`. -/
theorem dbm_step_eq (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h1 : ¬ dbCut (dbView r).info ≤ (dbView r).clk)
    (h2 : ¬ ((dbView r).stop = true ∧ (dbView r).away = 0)) :
    dbStep d arr l r obs =
      if (dbView r).away ≠ 0 then
        (dbCode { dbmS2 (dbView r) obs with away := 0, clk := (dbView r).clk + 1 },
          some ((dbView r).away - 1))
      else
        match dbGo d (dbDeg (dbView r).info) ((dbView r).clk % dbPer (dbView r).info)
            ((dbView r).clk / dbPer (dbView r).info) (dbmS2 (dbView r) obs) with
        | some q =>
          if (dbView r).clk + 2 ≤ dbCut (dbView r).info then
            (dbCode { dbmS2 (dbView r) obs with away := arr q + 1, clk := (dbView r).clk + 1 },
              some q)
          else (dbCode { dbmS2 (dbView r) obs with clk := (dbView r).clk + 1 }, none)
        | none => (dbCode { dbmS2 (dbView r) obs with clk := (dbView r).clk + 1 }, none) := by
  unfold dbStep
  dsimp only
  rw [ite_eq_right h1, ite_eq_right h2]
  rfl

/-- The two shapes of one round of `dbStep d arr l r obs`. In the active case (`dbCut (dbView r).info` not reached and not stopped at home), the `lev`, `par`, `mx` and `stop` fields of the new record are those of the read state `dbmS2 (dbView r) obs`. In the frozen case (cutoff reached, or stopped at home), the new record keeps all four fields of `(dbView r)` unchanged. -/
theorem dbm_step_cases (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ)) :
    (¬ dbCut (dbView r).info ≤ (dbView r).clk ∧
      ¬ ((dbView r).stop = true ∧ (dbView r).away = 0) ∧
      (dbView (dbStep d arr l r obs).1).lev = (dbmS2 (dbView r) obs).lev ∧
      (dbView (dbStep d arr l r obs).1).par = (dbmS2 (dbView r) obs).par ∧
      (dbView (dbStep d arr l r obs).1).mx = (dbmS2 (dbView r) obs).mx ∧
      (dbView (dbStep d arr l r obs).1).stop = (dbmS2 (dbView r) obs).stop) ∨
    ((dbCut (dbView r).info ≤ (dbView r).clk ∨ ((dbView r).stop = true ∧ (dbView r).away = 0)) ∧
      (dbView (dbStep d arr l r obs).1).lev = (dbView r).lev ∧
      (dbView (dbStep d arr l r obs).1).par = (dbView r).par ∧
      (dbView (dbStep d arr l r obs).1).mx = (dbView r).mx ∧
      (dbView (dbStep d arr l r obs).1).stop = (dbView r).stop) := by
  by_cases h1 : dbCut (dbView r).info ≤ (dbView r).clk
  · right
    rw [dbStep_frozen _ _ _ _ _ h1]
    exact ⟨Or.inl h1, rfl, rfl, rfl, rfl⟩
  by_cases h2 : (dbView r).stop = true ∧ (dbView r).away = 0
  · right
    unfold dbStep
    dsimp only
    rw [ite_eq_right h1, ite_eq_left h2, dbView_dbCode]
    exact ⟨Or.inr h2, rfl, rfl, rfl, rfl⟩
  left
  refine ⟨h1, h2, ?_⟩
  rw [dbm_step_eq _ _ _ _ _ h1 h2]
  generalize dbmS2 (dbView r) obs = s2
  split_ifs
  all_goals first
    | (rw [dbView_dbCode]; exact ⟨rfl, rfl, rfl, rfl⟩)
    | (split <;> (rw [dbView_dbCode]; exact ⟨rfl, rfl, rfl, rfl⟩))

/-- Reading at offset `j` of phase `ph` with a nonzero level (`h : s.lev ≠ 0`): `dbRead dg j ph s obs` keeps `lev` and `par`, and its `mx` is at least `s.mx` (the reading can raise `mx` by the convergecast maximum `dbChildMax obs`, never lower it). -/
theorem dbm_read_levne (dg j ph : ℕ) (s : DbState) (obs : Multiset (ℕ × ℕ)) (h : s.lev ≠ 0) :
    (dbRead dg j ph s obs).lev = s.lev ∧ (dbRead dg j ph s obs).par = s.par ∧
      s.mx ≤ (dbRead dg j ph s obs).mx :=
  dbRead_levne dg j ph s obs h

/-- A level-less state (`h : s.lev = 0`) that the reading gives a level (`h'`) is discovered in phase `ph`: the reading's `mx` is `ph + 1`, one less than the level `ph + 2` assigned by the discovery branch of `dbRead`. -/
theorem dbm_read_lev0 (dg j ph : ℕ) (s : DbState) (obs : Multiset (ℕ × ℕ)) (h : s.lev = 0)
    (h' : (dbRead dg j ph s obs).lev ≠ 0) : (dbRead dg j ph s obs).mx = ph + 1 :=
  dbRead_lev0 dg j ph s obs h h'

/-- The reading's `mx` is either bounded by `max s.mx (dbChildMax obs)` (every branch except discovery), or the state was discovered and its `lev` is one more than its `mx` (the discovery branch sets `lev := ph + 2` and `mx := ph + 1`). -/
theorem dbm_read_mx (dg j ph : ℕ) (s : DbState) (obs : Multiset (ℕ × ℕ)) :
    (dbRead dg j ph s obs).mx ≤ max s.mx (dbChildMax obs) ∨
      (dbRead dg j ph s obs).lev = (dbRead dg j ph s obs).mx + 1 :=
  dbRead_mx dg j ph s obs

/-- The convergecast reading: a home state (`h0 : s.away = 0`) with a nonzero level (`hl`) at offset `j = 2 * dg + 1` or `j = 2 * dg + 3` takes the maximum over itself and its visitors, `(dbRead dg j ph s obs).mx = max s.mx (dbChildMax obs)`. -/
theorem dbm_read_conv (dg j ph : ℕ) (s : DbState) (obs : Multiset (ℕ × ℕ)) (h0 : s.away = 0)
    (hj : j = 2 * dg + 1 ∨ j = 2 * dg + 3) (hl : s.lev ≠ 0) :
    (dbRead dg j ph s obs).mx = max s.mx (dbChildMax obs) := by
  unfold dbRead
  rw [ite_eq_left h0, ite_eq_right (fun h => by rcases h with ⟨h1, h2, -⟩; omega), ite_eq_left ⟨hj, hl⟩]

/-- If every record `p` in `obs` has `(dbView p.2).stop = false`, no co-located agent is stopped, so `dbSeesStop obs = false`. -/
theorem dbm_seesStop (obs : Multiset (ℕ × ℕ)) (h : ∀ p ∈ obs, (dbView p.2).stop = false) :
    dbSeesStop obs = false := by
  unfold dbSeesStop
  rw [decide_eq_false_iff_not, not_not]
  exact Multiset.filter_eq_nil.2 fun p hp hc => by rw [h p hp] at hc; simp at hc

/-- The stop flag survives a reading: if `s.stop = false` and every record `p` in `obs` has `(dbView p.2).stop = false`, then `(dbRead dg j ph s obs).stop = false`. -/
theorem dbm_read_stop (dg j ph : ℕ) (s : DbState) (obs : Multiset (ℕ × ℕ))
    (hs : s.stop = false) (h : ∀ p ∈ obs, (dbView p.2).stop = false) :
    (dbRead dg j ph s obs).stop = false := by
  have := dbm_seesStop obs h
  unfold dbRead
  split_ifs <;> simp [hs, this]

/-- One round of `dbStep d arr l r obs` with a nonzero level (`h : (dbView r).lev ≠ 0`): the new record keeps `lev` and `par` of `(dbView r)`, and its `mx` is at least `(dbView r).mx`. -/
theorem dbm_step_levne (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h : (dbView r).lev ≠ 0) :
    (dbView (dbStep d arr l r obs).1).lev = (dbView r).lev ∧
      (dbView (dbStep d arr l r obs).1).par = (dbView r).par ∧
      (dbView r).mx ≤ (dbView (dbStep d arr l r obs).1).mx := by
  exact db_step_levne_common dbmS2
    (fun s obs => ⟨(dbmS2_fields s obs).1, (dbmS2_fields s obs).2.1, (dbmS2_fields s obs).2.2.1⟩)
    dbm_step_cases d arr l r obs h

/-- A level-less state (`h : (dbView r).lev = 0`) that the round gives a level (`h'`) was discovered in the phase of `clk`, namely `(dbView r).clk / dbPer (dbView r).info`: the new record's `mx` is that phase index plus one, one less than the level `ph + 2` assigned by discovery. -/
theorem dbm_step_lev0 (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h : (dbView r).lev = 0) (h' : (dbView (dbStep d arr l r obs).1).lev ≠ 0) :
    (dbView (dbStep d arr l r obs).1).mx = (dbView r).clk / dbPer (dbView r).info + 1 := by
  rcases dbm_step_cases d arr l r obs with ⟨-, -, a1, -, a3, -⟩ | ⟨-, a1, -, -, -⟩
  · obtain ⟨b1, -, b3, -⟩ := dbmS2_fields (dbView r) obs
    rw [a1, b1] at h'
    rw [a3, b3]
    exact dbm_read_lev0 _ _ _ _ _ h h'
  · exact absurd (a1.trans h) h'

theorem dbm_step_mx (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ)) :
    (dbView (dbStep d arr l r obs).1).mx ≤ max (dbView r).mx (dbChildMax obs) ∨
      (dbView (dbStep d arr l r obs).1).lev = (dbView (dbStep d arr l r obs).1).mx + 1 := by
  rcases dbm_step_cases d arr l r obs with ⟨-, -, a1, -, a3, -⟩ | ⟨-, -, -, a3, -⟩
  · obtain ⟨b1, -, b3, -⟩ := dbmS2_fields (dbView r) obs
    rw [a1, a3, b1, b3]
    exact dbm_read_mx _ _ _ _ _
  · left; rw [a3]; exact le_max_left _ _

theorem dbm_step_conv (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h1 : ¬ dbCut (dbView r).info ≤ (dbView r).clk) (hs : (dbView r).stop = false)
    (h0 : (dbView r).away = 0) (hl : (dbView r).lev ≠ 0)
    (hj : (dbView r).clk % dbPer (dbView r).info = 2 * dbDeg (dbView r).info + 1 ∨
      (dbView r).clk % dbPer (dbView r).info = 2 * dbDeg (dbView r).info + 3) :
    (dbView (dbStep d arr l r obs).1).mx = max (dbView r).mx (dbChildMax obs) := by
  exact db_step_conv_common dbmS2 (fun s obs => (dbmS2_fields s obs).2.2.1) dbm_step_cases
    d arr l r obs h1 hs h0 hl hj

theorem dbm_step_stop (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (hs : (dbView r).stop = false) (h : ∀ p ∈ obs, (dbView p.2).stop = false)
    (hj : (dbView r).clk % dbPer (dbView r).info ≠ dbPer (dbView r).info - 1) :
    (dbView (dbStep d arr l r obs).1).stop = false := by
  rcases dbm_step_cases d arr l r obs with ⟨-, -, -, -, -, a4⟩ | ⟨-, -, -, -, a4⟩
  · obtain ⟨-, -, -, b4⟩ := dbmS2_fields (dbView r) obs
    rw [a4, b4 hj]
    exact dbm_read_stop _ _ _ _ _ hs h
  · rw [a4, hs]

theorem dbm_go_congr (d dg j ph : ℕ) (s t : DbState) (h1 : s.lev = t.lev) (h2 : s.par = t.par) :
    dbGo d dg j ph s = dbGo d dg j ph t := by
  simp only [dbGo, h1, h2]

theorem dbm_step_go (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h1 : ¬ dbCut (dbView r).info ≤ (dbView r).clk) (hs : (dbView r).stop = false)
    (h0 : (dbView r).away = 0) (hl : (dbView r).lev ≠ 0)
    (hR : (dbView r).clk + 2 ≤ dbCut (dbView r).info) :
    (dbGo d (dbDeg (dbView r).info) ((dbView r).clk % dbPer (dbView r).info)
        ((dbView r).clk / dbPer (dbView r).info) (dbView r) = none →
      (dbStep d arr l r obs).2 = none ∧ (dbView (dbStep d arr l r obs).1).away = 0) ∧
    (∀ q, dbGo d (dbDeg (dbView r).info) ((dbView r).clk % dbPer (dbView r).info)
        ((dbView r).clk / dbPer (dbView r).info) (dbView r) = some q →
      (dbStep d arr l r obs).2 = some q ∧ (dbView (dbStep d arr l r obs).1).away ≠ 0) :=
  dbStep_go_common d arr l r obs h1 hs h0 hl hR

/-- The output of agent `i`'s rule in round `t` of `dbRun`. -/
def dbmOut (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ) (i : Fin w.team) :
    ℕ × Option ℕ :=
  dbStep (w.G.degree (dbRun w info t i).1)
    (fun q => if h : q < w.D then (w.G.rev (dbRun w info t i).1 ⟨q, h⟩).val else 0)
    (w.labels i) (dbRun w info t i).2 (absObs w (dbRun w info t) i)

theorem dbm_st_succ (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ)
    (i : Fin w.team) : dbSt w info (t + 1) i = dbView (dbmOut w info t i).1 := rfl

theorem dbm_loc_some (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ)
    (i : Fin w.team) (q : ℕ) (hq : (dbmOut w info t i).2 = some q) (hqD : q < w.D)
    (hqd : q < w.G.degree (dbRun w info t i).1) :
    (dbRun w info (t + 1) i).1 = w.G.nbr (dbRun w info t i).1 ⟨q, hqD⟩ := by
  show (absNext dbStep w (dbRun w info t) i).1 = _
  unfold dbmOut at hq
  simp only [absNext]
  rw [hq]
  simp only [hqD, hqd, and_self, ↓reduceDIte]

theorem dbm_loc_none (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ)
    (i : Fin w.team) (hq : (dbmOut w info t i).2 = none) :
    (dbRun w info (t + 1) i).1 = (dbRun w info t i).1 := by
  show (absNext dbStep w (dbRun w info t) i).1 = _
  unfold dbmOut at hq
  simp only [absNext]
  rw [hq]

theorem dbm_obs_mem {w : GraphAgentInstance} {c : Fin w.team → Fin w.n × ℕ} {i : Fin w.team}
    {p : ℕ × ℕ} (hp : p ∈ absObs w c i) :
    ∃ j, j ≠ i ∧ (c j).1 = (c i).1 ∧ p = (w.labels j, (c j).2) := by
  simp only [absObs, Multiset.mem_map, Finset.mem_val, Finset.mem_filter] at hp
  obtain ⟨j, ⟨-, hj, hl⟩, rfl⟩ := hp
  exact ⟨j, hj, hl, rfl⟩

theorem dbm_obs_in {w : GraphAgentInstance} (c : Fin w.team → Fin w.n × ℕ) {i j : Fin w.team}
    (hj : j ≠ i) (hl : (c j).1 = (c i).1) : (w.labels j, (c j).2) ∈ absObs w c i :=
  Multiset.mem_map.2 ⟨j, (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, hl⟩ :
    j ∈ Finset.univ.filter (fun j => j ≠ i ∧ (c j).1 = (c i).1)), rfl⟩

theorem dbm_childMax_le (obs : Multiset (ℕ × ℕ)) (B : ℕ) (h : ∀ p ∈ obs, (dbView p.2).mx ≤ B) :
    dbChildMax obs ≤ B :=
  Multiset.sup_le.2 fun b hb => by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hb
    exact h p (Multiset.mem_of_mem_filter hp)

theorem dbm_le_childMax {obs : Multiset (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ obs)
    (ha : (dbView p.2).away ≠ 0) : (dbView p.2).mx ≤ dbChildMax obs :=
  Multiset.le_sup (Multiset.mem_map_of_mem _ (Multiset.mem_filter.2 ⟨hp, ha⟩))

theorem dbm_conv' (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ)
    (i : Fin w.team)
    (h1 : ¬ dbCut (dbSt w info t i).info ≤ (dbSt w info t i).clk)
    (hs : (dbSt w info t i).stop = false) (h0 : (dbSt w info t i).away = 0)
    (hl : (dbSt w info t i).lev ≠ 0)
    (hj : (dbSt w info t i).clk % dbPer (dbSt w info t i).info =
        2 * dbDeg (dbSt w info t i).info + 1 ∨
      (dbSt w info t i).clk % dbPer (dbSt w info t i).info =
        2 * dbDeg (dbSt w info t i).info + 3) :
    (dbSt w info (t + 1) i).mx =
      max (dbSt w info t i).mx (dbChildMax (absObs w (dbRun w info t) i)) :=
  dbm_step_conv _ _ _ _ _ h1 hs h0 hl hj

theorem dbm_go' (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ)
    (i : Fin w.team)
    (h1 : ¬ dbCut (dbSt w info t i).info ≤ (dbSt w info t i).clk)
    (hs : (dbSt w info t i).stop = false) (h0 : (dbSt w info t i).away = 0)
    (hl : (dbSt w info t i).lev ≠ 0)
    (hR : (dbSt w info t i).clk + 2 ≤ dbCut (dbSt w info t i).info) :
    (dbGo (w.G.degree (dbRun w info t i).1) (dbDeg (dbSt w info t i).info)
        ((dbSt w info t i).clk % dbPer (dbSt w info t i).info)
        ((dbSt w info t i).clk / dbPer (dbSt w info t i).info) (dbSt w info t i) = none →
      (dbmOut w info t i).2 = none ∧ (dbSt w info (t + 1) i).away = 0) ∧
    (∀ q, dbGo (w.G.degree (dbRun w info t i).1) (dbDeg (dbSt w info t i).info)
        ((dbSt w info t i).clk % dbPer (dbSt w info t i).info)
        ((dbSt w info t i).clk / dbPer (dbSt w info t i).info) (dbSt w info t i) = some q →
      (dbmOut w info t i).2 = some q ∧ (dbSt w info (t + 1) i).away ≠ 0) :=
  dbm_step_go _ _ _ _ _ h1 hs h0 hl hR

/-- **One phase, deepest levels**: discovery and the two-sub-slot convergecast of phase `k`. -/
theorem db_stepMx (hS : DbShape) : DbStepMx := by
  intro w hw info hpost i₀ _hlead k hkR hinv hlev1
  obtain ⟨hlev0, hmx0, hstop0⟩ := hinv
  have hadm := hw
  obtain ⟨⟨-, -, -, -, hinj, -, -⟩, hteam⟩ := hadm
  have hbij : Function.Bijective w.start :=
    (Fintype.bijective_iff_injective_and_card w.start).2 ⟨hinj, by simp [hteam]⟩
  have hpost' := hpost
  obtain ⟨-, hsz, hed, ⟨dg, hdg, -, -, -⟩, -⟩ := hpost'
  set L := dbLam (info i₀) with hLdef
  set R := dbR (info i₀) with hRdef
  set e := dbEcc w i₀ with hedef
  have hLv : L = 2 * dg + 4 := by rw [hLdef, dbLam, hdg]
  have hLi : ∀ i, dbLam (info i) = L := fun i => by rw [hLv, dbLam, hdg]
  have hRi : ∀ i, dbR (info i) = R := fun i => by simp only [hRdef, dbR, hsz, hed]
  have hKL : (k + 1) * L = k * L + L := by ring
  have hkR' : k * L + L ≤ R := hKL ▸ hkR
  have hinfo : ∀ t i, (dbSt w info t i).info = encInfo (info i) :=
    fun t i => (hS w hw info hpost t i).1
  have hper : ∀ t i, dbPer (dbSt w info t i).info = L := fun t i => by
    rw [hinfo, dbPer_encInfo, hLi]
  have hdgi : ∀ t i, dbDeg (dbSt w info t i).info = dg := fun t i => by
    rw [hinfo, dbDeg_encInfo, hdg]
  have hcut : ∀ t i, dbCut (dbSt w info t i).info = R := fun t i => by
    rw [hinfo, dbCut_encInfo, hRi]
  have hclk : ∀ t i, t < R → (dbSt w info t i).clk = t := fun t i ht => by
    rw [(hS w hw info hpost t i).2.1, hRi]; exact Nat.min_eq_left ht.le
  have hmod : ∀ j, j < L → (k * L + j) % L = j ∧ (k * L + j) / L = k := fun j hj => by
    constructor
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  -- an agent with a level keeps it and its parent port, and `mx` only grows
  have hM : ∀ i t m, (dbSt w info t i).lev ≠ 0 →
      (dbSt w info (t + m) i).lev = (dbSt w info t i).lev ∧
      (dbSt w info (t + m) i).par = (dbSt w info t i).par ∧
      (dbSt w info t i).mx ≤ (dbSt w info (t + m) i).mx := by
    intro i t m h
    induction m with
    | zero => exact ⟨rfl, rfl, le_rfl⟩
    | succ m ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have hne : (dbSt w info (t + m) i).lev ≠ 0 := by rw [h1]; exact h
      obtain ⟨g1, g2, g3⟩ := dbm_step_levne _ _ _ _ _ hne
      exact ⟨g1.trans h1, g2.trans h2, h3.trans g3⟩
  have hlevend : ∀ i, (dbSt w info ((k + 1) * L) i).lev ≠ 0 →
      (dbSt w info ((k + 1) * L) i).lev = dbDist w i₀ i + 1 := fun i h => by
    have h' := (hlev1 i).1
    split_ifs at h' with hd
    · exact h'
    · exact absurd h' h
  have hdle : ∀ i, dbDist w i₀ i ≤ e := fun i =>
    Finset.le_sup (f := fun i => dbDist w i₀ i) (Finset.mem_univ i)
  -- `mx ≤ e` through the phase
  have hP1 : ∀ j, j ≤ L → ∀ i, (dbSt w info (k * L + j) i).mx ≤ e := by
    intro j
    induction j with
    | zero => intro _ i; exact hmx0.1 i
    | succ j ih =>
      intro hj i
      have ih' := ih (by omega)
      show (dbSt w info (k * L + j + 1) i).mx ≤ e
      rcases dbm_step_mx (w.G.degree (dbRun w info (k * L + j) i).1)
          (fun q => if h : q < w.D then (w.G.rev (dbRun w info (k * L + j) i).1 ⟨q, h⟩).val
            else 0)
          (w.labels i) (dbRun w info (k * L + j) i).2
          (absObs w (dbRun w info (k * L + j)) i) with h | h
      · refine le_trans h (max_le (ih' i) (dbm_childMax_le _ _ fun p hp => ?_))
        obtain ⟨j', -, -, rfl⟩ := dbm_obs_mem hp
        exact ih' j'
      · change (dbSt w info (k * L + j + 1) i).lev = (dbSt w info (k * L + j + 1) i).mx + 1 at h
        have hne : (dbSt w info (k * L + j + 1) i).lev ≠ 0 := by rw [h]; omega
        obtain ⟨h1, -, -⟩ := hM i (k * L + j + 1) (L - (j + 1)) hne
        rw [show k * L + j + 1 + (L - (j + 1)) = (k + 1) * L by rw [hKL]; omega] at h1
        have h3 := hlevend i (by rw [h1]; exact hne)
        rw [h1, h] at h3
        have := hdle i
        omega
  refine ⟨fun i => by rw [hKL]; exact hP1 L le_rfl i, ?_⟩
  intro x a hx1 hax h2
  have hxe := hdle x
  by_cases hk : 2 * dbDist w i₀ x - a ≤ k
  · obtain ⟨y, hy, hymx⟩ := hmx0.2 x a hx1 hax hk
    have hyl : (dbSt w info (k * L) y).lev ≠ 0 := by
      rw [(hlev0 y).1, hy, ite_eq_left (by omega)]; omega
    refine ⟨y, hy, le_trans hymx ?_⟩
    have := (hM y (k * L) L hyl).2.2
    rwa [← hKL] at this
  have hk1 : 2 * dbDist w i₀ x - a = k + 1 := by omega
  -- nobody is stopped before the last offset of phase `k`
  have hns : ∀ j, j < L → ∀ i, (dbSt w info (k * L + j) i).stop = false := by
    intro j
    induction j with
    | zero =>
      intro _ i
      rw [Nat.add_zero, hstop0 i, decide_eq_false_iff_not, not_and]
      intro _; omega
    | succ j ih =>
      intro hj i
      have ih' := ih (by omega)
      show (dbSt w info (k * L + j + 1) i).stop = false
      refine dbm_step_stop _ _ _ _ _ (ih' i) (fun p hp => ?_) ?_
      · obtain ⟨j', -, -, rfl⟩ := dbm_obs_mem hp
        exact ih' j'
      · change (dbSt w info (k * L + j) i).clk % dbPer (dbSt w info (k * L + j) i).info ≠
          dbPer (dbSt w info (k * L + j) i).info - 1
        rw [hclk _ _ (by omega), hper, (hmod j (by omega)).1]; omega
  by_cases had : a = dbDist w i₀ x
  · -- `x` itself is discovered in phase `k`
    have hdk : dbDist w i₀ x = k + 1 := by omega
    refine ⟨x, had.symm, ?_⟩
    have hl0 : (dbSt w info (k * L + 0) x).lev = 0 := by
      rw [Nat.add_zero, (hlev0 x).1, ite_eq_right (by omega)]
    have hlL : (dbSt w info (k * L + L) x).lev ≠ 0 := by
      rw [← hKL, (hlev1 x).1, ite_eq_left (by omega)]; omega
    have hex : ∃ j, (dbSt w info (k * L + j) x).lev ≠ 0 := ⟨L, hlL⟩
    classical
    obtain ⟨j0, hj0, hmin⟩ : ∃ j0, (dbSt w info (k * L + j0) x).lev ≠ 0 ∧
        ∀ m < j0, (dbSt w info (k * L + m) x).lev = 0 :=
      ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_not.1 (Nat.find_min hex hm)⟩
    have hj0L : j0 ≤ L := by
      by_contra hc
      exact hlL (hmin L (by omega))
    rcases j0 with _ | j
    · exact absurd hl0 hj0
    have hm := dbm_step_lev0 _ _ _ _ _ (hmin j (by omega)) hj0
    change (dbSt w info (k * L + j + 1) x).mx =
      (dbSt w info (k * L + j) x).clk / dbPer (dbSt w info (k * L + j) x).info + 1 at hm
    rw [hclk _ _ (by omega), hper, (hmod j (by omega)).2] at hm
    have := (hM x (k * L + j + 1) (L - (j + 1)) hj0).2.2
    rw [show k * L + j + 1 + (L - (j + 1)) = (k + 1) * L by rw [hKL]; omega, hm] at this
    change dbDist w i₀ x ≤ (dbSt w info ((k + 1) * L) x).mx
    omega
  -- knowledge moves one level up: from `y` at distance `a + 1` to its parent `z`
  have ha1 : a + 1 ≤ dbDist w i₀ x := by omega
  have hdk : dbDist w i₀ x ≤ k := by omega
  obtain ⟨y, hy, hymx⟩ := hmx0.2 x (a + 1) hx1 ha1 (by omega)
  have hyl : (dbSt w info (k * L) y).lev = a + 2 := by
    rw [(hlev0 y).1, hy, ite_eq_left (by omega)]
  obtain ⟨hp, hpd, hpdist⟩ := (hlev0 y).2 (by rw [hy]; omega) (by rw [hy]; omega)
  obtain ⟨z, hz⟩ := hbij.2 (w.G.nbr (w.start y) ⟨_, hp⟩)
  have hzd : dbDist w i₀ z = a := by
    unfold dbDist; rw [hz]; rw [hy] at hpdist; omega
  have hzl : (dbSt w info (k * L) z).lev = a + 1 := by
    rw [(hlev0 z).1, hzd, ite_eq_left (by omega)]
  have hzy : y ≠ z := fun h => by rw [h] at hy; omega
  have key : ∀ o, (o = 2 * dg ∨ o = 2 * dg + 2) →
      dbGo (w.G.degree (w.start y)) dg o k (dbSt w info (k * L + o) y) =
        some (dbSt w info (k * L + o) y).par →
      dbGo (w.G.degree (w.start z)) dg o k (dbSt w info (k * L + o) z) = none →
      dbDist w i₀ x ≤ (dbSt w info ((k + 1) * L) z).mx := by
    intro o ho hgy hgz
    have hmo := hmod o (by omega)
    have hmo1 := hmod (o + 1) (by omega)
    rw [← Nat.add_assoc] at hmo1
    have hhome : ∀ i, (dbSt w info (k * L + o) i).away = 0 ∧
        (dbRun w info (k * L + o) i).1 = w.start i := fun i => by
      rcases (hS w hw info hpost (k * L + o) i).2.2.2 with h | ⟨h, -⟩
      · exact h
      · rw [hLi, hmo.1] at h; omega
    obtain ⟨hy1, hy2, hy3⟩ := hM y (k * L) o (by rw [hyl]; omega)
    obtain ⟨hz1, -, -⟩ := hM z (k * L) o (by rw [hzl]; omega)
    -- `y` leaves for its parent, `z` stays home
    have hF : ∀ i, ¬ dbCut (dbSt w info (k * L + o) i).info ≤ (dbSt w info (k * L + o) i).clk :=
      fun i => by rw [hcut, hclk _ _ (by omega)]; omega
    have hR2 : ∀ i, (dbSt w info (k * L + o) i).clk + 2 ≤ dbCut (dbSt w info (k * L + o) i).info :=
      fun i => by rw [hcut, hclk _ _ (by omega)]; omega
    have hG : ∀ i, dbGo (w.G.degree (dbRun w info (k * L + o) i).1)
        (dbDeg (dbSt w info (k * L + o) i).info)
        ((dbSt w info (k * L + o) i).clk % dbPer (dbSt w info (k * L + o) i).info)
        ((dbSt w info (k * L + o) i).clk / dbPer (dbSt w info (k * L + o) i).info)
        (dbSt w info (k * L + o) i) =
          dbGo (w.G.degree (w.start i)) dg o k (dbSt w info (k * L + o) i) := fun i => by
      rw [hclk _ _ (by omega), hper, hdgi, hmo.1, hmo.2, (hhome i).2]
    have hyl' : (dbSt w info (k * L + o) y).lev ≠ 0 := by rw [hy1, hyl]; omega
    have hzl' : (dbSt w info (k * L + o) z).lev ≠ 0 := by rw [hz1, hzl]; omega
    obtain ⟨-, hgo⟩ := dbm_go' w info (k * L + o) y (hF y)
      (hns o (by omega) y) (hhome y).1 hyl' (hR2 y)
    obtain ⟨hq, hya⟩ := hgo (dbSt w info (k * L + o) y).par ((hG y).trans hgy)
    have hpar' : (dbSt w info (k * L + o) y).par < w.D := by rw [hy2]; exact hp
    have hloc := dbm_loc_some w info (k * L + o) y _ hq hpar'
      (by rw [(hhome y).2, hy2]; exact hpd)
    have hu : (⟨(dbSt w info (k * L + o) y).par, hpar'⟩ : Fin w.D) = ⟨_, hp⟩ := Fin.ext hy2
    rw [(hhome y).2, hu, ← hz] at hloc
    obtain ⟨hgz', -⟩ := dbm_go' w info (k * L + o) z (hF z)
      (hns o (by omega) z) (hhome z).1 hzl' (hR2 z)
    obtain ⟨hzq, hza⟩ := hgz' ((hG z).trans hgz)
    have hzloc := dbm_loc_none w info (k * L + o) z hzq
    rw [(hhome z).2] at hzloc
    -- `z` reads `y` in the convergecast
    obtain ⟨hz1', -, -⟩ := hM z (k * L) (o + 1) (by rw [hzl]; omega)
    rw [← Nat.add_assoc] at hz1'
    have c1 : ¬ dbCut (dbSt w info (k * L + o + 1) z).info ≤ (dbSt w info (k * L + o + 1) z).clk := by
      rw [hcut, hclk _ _ (by omega)]; omega
    have c2 : (dbSt w info (k * L + o + 1) z).lev ≠ 0 := by rw [hz1', hzl]; omega
    have c3 : (dbSt w info (k * L + o + 1) z).clk % dbPer (dbSt w info (k * L + o + 1) z).info =
          2 * dbDeg (dbSt w info (k * L + o + 1) z).info + 1 ∨
        (dbSt w info (k * L + o + 1) z).clk % dbPer (dbSt w info (k * L + o + 1) z).info =
          2 * dbDeg (dbSt w info (k * L + o + 1) z).info + 3 := by
      rw [hclk _ _ (by omega), hper, hdgi, hmo1.1]; omega
    have hconv := dbm_conv' w info (k * L + o + 1) z c1 (hns (o + 1) (by omega) z) hza c2 c3
    have hin := dbm_obs_in (dbRun w info (k * L + o + 1)) hzy (hloc.trans hzloc.symm)
    have hcm := dbm_le_childMax hin hya
    obtain ⟨-, -, hy3'⟩ := hM y (k * L) (o + 1) (by rw [hyl]; omega)
    rw [← Nat.add_assoc] at hy3'
    have hzl2 : (dbSt w info (k * L + o + 1 + 1) z).lev ≠ 0 := by
      have := (hM z (k * L) (o + 2) (by rw [hzl]; omega)).1
      rw [show k * L + (o + 2) = k * L + o + 1 + 1 by omega] at this
      rw [this, hzl]; omega
    have hfin := (hM z (k * L + o + 1 + 1) (L - (o + 2)) hzl2).2.2
    rw [show k * L + o + 1 + 1 + (L - (o + 2)) = (k + 1) * L by rw [hKL]; omega] at hfin
    have hcm' : (dbSt w info (k * L + o + 1) y).mx ≤
        dbChildMax (absObs w (dbRun w info (k * L + o + 1)) z) := hcm
    rw [hconv] at hfin
    have hymx' : dbDist w i₀ x ≤ (dbSt w info (k * L) y).mx := hymx
    exact le_trans hymx' (le_trans hy3' (le_trans hcm' (le_trans (le_max_right _ _) hfin)))
  obtain ⟨hpy, -, -⟩ := hM y (k * L) (2 * dg) (by rw [hyl]; omega)
  obtain ⟨-, hpy', -⟩ := hM y (k * L) (2 * dg) (by rw [hyl]; omega)
  rcases Nat.even_or_odd a with ⟨r, hr⟩ | ⟨r, hr⟩
  · refine ⟨z, hzd, key (2 * dg) (Or.inl rfl) ?_ ?_⟩
    · unfold dbGo
      rw [hpy, hyl, ite_eq_right (by omega),
        ite_eq_left ⟨rfl, by omega, by omega, by rw [hpy']; exact hpd⟩]
    · obtain ⟨h1, -, -⟩ := hM z (k * L) (2 * dg) (by rw [hzl]; omega)
      unfold dbGo
      rw [h1, hzl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · obtain ⟨g1, g2, -⟩ := hM y (k * L) (2 * dg + 2) (by rw [hyl]; omega)
    refine ⟨z, hzd, key (2 * dg + 2) (Or.inr rfl) ?_ ?_⟩
    · unfold dbGo
      rw [g1, hyl, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left ⟨rfl, by omega, by omega, by rw [g2]; exact hpd⟩]
    · obtain ⟨h1, -, -⟩ := hM z (k * L) (2 * dg + 2) (by rw [hzl]; omega)
      unfold dbGo
      rw [h1, hzl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

end MobilityMatters.Survey.BfsAgents.DispersedAbs
