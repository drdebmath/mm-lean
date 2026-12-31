module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import MobilityMatters.Survey.BfsAgents.Shared.DslPred
public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsCoreDefs
public import MobilityMatters.Survey.BfsAgents.Shared.DbmStepGoCommon
public import MobilityMatters.Survey.BfsAgents.Shared.DbmStepConvCommon
public import MobilityMatters.Survey.BfsAgents.Shared.DupDbmReadLevne
public import MobilityMatters.Survey.BfsAgents.Dispersed.Shared.Helpers21

@[expose] public section

/-!
# bfs-agents / dispersed: one phase, stop flags (subtask of hub task 3046)

Proves `DbStepStop` (DegBfsCoreDefs.lean) from `DbShape` (a hypothesis, proved in its own piece).
Within phase `k` (rounds `k λ .. (k+1) λ`, all before the cutoff, so every counter equals the
round and every offset is `t mod λ`):
* **no early stop** (`hUp`): an agent stopped in round `k λ + j` satisfies `(3e+2) λ ≤ R` and
  `4e + 4 + d ≤ 2k + [j ≥ 2dg+2] + [j ≥ λ]` (stop time in half-phases). A stop flag is set only by
  the root's decision (by `DbLevAt (k+1)` the deciding agent is at distance `0`; by `DbMxAt (k+1)`
  with `a = 0`, and a node at every distance `≤ e`, `2 mx + 1 ≤ k` forces `mx = e`), or by a visitor
  reading a stopped home resident, which sits on a neighbour (distance at most one less);
* **stops on time** (`hDown`): the root decides at offset `λ - 1` of phase `2e + 1`
  (`mx = e` by `DbMxAt (k+1)` with `a = 0`); a node at odd distance visits its (stopped, home)
  parent at offset `2dg`, one at even distance `≥ 2` at `2dg + 2`, after its parent was stopped at
  `2dg + 1`; stop flags are never reset (`dbs_step_stop_mono`).

| source | Lean name | status |
|---|---|---|
| the rule, split into reading and the root's decision (copied from DegBfsStepMx.lean, renamed) | `dbsS2`, `dbs_step_eq`, `dbs_step_cases`, `dbs_step_levne`, `dbs_step_go`, `dbs_go'`, `dbs_loc_some`, `dbs_loc_none`, `dbs_obs_mem`, `dbs_obs_in` | PROVED |
| stop flags: monotone, where they come from, root decision, visitor reading, frozen home | `dbs_step_stop_mono`, `dbs_step_stop_cases`, `dbs_step_root`, `dbs_step_visit`, `dbs_step_home` and primed forms | PROVED |
| a node at distance `k+1` has a neighbour at distance `k` | `dbs_pred` | PROVED |
| [Chand2025Trees] §5 after [8], one phase, stop flags | `db_stepStop` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The state after reading and the root's decision, before moving. -/
def dbsS2 (s : DbState) (obs : Multiset (ℕ × ℕ)) : DbState :=
  if s.clk % dbPer s.info = dbPer s.info - 1 then
    { dbRead (dbDeg s.info) (s.clk % dbPer s.info) (s.clk / dbPer s.info) s obs with
      stop := (dbRead (dbDeg s.info) (s.clk % dbPer s.info) (s.clk / dbPer s.info) s obs).stop ||
        dbRootStop (dbPer s.info) (dbCut s.info) (s.clk / dbPer s.info)
          (dbRead (dbDeg s.info) (s.clk % dbPer s.info) (s.clk / dbPer s.info) s obs) }
  else dbRead (dbDeg s.info) (s.clk % dbPer s.info) (s.clk / dbPer s.info) s obs

/-- `dbsS2` first reads with `dbRead` and, only at the last offset of a phase
(`s.clk % dbPer s.info = dbPer s.info - 1`), may additionally set `stop` via
`dbRootStop`. Hence `lev`, `par` and `mx` are always those of the `dbRead`
result; when the offset is not the last one, `stop` is also the `dbRead`
result's. -/
theorem dbsS2_fields (s : DbState) (obs : Multiset (ℕ × ℕ)) :
    (dbsS2 s obs).lev =
        (dbRead (dbDeg s.info) (s.clk % dbPer s.info) (s.clk / dbPer s.info) s obs).lev ∧
      (dbsS2 s obs).par =
        (dbRead (dbDeg s.info) (s.clk % dbPer s.info) (s.clk / dbPer s.info) s obs).par ∧
      (dbsS2 s obs).mx =
        (dbRead (dbDeg s.info) (s.clk % dbPer s.info) (s.clk / dbPer s.info) s obs).mx ∧
      (s.clk % dbPer s.info ≠ dbPer s.info - 1 → (dbsS2 s obs).stop =
        (dbRead (dbDeg s.info) (s.clk % dbPer s.info) (s.clk / dbPer s.info) s obs).stop) := by
  unfold dbsS2
  split_ifs with h
  · exact ⟨rfl, rfl, rfl, fun h' => absurd h h'⟩
  · exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

/-- Reading (`dbRead`) never changes `away`, and the root decision in `dbsS2`
changes only `stop`. So `dbsS2` preserves the input state's `away`. -/
theorem dbsS2_away (s : DbState) (obs : Multiset (ℕ × ℕ)) : (dbsS2 s obs).away = s.away := by
  unfold dbsS2
  split_ifs <;> (unfold dbRead; split_ifs <;> rfl)

/-- Unfolding `dbStep` when neither frozen case applies: `h1` says the cutoff
`dbCut` has not been reached at the current clock, and `h2` says the agent is
not stopped while at home (`away = 0`). The step then works from
`s2 = dbsS2 (dbView r) obs`: if `away ≠ 0` it returns home (`away := 0`,
clock incremented, move by `away - 1`); otherwise `dbGo` on `s2` decides the
port `q` — if it exists and the move still fits before the cutoff
(`clk + 2 ≤ dbCut`), `away` becomes `arr q + 1` and the agent moves by `q`,
else only the clock advances. The `l` argument is unused by `dbStep`. -/
theorem dbs_step_eq (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h1 : ¬ dbCut (dbView r).info ≤ (dbView r).clk)
    (h2 : ¬ ((dbView r).stop = true ∧ (dbView r).away = 0)) :
    dbStep d arr l r obs =
      if (dbView r).away ≠ 0 then
        (dbCode { dbsS2 (dbView r) obs with away := 0, clk := (dbView r).clk + 1 },
          some ((dbView r).away - 1))
      else
        match dbGo d (dbDeg (dbView r).info) ((dbView r).clk % dbPer (dbView r).info)
            ((dbView r).clk / dbPer (dbView r).info) (dbsS2 (dbView r) obs) with
        | some q =>
          if (dbView r).clk + 2 ≤ dbCut (dbView r).info then
            (dbCode { dbsS2 (dbView r) obs with away := arr q + 1, clk := (dbView r).clk + 1 },
              some q)
          else (dbCode { dbsS2 (dbView r) obs with clk := (dbView r).clk + 1 }, none)
        | none => (dbCode { dbsS2 (dbView r) obs with clk := (dbView r).clk + 1 }, none) := by
  unfold dbStep
  dsimp only
  rw [ite_eq_right h1, ite_eq_right h2]
  rfl

/-- The two shapes of one `dbStep`. Either the agent is active — cutoff not
reached and not stopped at home — and the next state's `lev`, `par`, `mx` and
`stop` are exactly those of `dbsS2 (dbView r) obs`; or it is frozen — the
cutoff is reached, or it is stopped at home — and all four fields are
unchanged from `dbView r`. -/
theorem dbs_step_cases (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ)) :
    (¬ dbCut (dbView r).info ≤ (dbView r).clk ∧
      ¬ ((dbView r).stop = true ∧ (dbView r).away = 0) ∧
      (dbView (dbStep d arr l r obs).1).lev = (dbsS2 (dbView r) obs).lev ∧
      (dbView (dbStep d arr l r obs).1).par = (dbsS2 (dbView r) obs).par ∧
      (dbView (dbStep d arr l r obs).1).mx = (dbsS2 (dbView r) obs).mx ∧
      (dbView (dbStep d arr l r obs).1).stop = (dbsS2 (dbView r) obs).stop) ∨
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
  rw [dbs_step_eq _ _ _ _ _ h1 h2]
  generalize dbsS2 (dbView r) obs = s2
  split_ifs
  all_goals first
    | (rw [dbView_dbCode]; exact ⟨rfl, rfl, rfl, rfl⟩)
    | (split <;> (rw [dbView_dbCode]; exact ⟨rfl, rfl, rfl, rfl⟩))

/-- Reading by an agent with `lev ≠ 0` never reassigns `lev` or `par` (the
discovery branch, which sets both, requires `lev = 0`), and `mx` is either
left unchanged or raised to `max s.mx (dbChildMax obs)`, so it never
decreases. -/
theorem dbs_read_levne (dg j ph : ℕ) (s : DbState) (obs : Multiset (ℕ × ℕ)) (h : s.lev ≠ 0) :
    (dbRead dg j ph s obs).lev = s.lev ∧ (dbRead dg j ph s obs).par = s.par ∧
      s.mx ≤ (dbRead dg j ph s obs).mx :=
  dbRead_levne dg j ph s obs h

/-- A levelless agent (`s.lev = 0`) whose reading acquires a level
(`(dbRead …).lev ≠ 0`) must have taken the discovery branch, which sets
`mx := ph + 1` for the phase `ph`. -/
theorem dbs_read_lev0 (dg j ph : ℕ) (s : DbState) (obs : Multiset (ℕ × ℕ)) (h : s.lev = 0)
    (h' : (dbRead dg j ph s obs).lev ≠ 0) : (dbRead dg j ph s obs).mx = ph + 1 :=
  dbRead_lev0 dg j ph s obs h h'

/-- Reading either takes the discovery branch, which sets
`lev := ph + 2` and `mx := ph + 1`, so `lev = mx + 1`; or it leaves `mx`
unchanged, or raises it to `max s.mx (dbChildMax obs)`, in which case
`mx ≤ max s.mx (dbChildMax obs)`. -/
theorem dbs_read_mx (dg j ph : ℕ) (s : DbState) (obs : Multiset (ℕ × ℕ)) :
    (dbRead dg j ph s obs).mx ≤ max s.mx (dbChildMax obs) ∨
      (dbRead dg j ph s obs).lev = (dbRead dg j ph s obs).mx + 1 :=
  dbRead_mx dg j ph s obs

/-- Convergecast reading: at home (`s.away = 0`), at offset `j = 2 * dg + 1`
or `j = 2 * dg + 3`, with a level (`s.lev ≠ 0`), `dbRead` updates `mx` to
exactly `max s.mx (dbChildMax obs)`. -/
theorem dbs_read_conv (dg j ph : ℕ) (s : DbState) (obs : Multiset (ℕ × ℕ)) (h0 : s.away = 0)
    (hj : j = 2 * dg + 1 ∨ j = 2 * dg + 3) (hl : s.lev ≠ 0) :
    (dbRead dg j ph s obs).mx = max s.mx (dbChildMax obs) := by
  unfold dbRead
  rw [ite_eq_left h0, ite_eq_right (fun h => by rcases h with ⟨h1, h2, -⟩; omega), ite_eq_left ⟨hj, hl⟩]

/-- If no observed agent's view has `stop = true`, there is no stopped agent
at home in `obs`, so `dbSeesStop obs` is `false`. -/
theorem dbs_seesStop (obs : Multiset (ℕ × ℕ)) (h : ∀ p ∈ obs, (dbView p.2).stop = false) :
    dbSeesStop obs = false := by
  unfold dbSeesStop
  rw [decide_eq_false_iff_not, not_not]
  exact Multiset.filter_eq_nil.2 fun p hp hc => by rw [h p hp] at hc; simp at hc

/-- Reading preserves `stop = false` when the agent itself is unstopped
(`hs`) and no observed agent is stopped (`h`): the only branch that can set
`stop` is the visitor branch, which ORs in `dbSeesStop obs`, which `h`
forces to `false`. -/
theorem dbs_read_stop (dg j ph : ℕ) (s : DbState) (obs : Multiset (ℕ × ℕ))
    (hs : s.stop = false) (h : ∀ p ∈ obs, (dbView p.2).stop = false) :
    (dbRead dg j ph s obs).stop = false := by
  have := dbs_seesStop obs h
  unfold dbRead
  split_ifs <;> simp [hs, this]

/-- One `dbStep` by an agent with `(dbView r).lev ≠ 0` preserves `lev` and
`par`, and does not decrease `mx`. In the active case this follows from
`dbs_step_cases`, `dbsS2_fields` and `dbs_read_levne`; in the frozen case
all fields are unchanged. -/
theorem dbs_step_levne (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h : (dbView r).lev ≠ 0) :
    (dbView (dbStep d arr l r obs).1).lev = (dbView r).lev ∧
      (dbView (dbStep d arr l r obs).1).par = (dbView r).par ∧
      (dbView r).mx ≤ (dbView (dbStep d arr l r obs).1).mx := by
  exact db_step_levne_common dbsS2
    (fun s obs => ⟨(dbsS2_fields s obs).1, (dbsS2_fields s obs).2.1, (dbsS2_fields s obs).2.2.1⟩)
    dbs_step_cases d arr l r obs h

/-- A levelless agent (`(dbView r).lev = 0`) whose next state has a level
must have been active and taken the discovery branch, so its next `mx` is
the current phase index plus one: `(dbView r).clk / dbPer (dbView r).info + 1`.
The frozen case is excluded because it preserves `lev = 0`. -/
theorem dbs_step_lev0 (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h : (dbView r).lev = 0) (h' : (dbView (dbStep d arr l r obs).1).lev ≠ 0) :
    (dbView (dbStep d arr l r obs).1).mx = (dbView r).clk / dbPer (dbView r).info + 1 := by
  rcases dbs_step_cases d arr l r obs with ⟨-, -, a1, -, a3, -⟩ | ⟨-, a1, -, -, -⟩
  · obtain ⟨b1, -, b3, -⟩ := dbsS2_fields (dbView r) obs
    rw [a1, b1] at h'
    rw [a3, b3]
    exact dbs_read_lev0 _ _ _ _ _ h h'
  · exact absurd (a1.trans h) h'

/-- One `dbStep` either leaves `mx` bounded by the maximum of the old `mx` and
`dbChildMax obs` (the deepest `mx` among away agents in `obs`), or takes the
discovery branch, in which the new state satisfies `lev = mx + 1`. The frozen
case is included in the first alternative, with `mx` unchanged. -/
theorem dbs_step_mx (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ)) :
    (dbView (dbStep d arr l r obs).1).mx ≤ max (dbView r).mx (dbChildMax obs) ∨
      (dbView (dbStep d arr l r obs).1).lev = (dbView (dbStep d arr l r obs).1).mx + 1 := by
  rcases dbs_step_cases d arr l r obs with ⟨-, -, a1, -, a3, -⟩ | ⟨-, -, -, a3, -⟩
  · obtain ⟨b1, -, b3, -⟩ := dbsS2_fields (dbView r) obs
    rw [a1, a3, b1, b3]
    exact dbs_read_mx _ _ _ _ _
  · left; rw [a3]; exact le_max_left _ _

/-- Convergecast step: before the cutoff (`h1`), at home (`h0`) with a level
(`hl`) and at a convergecast offset (`hj`, `2 * dbDeg + 1` or `2 * dbDeg + 3`),
an unstopped agent (`hs`) has its next `mx` set to exactly
`max (dbView r).mx (dbChildMax obs)`, the maximum of its own `mx` and the
deepest `mx` among away agents observed in `obs`. -/
theorem dbs_step_conv (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h1 : ¬ dbCut (dbView r).info ≤ (dbView r).clk) (hs : (dbView r).stop = false)
    (h0 : (dbView r).away = 0) (hl : (dbView r).lev ≠ 0)
    (hj : (dbView r).clk % dbPer (dbView r).info = 2 * dbDeg (dbView r).info + 1 ∨
      (dbView r).clk % dbPer (dbView r).info = 2 * dbDeg (dbView r).info + 3) :
    (dbView (dbStep d arr l r obs).1).mx = max (dbView r).mx (dbChildMax obs) := by
  exact db_step_conv_common dbsS2 (fun s obs => (dbsS2_fields s obs).2.2.1) dbs_step_cases
    d arr l r obs h1 hs h0 hl hj

/-- An unstopped agent (`hs`) seeing no stopped agent in `obs` (`h`) stays
unstopped after one `dbStep`, provided the current offset is not the last
offset of a phase (`hj`), so the root's decision in `dbsS2` cannot set
`stop`. In the frozen case `stop` is unchanged from `hs`. -/
theorem dbs_step_stop (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (hs : (dbView r).stop = false) (h : ∀ p ∈ obs, (dbView p.2).stop = false)
    (hj : (dbView r).clk % dbPer (dbView r).info ≠ dbPer (dbView r).info - 1) :
    (dbView (dbStep d arr l r obs).1).stop = false := by
  rcases dbs_step_cases d arr l r obs with ⟨-, -, -, -, -, a4⟩ | ⟨-, -, -, -, a4⟩
  · obtain ⟨-, -, -, b4⟩ := dbsS2_fields (dbView r) obs
    rw [a4, b4 hj]
    exact dbs_read_stop _ _ _ _ _ hs h
  · rw [a4, hs]

/-- `dbGo` depends on a state only through its `lev` and `par` fields: states
with the same `lev` (`h1`) and `par` (`h2`) give the same port decision, for
the same degree `d`, degree bound `dg`, offset `j` and phase `ph`. -/
theorem dbs_go_congr (d dg j ph : ℕ) (s t : DbState) (h1 : s.lev = t.lev) (h2 : s.par = t.par) :
    dbGo d dg j ph s = dbGo d dg j ph t := by
  simp only [dbGo, h1, h2]

/-- The move of an active, unstopped, home agent (`h1`: before the cutoff;
`hs`; `h0`: `away = 0`) with a level (`hl`), when the move still fits before
the cutoff (`hR`: `clk + 2 ≤ dbCut`). The decision is read from `dbView r`
itself, not the post-read state, because `dbRead` preserves `lev` and `par`
here. If `dbGo` returns `none`, the agent stays (`away = 0`); if it returns
`some q`, the agent leaves by `q` and its new `away` is nonzero. -/
theorem dbs_step_go (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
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
def dbsOut (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ) (i : Fin w.team) :
    ℕ × Option ℕ :=
  dbStep (w.G.degree (dbRun w info t i).1)
    (fun q => if h : q < w.D then (w.G.rev (dbRun w info t i).1 ⟨q, h⟩).val else 0)
    (w.labels i) (dbRun w info t i).2 (absObs w (dbRun w info t) i)

/-- The state of agent `i` after one round of `dbRun` is exactly the view of
the first component of its rule output `dbsOut w info t i` in round `t`. -/
theorem dbs_st_succ (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ)
    (i : Fin w.team) : dbSt w info (t + 1) i = dbView (dbsOut w info t i).1 := rfl

/-- If agent `i`'s rule output in round `t` is `some q` (`hq`) and `q` is a
valid port (`hqD`: below the port bound `w.D`; `hqd`: below the degree of the
current node), then in round `t + 1` the agent is at the neighbour reached
through port `q` from its current node. -/
theorem dbs_loc_some (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ)
    (i : Fin w.team) (q : ℕ) (hq : (dbsOut w info t i).2 = some q) (hqD : q < w.D)
    (hqd : q < w.G.degree (dbRun w info t i).1) :
    (dbRun w info (t + 1) i).1 = w.G.nbr (dbRun w info t i).1 ⟨q, hqD⟩ := by
  show (absNext dbStep w (dbRun w info t) i).1 = _
  unfold dbsOut at hq
  simp only [absNext]
  rw [hq]
  simp only [hqD, hqd, and_self, ↓reduceDIte]

/-- If agent `i`'s rule output in round `t` is `none` (`hq`), the agent stays
at its current node in round `t + 1`. -/
theorem dbs_loc_none (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ)
    (i : Fin w.team) (hq : (dbsOut w info t i).2 = none) :
    (dbRun w info (t + 1) i).1 = (dbRun w info t i).1 := by
  show (absNext dbStep w (dbRun w info t) i).1 = _
  unfold dbsOut at hq
  simp only [absNext]
  rw [hq]

/-- Every observation `p` in `absObs w c i` comes from some other agent `j`
(`j ≠ i`) co-located with `i` (`(c j).1 = (c i).1`), and `p` is that agent's
label together with its record: `p = (w.labels j, (c j).2)`. -/
theorem dbs_obs_mem {w : GraphAgentInstance} {c : Fin w.team → Fin w.n × ℕ} {i : Fin w.team}
    {p : ℕ × ℕ} (hp : p ∈ absObs w c i) :
    ∃ j, j ≠ i ∧ (c j).1 = (c i).1 ∧ p = (w.labels j, (c j).2) := by
  simp only [absObs, Multiset.mem_map, Finset.mem_val, Finset.mem_filter] at hp
  obtain ⟨j, ⟨-, hj, hl⟩, rfl⟩ := hp
  exact ⟨j, hj, hl, rfl⟩

/-- The converse of `dbs_obs_mem`: if `j ≠ i` (`hj`) and `j` is co-located
with `i` in `c` (`hl`), then `j`'s label and record occur in
`absObs w c i`. -/
theorem dbs_obs_in {w : GraphAgentInstance} (c : Fin w.team → Fin w.n × ℕ) {i j : Fin w.team}
    (hj : j ≠ i) (hl : (c j).1 = (c i).1) : (w.labels j, (c j).2) ∈ absObs w c i :=
  Multiset.mem_map.2 ⟨j, (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, hl⟩ :
    j ∈ Finset.univ.filter (fun j => j ≠ i ∧ (c j).1 = (c i).1)), rfl⟩

/-- If every observed agent's `mx` is at most `B` (`h`), then
`dbChildMax obs`, the supremum of `mx` over the away agents in `obs`, is
at most `B`. -/
theorem dbs_childMax_le (obs : Multiset (ℕ × ℕ)) (B : ℕ) (h : ∀ p ∈ obs, (dbView p.2).mx ≤ B) :
    dbChildMax obs ≤ B :=
  Multiset.sup_le.2 fun b hb => by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hb
    exact h p (Multiset.mem_of_mem_filter hp)

/-- An away agent (`ha`: `(dbView p.2).away ≠ 0`) observed in `obs` (`hp`)
contributes its `mx` to the supremum defining `dbChildMax`, so its `mx` is
at most `dbChildMax obs`. -/
theorem dbs_le_childMax {obs : Multiset (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ obs)
    (ha : (dbView p.2).away ≠ 0) : (dbView p.2).mx ≤ dbChildMax obs :=
  Multiset.le_sup (Multiset.mem_map_of_mem _ (Multiset.mem_filter.2 ⟨hp, ha⟩))

theorem dbs_conv' (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ)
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
  dbs_step_conv _ _ _ _ _ h1 hs h0 hl hj

theorem dbs_go' (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ)
    (i : Fin w.team)
    (h1 : ¬ dbCut (dbSt w info t i).info ≤ (dbSt w info t i).clk)
    (hs : (dbSt w info t i).stop = false) (h0 : (dbSt w info t i).away = 0)
    (hl : (dbSt w info t i).lev ≠ 0)
    (hR : (dbSt w info t i).clk + 2 ≤ dbCut (dbSt w info t i).info) :
    (dbGo (w.G.degree (dbRun w info t i).1) (dbDeg (dbSt w info t i).info)
        ((dbSt w info t i).clk % dbPer (dbSt w info t i).info)
        ((dbSt w info t i).clk / dbPer (dbSt w info t i).info) (dbSt w info t i) = none →
      (dbsOut w info t i).2 = none ∧ (dbSt w info (t + 1) i).away = 0) ∧
    (∀ q, dbGo (w.G.degree (dbRun w info t i).1) (dbDeg (dbSt w info t i).info)
        ((dbSt w info t i).clk % dbPer (dbSt w info t i).info)
        ((dbSt w info t i).clk / dbPer (dbSt w info t i).info) (dbSt w info t i) = some q →
      (dbsOut w info t i).2 = some q ∧ (dbSt w info (t + 1) i).away ≠ 0) :=
  dbs_step_go _ _ _ _ _ h1 hs h0 hl hR

theorem dbs_read_stop_mono (dg j ph : ℕ) (s : DbState) (obs : Multiset (ℕ × ℕ))
    (h : s.stop = true) : (dbRead dg j ph s obs).stop = true := by
  unfold dbRead
  split_ifs <;> simp [h]

theorem dbs_read_stop_cases (dg j ph : ℕ) (s : DbState) (obs : Multiset (ℕ × ℕ))
    (h : (dbRead dg j ph s obs).stop = true) :
    s.stop = true ∨ (s.away ≠ 0 ∧ (j = 2 * dg + 1 ∨ j = 2 * dg + 3) ∧ dbSeesStop obs = true) := by
  unfold dbRead at h
  by_cases h0 : s.away = 0
  · rw [ite_eq_left h0] at h
    left
    split_ifs at h <;> exact h
  · rw [ite_eq_right h0] at h
    by_cases hj : j = 2 * dg + 1 ∨ j = 2 * dg + 3
    · rw [ite_eq_left hj] at h
      have h' : s.stop = true ∨ dbSeesStop obs = true := by simpa using h
      rcases h' with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h0, hj, h'⟩
    · rw [ite_eq_right hj] at h
      exact Or.inl h

theorem dbsS2_stop_mono (s : DbState) (obs : Multiset (ℕ × ℕ))
    (h : (dbRead (dbDeg s.info) (s.clk % dbPer s.info) (s.clk / dbPer s.info) s obs).stop = true) :
    (dbsS2 s obs).stop = true := by
  unfold dbsS2
  split_ifs
  · simp [h]
  · exact h

theorem dbsS2_stop_cases (s : DbState) (obs : Multiset (ℕ × ℕ)) (h : (dbsS2 s obs).stop = true) :
    (dbRead (dbDeg s.info) (s.clk % dbPer s.info) (s.clk / dbPer s.info) s obs).stop = true ∨
      (s.clk % dbPer s.info = dbPer s.info - 1 ∧
        dbRootStop (dbPer s.info) (dbCut s.info) (s.clk / dbPer s.info)
          (dbRead (dbDeg s.info) (s.clk % dbPer s.info) (s.clk / dbPer s.info) s obs) = true) := by
  unfold dbsS2 at h
  split_ifs at h with hj
  · by_cases hr : dbRootStop (dbPer s.info) (dbCut s.info) (s.clk / dbPer s.info)
        (dbRead (dbDeg s.info) (s.clk % dbPer s.info) (s.clk / dbPer s.info) s obs) = true
    · exact Or.inr ⟨hj, hr⟩
    · left
      rw [Bool.not_eq_true] at hr
      simpa [hr] using h
  · exact Or.inl h

theorem dbs_step_stop_mono (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h : (dbView r).stop = true) : (dbView (dbStep d arr l r obs).1).stop = true := by
  rcases dbs_step_cases d arr l r obs with ⟨-, -, -, -, -, a4⟩ | ⟨-, -, -, -, a4⟩
  · rw [a4]; exact dbsS2_stop_mono _ _ (dbs_read_stop_mono _ _ _ _ _ h)
  · rw [a4]; exact h

theorem dbs_step_stop_cases (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h : (dbView (dbStep d arr l r obs).1).stop = true) :
    (dbView r).stop = true ∨
      ((dbView r).away ≠ 0 ∧
        ((dbView r).clk % dbPer (dbView r).info = 2 * dbDeg (dbView r).info + 1 ∨
          (dbView r).clk % dbPer (dbView r).info = 2 * dbDeg (dbView r).info + 3) ∧
        dbSeesStop obs = true) ∨
      ((dbView r).clk % dbPer (dbView r).info = dbPer (dbView r).info - 1 ∧
        (dbView (dbStep d arr l r obs).1).lev = 1 ∧
        2 * (dbView (dbStep d arr l r obs).1).mx + 1 ≤ (dbView r).clk / dbPer (dbView r).info ∧
        ((dbView r).clk / dbPer (dbView r).info + 1 + (dbView (dbStep d arr l r obs).1).mx) *
          dbPer (dbView r).info ≤ dbCut (dbView r).info) := by
  rcases dbs_step_cases d arr l r obs with ⟨-, -, a1, -, a3, a4⟩ | ⟨-, -, -, -, a4⟩
  · rw [a4] at h
    obtain ⟨b1, -, b3, -⟩ := dbsS2_fields (dbView r) obs
    rcases dbsS2_stop_cases _ _ h with h | ⟨hj, h⟩
    · rcases dbs_read_stop_cases _ _ _ _ _ h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · right; right
      unfold dbRootStop at h
      rw [decide_eq_true_eq] at h
      obtain ⟨h1, h2, h3⟩ := h
      rw [a1, b1, a3, b3]
      exact ⟨hj, h1, h2, h3⟩
  · rw [a4] at h; exact Or.inl h

theorem dbs_step_root (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h1 : ¬ dbCut (dbView r).info ≤ (dbView r).clk) (hs : (dbView r).stop = false)
    (hj : (dbView r).clk % dbPer (dbView r).info = dbPer (dbView r).info - 1)
    (hl : (dbView (dbStep d arr l r obs).1).lev = 1)
    (hm : 2 * (dbView (dbStep d arr l r obs).1).mx + 1 ≤ (dbView r).clk / dbPer (dbView r).info)
    (hR : ((dbView r).clk / dbPer (dbView r).info + 1 + (dbView (dbStep d arr l r obs).1).mx) *
          dbPer (dbView r).info ≤ dbCut (dbView r).info) :
    (dbView (dbStep d arr l r obs).1).stop = true := by
  rcases dbs_step_cases d arr l r obs with ⟨-, -, a1, -, a3, a4⟩ | ⟨hc, -⟩
  · obtain ⟨b1, -, b3, -⟩ := dbsS2_fields (dbView r) obs
    rw [a1, b1] at hl
    rw [a3, b3] at hm hR
    rw [a4]
    have hr : dbRootStop (dbPer (dbView r).info) (dbCut (dbView r).info)
        ((dbView r).clk / dbPer (dbView r).info)
        (dbRead (dbDeg (dbView r).info) ((dbView r).clk % dbPer (dbView r).info)
          ((dbView r).clk / dbPer (dbView r).info) (dbView r) obs) = true := by
      unfold dbRootStop
      exact decide_eq_true ⟨hl, hm, hR⟩
    unfold dbsS2
    rw [ite_eq_left hj]
    simp only [hr, Bool.or_true]
  · rcases hc with hc | hc
    · exact absurd hc h1
    · rw [hs] at hc; exact absurd hc.1 (by decide)

theorem dbs_step_visit (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h1 : ¬ dbCut (dbView r).info ≤ (dbView r).clk) (ha : (dbView r).away ≠ 0)
    (hj : (dbView r).clk % dbPer (dbView r).info = 2 * dbDeg (dbView r).info + 1 ∨
      (dbView r).clk % dbPer (dbView r).info = 2 * dbDeg (dbView r).info + 3)
    (hsee : dbSeesStop obs = true) : (dbView (dbStep d arr l r obs).1).stop = true := by
  rcases dbs_step_cases d arr l r obs with ⟨-, -, -, -, -, a4⟩ | ⟨hc, -⟩
  · rw [a4]
    apply dbsS2_stop_mono
    unfold dbRead
    rw [ite_eq_right ha, ite_eq_left hj]
    simp [hsee]
  · rcases hc with hc | hc
    · exact absurd hc h1
    · exact absurd hc.2 ha

theorem dbs_step_home (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (hs : (dbView r).stop = true) (h0 : (dbView r).away = 0) :
    (dbStep d arr l r obs).2 = none ∧ (dbView (dbStep d arr l r obs).1).away = 0 := by
  by_cases hc : dbCut (dbView r).info ≤ (dbView r).clk
  · rw [dbStep_frozen _ _ _ _ _ hc]; exact ⟨rfl, h0⟩
  · unfold dbStep
    dsimp only
    rw [ite_eq_right hc, ite_eq_left ⟨hs, h0⟩]
    refine ⟨rfl, ?_⟩
    simp [dbView_dbCode, h0]

theorem dbs_seesStop_of_mem {obs : Multiset (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ obs)
    (h0 : (dbView p.2).away = 0) (hs : (dbView p.2).stop = true) : dbSeesStop obs = true := by
  unfold dbSeesStop
  have hm : p ∈ obs.filter (fun p => (dbView p.2).away = 0 ∧ (dbView p.2).stop = true) :=
    Multiset.mem_filter.2 ⟨hp, h0, hs⟩
  exact decide_eq_true (fun hz => by rw [hz] at hm; simp at hm)

theorem dbs_seesStop_mem {obs : Multiset (ℕ × ℕ)} (h : dbSeesStop obs = true) :
    ∃ p ∈ obs, (dbView p.2).away = 0 ∧ (dbView p.2).stop = true := by
  unfold dbSeesStop at h
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero (of_decide_eq_true h)
  exact ⟨p, Multiset.mem_of_mem_filter hp, (Multiset.mem_filter.1 hp).2⟩

theorem dbs_mono' (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ)
    (i : Fin w.team) (h : (dbSt w info t i).stop = true) : (dbSt w info (t + 1) i).stop = true :=
  dbs_step_stop_mono (w.G.degree (dbRun w info t i).1)
    (fun q => if h : q < w.D then (w.G.rev (dbRun w info t i).1 ⟨q, h⟩).val else 0)
    (w.labels i) (dbRun w info t i).2 (absObs w (dbRun w info t) i) h

theorem dbs_stop_cases' (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ)
    (i : Fin w.team) (h : (dbSt w info (t + 1) i).stop = true) :
    (dbSt w info t i).stop = true ∨
      ((dbSt w info t i).away ≠ 0 ∧
        ((dbSt w info t i).clk % dbPer (dbSt w info t i).info =
            2 * dbDeg (dbSt w info t i).info + 1 ∨
          (dbSt w info t i).clk % dbPer (dbSt w info t i).info =
            2 * dbDeg (dbSt w info t i).info + 3) ∧
        dbSeesStop (absObs w (dbRun w info t) i) = true) ∨
      ((dbSt w info t i).clk % dbPer (dbSt w info t i).info = dbPer (dbSt w info t i).info - 1 ∧
        (dbSt w info (t + 1) i).lev = 1 ∧
        2 * (dbSt w info (t + 1) i).mx + 1 ≤ (dbSt w info t i).clk / dbPer (dbSt w info t i).info ∧
        ((dbSt w info t i).clk / dbPer (dbSt w info t i).info + 1 + (dbSt w info (t + 1) i).mx) *
          dbPer (dbSt w info t i).info ≤ dbCut (dbSt w info t i).info) :=
  dbs_step_stop_cases (w.G.degree (dbRun w info t i).1)
    (fun q => if h : q < w.D then (w.G.rev (dbRun w info t i).1 ⟨q, h⟩).val else 0)
    (w.labels i) (dbRun w info t i).2 (absObs w (dbRun w info t) i) h

theorem dbs_root' (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ)
    (i : Fin w.team)
    (h1 : ¬ dbCut (dbSt w info t i).info ≤ (dbSt w info t i).clk)
    (hs : (dbSt w info t i).stop = false)
    (hj : (dbSt w info t i).clk % dbPer (dbSt w info t i).info = dbPer (dbSt w info t i).info - 1)
    (hl : (dbSt w info (t + 1) i).lev = 1)
    (hm : 2 * (dbSt w info (t + 1) i).mx + 1 ≤ (dbSt w info t i).clk / dbPer (dbSt w info t i).info)
    (hR : ((dbSt w info t i).clk / dbPer (dbSt w info t i).info + 1 + (dbSt w info (t + 1) i).mx) *
          dbPer (dbSt w info t i).info ≤ dbCut (dbSt w info t i).info) :
    (dbSt w info (t + 1) i).stop = true :=
  dbs_step_root (w.G.degree (dbRun w info t i).1)
    (fun q => if h : q < w.D then (w.G.rev (dbRun w info t i).1 ⟨q, h⟩).val else 0)
    (w.labels i) (dbRun w info t i).2 (absObs w (dbRun w info t) i) h1 hs hj hl hm hR

theorem dbs_visit' (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ)
    (i : Fin w.team)
    (h1 : ¬ dbCut (dbSt w info t i).info ≤ (dbSt w info t i).clk)
    (ha : (dbSt w info t i).away ≠ 0)
    (hj : (dbSt w info t i).clk % dbPer (dbSt w info t i).info =
        2 * dbDeg (dbSt w info t i).info + 1 ∨
      (dbSt w info t i).clk % dbPer (dbSt w info t i).info = 2 * dbDeg (dbSt w info t i).info + 3)
    (hsee : dbSeesStop (absObs w (dbRun w info t) i) = true) :
    (dbSt w info (t + 1) i).stop = true :=
  dbs_step_visit (w.G.degree (dbRun w info t i).1)
    (fun q => if h : q < w.D then (w.G.rev (dbRun w info t i).1 ⟨q, h⟩).val else 0)
    (w.labels i) (dbRun w info t i).2 (absObs w (dbRun w info t) i) h1 ha hj hsee

theorem dbs_home' (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ)
    (i : Fin w.team) (hs : (dbSt w info t i).stop = true) (h0 : (dbSt w info t i).away = 0) :
    (dbsOut w info t i).2 = none ∧ (dbSt w info (t + 1) i).away = 0 :=
  dbs_step_home (w.G.degree (dbRun w info t i).1)
    (fun q => if h : q < w.D then (w.G.rev (dbRun w info t i).1 ⟨q, h⟩).val else 0)
    (w.labels i) (dbRun w info t i).2 (absObs w (dbRun w info t) i) hs h0

/-- A node at distance `k + 1` has a neighbour at distance `k`. -/
theorem dbs_pred {V : Type} {G : SimpleGraph V} (hc : G.Connected) (r u : V) (k : ℕ)
    (h : G.dist r u = k + 1) : ∃ v, G.Adj v u ∧ G.dist r v = k := by
  exact MobilityMatters.Survey.BfsAgents.Shared.dist_pred hc r u k h

/-- **One phase, stop flags**: the root's decision and the stop broadcast of phase `k`. -/
theorem db_stepStop (hS : DbShape) : DbStepStop := by
  intro w hw info hpost i₀ _hlead k hkR hinv hlev1 hmx1
  obtain ⟨hlev0, hmx0, hstop0⟩ := hinv
  obtain ⟨⟨-, -, -, -, hinj, hc, -⟩, hteam⟩ := id hw
  have hbij : Function.Bijective w.start :=
    (Fintype.bijective_iff_injective_and_card w.start).2 ⟨hinj, by simp [hteam]⟩
  obtain ⟨-, hsz, hed, ⟨dg, hdg, -, -, -⟩, -⟩ := id hpost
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
  -- an agent with a level keeps it and its parent port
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
      obtain ⟨g1, g2, g3⟩ := dbs_step_levne _ _ _ _ _ hne
      exact ⟨g1.trans h1, g2.trans h2, h3.trans g3⟩
  -- stop flags are never reset
  have hmono : ∀ i t m, (dbSt w info t i).stop = true → (dbSt w info (t + m) i).stop = true := by
    intro i t m h
    induction m with
    | zero => exact h
    | succ m ih => rw [← Nat.add_assoc]; exact dbs_mono' w info (t + m) i ih
  have hdle : ∀ i, dbDist w i₀ i ≤ e := fun i =>
    Finset.le_sup (f := fun i => dbDist w i₀ i) (Finset.mem_univ i)
  -- graph facts
  have hdist0 : ∀ i, dbDist w i₀ i = 0 → i = i₀ := fun i h => by
    unfold dbDist at h
    exact (hinj (hc.dist_eq_zero_iff.1 h)).symm
  have hadjd : ∀ u v : Fin w.n, w.H.Adj u v →
      w.H.dist (w.start i₀) v ≤ w.H.dist (w.start i₀) u + 1 := fun u v h => by
    have t1 := hc.dist_triangle (u := w.start i₀) (v := u) (w := v)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr h] at t1
    exact t1
  obtain ⟨xe, -, hxe⟩ :=
    Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ _⟩ (fun i => dbDist w i₀ i)
  have hxe' : dbDist w i₀ xe = e := hxe.symm
  have hall : ∀ n, n ≤ e → ∃ x, dbDist w i₀ x = e - n := by
    intro n
    induction n with
    | zero => intro _; exact ⟨xe, by omega⟩
    | succ n ih =>
      intro hn
      obtain ⟨x, hx⟩ := ih (by omega)
      obtain ⟨v, -, hv⟩ := dbs_pred hc (w.start i₀) (w.start x) (e - (n + 1))
        (by unfold dbDist at hx; rw [hx]; omega)
      obtain ⟨y, rfl⟩ := hbij.2 v
      exact ⟨y, hv⟩
  -- the root's knowledge at the end of the phase
  have hrootLo : 2 * e ≤ k + 1 → e ≤ (dbSt w info ((k + 1) * L) i₀).mx := fun h => by
    rcases Nat.eq_zero_or_pos e with he | he
    · omega
    obtain ⟨y, hy, hymx⟩ := hmx1.2 xe 0 (by omega) (Nat.zero_le _) (by omega)
    rw [hdist0 y hy] at hymx
    have h' : dbDist w i₀ xe ≤ (dbSt w info ((k + 1) * L) i₀).mx := hymx
    omega
  have hrootEq : 2 * (dbSt w info ((k + 1) * L) i₀).mx + 1 ≤ k →
      (dbSt w info ((k + 1) * L) i₀).mx = e := fun h => by
    by_contra hne
    have hlt : (dbSt w info ((k + 1) * L) i₀).mx < e := lt_of_le_of_ne (hmx1.1 i₀) hne
    obtain ⟨x, hx⟩ := hall (e - ((dbSt w info ((k + 1) * L) i₀).mx + 1)) (by omega)
    obtain ⟨y, hy, hymx⟩ := hmx1.2 x 0 (by omega) (Nat.zero_le _) (by omega)
    rw [hdist0 y hy] at hymx
    have h' : dbDist w i₀ x ≤ (dbSt w info ((k + 1) * L) i₀).mx := hymx
    omega
  -- shape facts
  have hhome_even : ∀ j i, j < L → j % 2 = 0 →
      (dbSt w info (k * L + j) i).away = 0 ∧ (dbRun w info (k * L + j) i).1 = w.start i :=
    fun j i hj hj2 => by
      rcases (hS w hw info hpost (k * L + j) i).2.2.2 with h | ⟨h, -⟩
      · exact h
      · rw [hLi, (hmod j hj).1] at h; omega
  have hhome0 : ∀ t i, (dbSt w info t i).away = 0 → (dbRun w info t i).1 = w.start i :=
    fun t i h => by
      rcases (hS w hw info hpost t i).2.2.2 with h' | ⟨-, -, q, hq, ha, -⟩
      · exact h'.2
      · rw [h] at ha; omega
  have hvis : ∀ t i, (dbSt w info t i).away ≠ 0 →
      ∃ u : Fin w.n, (dbRun w info t i).1 = u ∧ w.H.Adj u (w.start i) := fun t i h => by
    rcases (hS w hw info hpost t i).2.2.2 with h' | ⟨-, -, q, hq, -, hqd, hnb⟩
    · exact absurd h'.1 h
    · exact ⟨_, rfl, (w.compat _ _).2 ⟨⟨q, hq⟩, hqd, hnb⟩⟩
  -- no early stop: the stop time in half-phases is `4e + 4 + d`
  have hUp : ∀ j, j ≤ L → ∀ i, (dbSt w info (k * L + j) i).stop = true →
      (3 * e + 2) * L ≤ R ∧
        4 * e + 4 + dbDist w i₀ i ≤ 2 * k + min 1 (j - (2 * dg + 1)) + min 1 (j + 1 - L) := by
    intro j
    induction j with
    | zero =>
      intro _ i h
      rw [Nat.add_zero, hstop0 i, decide_eq_true_eq] at h
      obtain ⟨hF, h2⟩ := h
      exact ⟨hF, by omega⟩
    | succ j ih =>
      intro hj i h
      have ih' := ih (by omega)
      have hlt : k * L + j < R := by omega
      rw [← Nat.add_assoc] at h
      rcases dbs_stop_cases' w info (k * L + j) i h with h1 | ⟨ha, hj', hsee⟩ | ⟨hj', hl, hm, hR'⟩
      · obtain ⟨hF, h2⟩ := ih' i h1
        exact ⟨hF, by omega⟩
      · obtain ⟨p, hp, hp0, hps⟩ := dbs_seesStop_mem hsee
        obtain ⟨z, -, hzl, rfl⟩ := dbs_obs_mem hp
        obtain ⟨hF, h2⟩ := ih' z hps
        obtain ⟨u, hu, hadj⟩ := hvis _ i ha
        have hz := hhome0 (k * L + j) z hp0
        rw [hz, hu] at hzl
        have hd := hadjd _ _ hadj
        rw [← hzl] at hd
        change dbDist w i₀ i ≤ dbDist w i₀ z + 1 at hd
        rw [hclk _ i hlt, hper, hdgi, (hmod j (by omega)).1] at hj'
        exact ⟨hF, by omega⟩
      · rw [hclk _ i hlt, hper, (hmod j (by omega)).1] at hj'
        rw [hclk _ i hlt, hper, (hmod j (by omega)).2] at hm
        rw [hclk _ i hlt, hper, (hmod j (by omega)).2, hcut] at hR'
        have ht : k * L + j + 1 = (k + 1) * L := by rw [hKL]; omega
        rw [ht] at hl hm hR'
        have hd0 : dbDist w i₀ i = 0 := by
          have h3 := (hlev1 i).1
          rw [hl] at h3
          split_ifs at h3
          omega
        have hi := hdist0 i hd0
        rw [hi] at hm hR'
        have hme := hrootEq hm
        rw [hme] at hm hR'
        exact ⟨le_trans (Nat.mul_le_mul_right _ (by omega)) hR', by omega⟩
  -- a stopped agent at home (even offset) stays stopped and home
  have hSH : ∀ j i, j < L → j % 2 = 0 → (dbSt w info (k * L + j) i).stop = true →
      (dbSt w info (k * L + j + 1) i).stop = true ∧ (dbSt w info (k * L + j + 1) i).away = 0 :=
    fun j i hj hj2 hs =>
      ⟨dbs_mono' w info _ i hs, (dbs_home' w info (k * L + j) i hs (hhome_even j i hj hj2).1).2⟩
  -- a child visits its parent and reads its stop flag
  have hV : ∀ y o, ((o = 2 * dg ∧ dbDist w i₀ y % 2 = 1) ∨
        (o = 2 * dg + 2 ∧ dbDist w i₀ y % 2 = 0)) →
      1 ≤ dbDist w i₀ y → dbDist w i₀ y ≤ k →
      (∀ z, dbDist w i₀ z + 1 = dbDist w i₀ y →
        (dbSt w info (k * L + o + 1) z).stop = true ∧ (dbSt w info (k * L + o + 1) z).away = 0) →
      (dbSt w info (k * L + o + 1 + 1) y).stop = true := by
    intro y o ho hy1 hyk hpar
    have ho2 : o % 2 = 0 := by omega
    by_cases hys : (dbSt w info (k * L + o) y).stop = true
    · have := hmono y (k * L + o) 2 hys
      rwa [show k * L + o + 2 = k * L + o + 1 + 1 by omega] at this
    have hys' : (dbSt w info (k * L + o) y).stop = false := by simpa using hys
    have hyl : (dbSt w info (k * L) y).lev = dbDist w i₀ y + 1 := by
      rw [(hlev0 y).1, ite_eq_left hyk]
    obtain ⟨hp, hpd, hpdist⟩ := (hlev0 y).2 hy1 hyk
    obtain ⟨z, hz⟩ := hbij.2 (w.G.nbr (w.start y) ⟨_, hp⟩)
    have hzd : dbDist w i₀ z + 1 = dbDist w i₀ y := by
      unfold dbDist; rw [hz]; exact hpdist
    obtain ⟨hy1', hy2', -⟩ := hM y (k * L) o (by rw [hyl]; omega)
    have hmo := hmod o (by omega)
    have hmo1 := hmod (o + 1) (by omega)
    rw [← Nat.add_assoc] at hmo1
    have hhy := hhome_even o y (by omega) ho2
    have hgo : dbGo (w.G.degree (w.start y)) dg o k (dbSt w info (k * L + o) y) =
        some (dbSt w info (k * L + o) y).par := by
      rcases ho with ⟨rfl, hpar2⟩ | ⟨rfl, hpar2⟩
      · unfold dbGo
        rw [hy1', hyl, ite_eq_right (by omega),
          ite_eq_left ⟨rfl, by omega, by omega, by rw [hy2']; exact hpd⟩]
      · unfold dbGo
        rw [hy1', hyl, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left ⟨rfl, by omega, by omega, by rw [hy2']; exact hpd⟩]
    have hF : ¬ dbCut (dbSt w info (k * L + o) y).info ≤ (dbSt w info (k * L + o) y).clk := by
      rw [hcut, hclk (k * L + o) y (by omega)]; omega
    have hR2 : (dbSt w info (k * L + o) y).clk + 2 ≤ dbCut (dbSt w info (k * L + o) y).info := by
      rw [hcut, hclk (k * L + o) y (by omega)]; omega
    have hG : dbGo (w.G.degree (dbRun w info (k * L + o) y).1)
        (dbDeg (dbSt w info (k * L + o) y).info)
        ((dbSt w info (k * L + o) y).clk % dbPer (dbSt w info (k * L + o) y).info)
        ((dbSt w info (k * L + o) y).clk / dbPer (dbSt w info (k * L + o) y).info)
        (dbSt w info (k * L + o) y) = some (dbSt w info (k * L + o) y).par := by
      rw [hclk (k * L + o) y (by omega), hper, hdgi, hmo.1, hmo.2, hhy.2]; exact hgo
    have hyl' : (dbSt w info (k * L + o) y).lev ≠ 0 := by rw [hy1', hyl]; omega
    obtain ⟨-, hgo'⟩ := dbs_go' w info (k * L + o) y hF hys' hhy.1 hyl' hR2
    obtain ⟨hq, hya⟩ := hgo' _ hG
    have hpar' : (dbSt w info (k * L + o) y).par < w.D := by rw [hy2']; exact hp
    have hloc := dbs_loc_some w info (k * L + o) y _ hq hpar'
      (by rw [hhy.2, hy2']; exact hpd)
    have hu : (⟨(dbSt w info (k * L + o) y).par, hpar'⟩ : Fin w.D) = ⟨_, hp⟩ := Fin.ext hy2'
    rw [hhy.2, hu, ← hz] at hloc
    obtain ⟨hzs, hza⟩ := hpar z hzd
    have hzloc := hhome0 _ z hza
    have hzy : z ≠ y := fun h => by rw [h] at hzd; omega
    have hin := dbs_obs_in (dbRun w info (k * L + o + 1)) hzy (hzloc.trans hloc.symm)
    have hsee := dbs_seesStop_of_mem hin hza hzs
    exact dbs_visit' w info (k * L + o + 1) y
      (by rw [hcut, hclk (k * L + o + 1) y (by omega)]; omega) hya
      (by rw [hclk (k * L + o + 1) y (by omega), hper, hdgi, hmo1.1]; omega) hsee
  -- stops on time
  have hDown : ∀ i, (3 * e + 2) * L ≤ R → 2 * e + 2 + (dbDist w i₀ i + 1) / 2 ≤ k + 1 →
      (dbSt w info ((k + 1) * L) i).stop = true := by
    intro i hF hi
    have h0 : ∀ z, 2 * e + 2 + (dbDist w i₀ z + 1) / 2 ≤ k → (dbSt w info (k * L) z).stop = true :=
      fun z hz => by rw [hstop0 z, decide_eq_true_eq]; exact ⟨hF, hz⟩
    rw [hKL]
    by_cases hik : 2 * e + 2 + (dbDist w i₀ i + 1) / 2 ≤ k
    · exact hmono i (k * L) L (h0 i hik)
    have hdi := hdle i
    rcases Nat.eq_zero_or_pos (dbDist w i₀ i) with hd | hd
    · -- the root decides at the last offset of phase `2e + 1`
      have hi0 := hdist0 i hd
      have hke : k = 2 * e + 1 := by omega
      have ht : k * L + L = k * L + (L - 1) + 1 := by omega
      rw [ht]
      by_cases hs : (dbSt w info (k * L + (L - 1)) i).stop = true
      · exact dbs_mono' w info _ i hs
      have hs' : (dbSt w info (k * L + (L - 1)) i).stop = false := by simpa using hs
      have hlt : k * L + (L - 1) < R := by omega
      have hmo := hmod (L - 1) (by omega)
      have hlev : (dbSt w info (k * L + (L - 1) + 1) i).lev = 1 := by
        rw [← ht, ← hKL, (hlev1 i).1, ite_eq_left (by omega), hd]
      have hmxe : (dbSt w info (k * L + (L - 1) + 1) i).mx = e := by
        rw [← ht, ← hKL, hi0]
        exact le_antisymm (hmx1.1 i₀) (hrootLo (by omega))
      exact dbs_root' w info (k * L + (L - 1)) i (by rw [hcut, hclk _ i hlt]; omega) hs'
        (by rw [hclk _ i hlt, hper, hmo.1]) hlev
        (by rw [hclk _ i hlt, hper, hmo.2, hmxe]; omega)
        (by
          rw [hclk _ i hlt, hper, hmo.2, hcut, hmxe]
          exact le_trans (Nat.mul_le_mul_right _ (by omega)) hF)
    have hdk : dbDist w i₀ i ≤ k := by omega
    by_cases hpar : dbDist w i₀ i % 2 = 1
    · -- odd distance: visit the parent (stopped since `k λ`) at offset `2dg`
      have hst := hV i (2 * dg) (Or.inl ⟨rfl, hpar⟩) hd hdk (fun z hz => by
        have hzs := h0 z (by omega)
        exact hSH (2 * dg) z (by omega) (by omega) (hmono z (k * L) (2 * dg) hzs))
      have := hmono i _ (L - (2 * dg + 2)) hst
      rwa [show k * L + 2 * dg + 1 + 1 + (L - (2 * dg + 2)) = k * L + L by omega] at this
    · -- even distance `≥ 2`: the parent is stopped at offset `2dg + 2`, visited at `2dg + 2`
      have hst := hV i (2 * dg + 2) (Or.inr ⟨rfl, by omega⟩) hd hdk (fun z hz => by
        have hz1 : 1 ≤ dbDist w i₀ z := by omega
        have hzs : (dbSt w info (k * L + 2 * dg + 1 + 1) z).stop = true :=
          hV z (2 * dg) (Or.inl ⟨rfl, by omega⟩) hz1 (by omega) (fun g hg => by
            have hgs := h0 g (by omega)
            exact hSH (2 * dg) g (by omega) (by omega) (hmono g (k * L) (2 * dg) hgs))
        exact hSH (2 * dg + 2) z (by omega) (by omega)
          (by rwa [show k * L + (2 * dg + 2) = k * L + 2 * dg + 1 + 1 by omega]))
      have := hmono i _ (L - (2 * dg + 4)) hst
      rwa [show k * L + (2 * dg + 2) + 1 + 1 + (L - (2 * dg + 4)) = k * L + L by omega] at this
  intro i
  have hup := hUp L le_rfl i
  rw [← hKL] at hup
  by_cases hP : (3 * e + 2) * L ≤ R ∧ 2 * e + 2 + (dbDist w i₀ i + 1) / 2 ≤ k + 1
  · rw [decide_eq_true hP]; exact hDown i hP.1 hP.2
  · rw [decide_eq_false hP]
    cases hs : (dbSt w info ((k + 1) * L) i).stop
    · rfl
    · exact absurd ⟨(hup hs).1, by have := (hup hs).2; omega⟩ hP

end MobilityMatters.Survey.BfsAgents.DispersedAbs
