module

public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsCoreDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.Shared.Helpers21
public import MobilityMatters.Survey.BfsAgents.Shared.DupDbaPorts

@[expose] public section

/-!
# bfs-agents / dispersed: assembly into CoreBfsSpec (subtask of hub task 3046)

Proves `db_core`: the rule `dbStep` with `dbOut`, `dbDone`, `dbBack` meets `CoreBfsSpec`, from the
pieces `DbShape`, `DbInvAll`, `DbFreeze`, `DbNoStop`, `DbRec` (each proved in its own file and
taken here as a hypothesis). The leader `i₀` is fixed (`LeaderPost`); `e = dbEcc`, `λ = dbLam`,
`R = dbR` are common to all agents (`dba_common`), and the constant is `C = C₀ + 12` (`C₀` from
`DbRec`).

* **Success** (`(3e+2) λ ≤ R`): `T = (3e+2) λ ≤ R = m log₂ n + 1` and `T ≤ 12 (diam+1)(D+1)`
  (`e ≤ diam` since `H` is connected; `λ = 2 dg + 4` with `dg ≤ D`). No record is ever `done`:
  round `0` holds the input record (tag `≤ 1`), a round `t < R` has counter `t < R` (`DbShape`),
  a round `t ≥ R ≥ T` is stopped (`DbFreeze`). The BFS tree is rooted at `start i₀`; the parent
  of `v ≠ r` is the node behind the parent port of the agent on `v` in round `T` (`start` is a
  bijection since `k = n`). It is a BFS tree by `DbLevAt` at `k = 3e+2` (from `DbInvAll`): the
  parent port leads to distance `d - 1`. From `T` on, `DbFreeze` keeps every agent stopped at
  home with that level and port, and `dbOut` gives the ports (`dba_ports`).
* **Failure** (`R < (3e+2) λ`): `T = R`. Before `R` no record is `done` (as above), in round `R`
  every record is an own record with counter `R`, not stopped (`DbNoStop`), hence `done`; every
  agent is home (`DbShape`: visiting needs `t < R`); `back` gives the input record; and
  `m log₂ n < R < (3e+2) λ ≤ 12 (diam+1)(D+1)`.

The hypothesis `LevelsBfs` is not needed: `DbLevAt` already gives the distances.

| source | Lean name | status |
|---|---|---|
| [Chand2025Trees] §5 after [8], assembly into CoreBfsSpec | `db_core` | PROVED (from the pieces `DbShape`, `DbInvAll`, `DbFreeze`, `DbNoStop`, `DbRec`, proved in their own files) |
| common phase length and cutoff, `e ≤ diam`, `T ≤ 12 (diam+1)(D+1)` | `dba_common`, `dba_ecc_le_diam`, `dba_T_le` | PROVED |
| the switch `dbDone` | `dba_done_false_of_tag`, `dba_done_false_of_lt`, `dba_done_false_of_stop`, `dba_done_true` | PROVED |
| the agents know the tree by ports (`BfsPortsAt`) | `dbaParent`, `dba_ports` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The phase length and the cutoff are the same for all agents. -/
theorem dba_common {w : GraphAgentInstance} {info : Fin w.team → LeaderInfo}
    (hP : LeaderPost w info) (i j : Fin w.team) :
    dbLam (info i) = dbLam (info j) ∧ dbR (info i) = dbR (info j) := by
  obtain ⟨-, hs, he, ⟨dg, hd, -, -, -⟩, -⟩ := hP
  simp [dbLam, dbR, hs, he, hd]

/-- The distance from the leader `i₀` to any agent `i` is at most the eccentricity `dbEcc w i₀`, which is the supremum of these distances over all agents. Used by `dba_par` and `dba_lev1` to show every agent is within the phase boundary `k ≥ e`. -/
theorem dba_dist_le_ecc (w : GraphAgentInstance) (i₀ i : Fin w.team) :
    dbDist w i₀ i ≤ dbEcc w i₀ :=
  Finset.le_sup (f := fun i => dbDist w i₀ i) (Finset.mem_univ i)

/-- In a connected graph the leader's eccentricity `e = dbEcc w i₀` is at most the graph diameter. Used by `dba_T_le` to bound the success time `(3e+2) λ` by `12 (diam+1)(D+1)`. -/
theorem dba_ecc_le_diam {w : GraphAgentInstance} (hc : w.H.Connected) (i₀ : Fin w.team) :
    dbEcc w i₀ ≤ graphDiameter w.H := by
  have : Nonempty (Fin w.n) := ⟨w.start i₀⟩
  have hne : w.H.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.1 hc
  unfold dbEcc
  refine Finset.sup_le fun i _ => ?_
  show w.H.dist _ _ ≤ w.H.diam
  exact SimpleGraph.dist_le_diam hne

/-- In a connected graph with injective start map, the distance from the leader's start node to the start node of agent `i` is `0` iff `i = i₀`. Used to identify the leader as the only agent with level `1` (`dba_par`, `dba_lev1`). -/
theorem dba_dist_zero {w : GraphAgentInstance} (hc : w.H.Connected)
    (hinj : Function.Injective w.start) (i₀ i : Fin w.team) :
    dbDist w i₀ i = 0 ↔ i = i₀ := by
  unfold dbDist
  rw [hc.dist_eq_zero_iff]
  exact ⟨fun h => (hinj h).symm, fun h => by rw [h]⟩

/-- **The success time bound**: `(3e+2) λ ≤ 12 (diam+1)(D+1)`. -/
theorem dba_T_le {w : GraphAgentInstance} (hw : Admitted w) {info : Fin w.team → LeaderInfo}
    (hP : LeaderPost w info) (i₀ : Fin w.team) :
    (3 * dbEcc w i₀ + 2) * dbLam (info i₀) ≤ 12 * ((graphDiameter w.H + 1) * (w.D + 1)) := by
  obtain ⟨-, -, -, ⟨dg, hd, -, hdD, -⟩, -⟩ := hP
  have he := dba_ecc_le_diam (admitted_parts hw).1 i₀
  have h1 : 3 * dbEcc w i₀ + 2 ≤ 3 * (graphDiameter w.H + 1) := by omega
  have h2 : dbLam (info i₀) ≤ 4 * (w.D + 1) := by simp only [dbLam, hd]; omega
  calc (3 * dbEcc w i₀ + 2) * dbLam (info i₀)
      ≤ (3 * (graphDiameter w.H + 1)) * (4 * (w.D + 1)) := Nat.mul_le_mul h1 h2
    _ = 12 * ((graphDiameter w.H + 1) * (w.D + 1)) := by ring

/-- The tag (first component of the unpairing) of an encoded input record `encInfo x` is at most `1`. It shows that round `0` holds an input record, so `dbDone` is false there (see `db_core`). -/
theorem dba_tag (x : LeaderInfo) : (encInfo x).unpair.1 ≤ 1 := by
  cases hx : x.leader <;> simp [encInfo, hx]

/-- A record whose tag is at most `1` (an input record, not an own record, tag `2`) is never `done`: `dbDone r = false`. Used with `dba_tag` for round `0` in `db_core`. -/
theorem dba_done_false_of_tag {r : ℕ} (h : r.unpair.1 ≤ 1) : dbDone r = false := by
  have h' : ¬ 2 ≤ r.unpair.1 := by omega
  unfold dbDone
  simp [h']

theorem dba_done_false_of_lt {r : ℕ} (h : (dbView r).clk < dbCut (dbView r).info) :
    dbDone r = false := by
  have h' : ¬ dbCut (dbView r).info ≤ (dbView r).clk := Nat.not_le.2 h
  unfold dbDone
  simp [h']

theorem dba_done_false_of_stop {r : ℕ} (h : (dbView r).stop = true) : dbDone r = false := by
  unfold dbDone
  simp [h]

theorem dba_done_true {r : ℕ} (h1 : r.unpair.1 = 2) (h2 : dbCut (dbView r).info ≤ (dbView r).clk)
    (h3 : (dbView r).stop = false) : dbDone r = true := by
  unfold dbDone
  simp [h1, h2, h3]

/-- The port `q` as a port of `Fin D`, when it is one. -/
def dbaPort (D q : ℕ) : Option (Fin D) := if h : q < D then some ⟨q, h⟩ else none

theorem dbaPort_val {D : ℕ} (p : Fin D) : dbaPort D p.val = some p := by
  simp [dbaPort]

/-- The parent map of the tree: the root has none; every other node `v` has the node behind the
parent port of the agent `ag v` on it in round `T`. -/
def dbaParent (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (T : ℕ) (r : Fin w.n)
    (ag : Fin w.n → Fin w.team) (v : Fin w.n) : Option (Fin w.n) :=
  if v = r then none else (dbaPort w.D (dbSt w info T (ag v)).par).map (w.G.nbr v)

theorem dbaParent_r (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (T : ℕ)
    (r : Fin w.n) (ag : Fin w.n → Fin w.team) : dbaParent w info T r ag r = none := by
  simp [dbaParent]

theorem dbaParent_ne (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (T : ℕ)
    (r : Fin w.n) (ag : Fin w.n → Fin w.team) {v : Fin w.n} (hvr : v ≠ r) (p : Fin w.D)
    (hp : p.val = (dbSt w info T (ag v)).par) :
    dbaParent w info T r ag v = some (w.G.nbr v p) := by
  unfold dbaParent
  rw [← hp, dbaPort_val]
  simp [hvr]

alias dba_ports := dup_bfs_ports

/-- The parent port of a non-leader agent at a phase boundary `k λ` with `e ≤ k` (`DbLevAt`). -/
theorem dba_par {w : GraphAgentInstance} (hconn : w.H.Connected)
    (hinj : Function.Injective w.start) {info : Fin w.team → LeaderInfo} {i0 : Fin w.team}
    {k : ℕ} (hLev : DbLevAt w info i0 k) (hk : dbEcc w i0 ≤ k) (i : Fin w.team) (hi : i ≠ i0) :
    ∃ p : Fin w.D, p.val = (dbSt w info (k * dbLam (info i0)) i).par ∧
      p.val < w.G.degree (w.start i) ∧
      w.H.dist (w.start i0) (w.G.nbr (w.start i) p) + 1 = dbDist w i0 i := by
  have h1 : 1 ≤ dbDist w i0 i :=
    Nat.one_le_iff_ne_zero.2 (fun h => hi ((dba_dist_zero hconn hinj i0 i).1 h))
  have hle := dba_dist_le_ecc w i0 i
  obtain ⟨hp, hdeg, hd⟩ := (hLev i).2 h1 (by omega)
  exact ⟨⟨_, hp⟩, rfl, hdeg, hd⟩

/-- The level is `1` exactly at the leader, at a phase boundary `k λ` with `e ≤ k`. -/
theorem dba_lev1 {w : GraphAgentInstance} (hconn : w.H.Connected)
    (hinj : Function.Injective w.start) {info : Fin w.team → LeaderInfo} {i0 : Fin w.team}
    {k : ℕ} (hLev : DbLevAt w info i0 k) (hk : dbEcc w i0 ≤ k) (i : Fin w.team) :
    (dbSt w info (k * dbLam (info i0)) i).lev = 1 ↔ i = i0 := by
  have hle := dba_dist_le_ecc w i0 i
  have hle' : dbDist w i0 i ≤ k := by omega
  rw [(hLev i).1, ite_eq_left_of_eq_true _ _ (eq_true hle'), ← dba_dist_zero hconn hinj i0 i]
  omega

/-- **Assembly**: the pieces give `CoreBfsSpec` with `dbStep`, `dbOut`, `dbDone`, `dbBack`. -/
theorem db_core (hL : LevelsBfs) (hS : DbShape) (hI : DbInvAll) (hF : DbFreeze)
    (hN : DbNoStop) (hR : DbRec) : CoreBfsSpec := by
  -- `LevelsBfs` is not needed: `DbLevAt` gives the distances directly.
  have _levels : LevelsBfs := hL
  obtain ⟨C0, hC0⟩ := hR
  refine ⟨dbStep, dbOut, dbDone, dbBack, C0 + 12, fun w hw info hP => ?_⟩
  obtain ⟨hconn, hinj, hteam⟩ := admitted_parts hw
  obtain ⟨i0, hi0, -⟩ := hP.1
  have hcom := dba_common hP
  have hRm : dbR (info i0) = instanceEdges w * Nat.log2 (instanceSize w) + 1 := by
    simp [dbR, hP.2.1 i0, hP.2.2.1 i0]
  have hrec : RecBoundAll dbStep w (homeConf w fun i => encInfo (info i))
      ((C0 + 12) * Nat.log2 w.n + (C0 + 12)) := fun t i =>
    le_trans (hC0 w hw info hP t i) (Nat.add_le_add (Nat.mul_le_mul (by omega) le_rfl) (by omega))
  have hTd := dba_T_le hw hP i0
  have hS' := hS w hw info hP
  have hmul : instanceEdges w * Nat.log2 (instanceSize w) ≤
      (C0 + 12) * (instanceEdges w * Nat.log2 (instanceSize w)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have h12 : 12 * ((graphDiameter w.H + 1) * (w.D + 1)) ≤
      (C0 + 12) * ((graphDiameter w.H + 1) * (w.D + 1)) := Nat.mul_le_mul (by omega) le_rfl
  -- no record is `done` in a round `t < R`
  have hpre : ∀ t, t < dbR (info i0) → ∀ i,
      dbDone (runFrom dbStep w (homeConf w fun i => encInfo (info i)) t i).2 = false := by
    intro t ht i
    rcases Nat.eq_zero_or_pos t with rfl | htp
    · exact dba_done_false_of_tag (dba_tag (info i))
    · obtain ⟨hinfo, hclk, -, -⟩ := hS' t i
      have hlt : (dbSt w info t i).clk < dbCut (dbSt w info t i).info := by
        rw [hinfo, hclk, dbCut_encInfo, (hcom i i0).2]
        omega
      exact dba_done_false_of_lt hlt
  by_cases hsucc : (3 * dbEcc w i0 + 2) * dbLam (info i0) ≤ dbR (info i0)
  · -- success
    have hbij : Function.Bijective w.start :=
      (Fintype.bijective_iff_injective_and_card w.start).2 ⟨hinj, by simp [hteam]⟩
    obtain ⟨ag, hag⟩ : ∃ ag : Fin w.n → Fin w.team, ∀ v, w.start (ag v) = v :=
      ⟨_, Function.surjInv_eq hbij.2⟩
    have hag' : ∀ i, ag (w.start i) = i := fun i => hinj (hag _)
    have hLev := (hI w hw info hP i0 hi0 (3 * dbEcc w i0 + 2) hsucc).1
    have hk : dbEcc w i0 ≤ 3 * dbEcc w i0 + 2 := by omega
    have hpar := dba_par hconn hinj hLev hk
    have hlev1 := dba_lev1 hconn hinj hLev hk
    refine ⟨(3 * dbEcc w i0 + 2) * dbLam (info i0), ?_, Or.inl ⟨?_, ?_, ?_, hrec⟩⟩
    · rw [hRm] at hsucc
      omega
    · intro t i
      by_cases htR : t < dbR (info i0)
      · exact hpre t htR i
      · exact dba_done_false_of_stop (hF w hw info hP i0 hi0 hsucc t (by omega) i).2.1
    · unfold BfsFrom
      refine ⟨w.start i0, dbaParent w info ((3 * dbEcc w i0 + 2) * dbLam (info i0))
        (w.start i0) ag, ⟨dbaParent_r _ _ _ _ _, fun v hv => ?_⟩, fun t ht => ?_⟩
      · have hiv := hag v
        have hi : ag v ≠ i0 := fun h => hv (by rw [← hiv, h])
        obtain ⟨p, hpv, hdeg, hd⟩ := hpar (ag v) hi
        rw [hiv] at hdeg hd
        refine ⟨w.G.nbr v p, dbaParent_ne _ _ _ _ _ hv p hpv,
          ((w.compat _ _).2 ⟨p, hdeg, rfl⟩).symm, ?_⟩
        rw [hd]
        unfold dbDist
        rw [hiv]
      · have hfz := fun i => hF w hw info hP i0 hi0 hsucc t ht i
        refine dba_ports (fun i => (runFrom dbStep w (homeConf w fun i => encInfo (info i)) t i).1)
          (outOf dbOut w (runFrom dbStep w (homeConf w fun i => encInfo (info i)) t))
          (fun i => (dbSt w info t i).lev) (fun i => (dbSt w info t i).par) i0 (w.start i0)
          (dbaParent w info ((3 * dbEcc w i0 + 2) * dbLam (info i0)) (w.start i0) ag) ag
          (fun i => (hfz i).1) hinj hag rfl (fun i => ?_) (fun i => ?_) (fun i hi => ?_)
          (dbaParent_r _ _ _ _ _)
        · have hs : (dbSt w info t i).stop = true := (hfz i).2.1
          unfold outOf dbOut
          exact ite_eq_left_of_eq_true _ _ (eq_true hs)
        · show (dbSt w info t i).lev = 1 ↔ i = i0
          rw [(hfz i).2.2.1]
          exact hlev1 i
        · obtain ⟨p, hpv, hdeg, -⟩ := hpar i hi
          refine ⟨p, hpv.trans (hfz i).2.2.2.symm, hdeg, ?_⟩
          have hne : w.start i ≠ w.start i0 := fun h => hi (hinj h)
          exact dbaParent_ne _ _ _ _ _ hne p (by rw [hag' i]; exact hpv)
    · exact le_trans hTd h12
  · -- failure: the cutoff `R` is reached
    have hlt : dbR (info i0) < (3 * dbEcc w i0 + 2) * dbLam (info i0) := Nat.lt_of_not_le hsucc
    have hNS := hN w hw info hP i0 hi0 hlt
    have hR1 : 1 ≤ dbR (info i0) := by rw [hRm]; omega
    refine ⟨dbR (info i0), by rw [hRm]; omega,
      Or.inr ⟨⟨hpre, fun i => ?_⟩, fun i => ?_, fun i => (hS' _ i).1, ?_,
        fun t _ i => hrec t i⟩⟩
    · obtain ⟨hinfo, hclk, htag, -⟩ := hS' (dbR (info i0)) i
      have hge : dbCut (dbSt w info (dbR (info i0)) i).info ≤
          (dbSt w info (dbR (info i0)) i).clk := by
        rw [hinfo, hclk, dbCut_encInfo, (hcom i i0).2]
        omega
      exact dba_done_true (htag hR1) hge (hNS _ le_rfl i)
    · rcases (hS' (dbR (info i0)) i).2.2.2 with ⟨-, hpos⟩ | ⟨-, hlt', -⟩
      · exact hpos
      · rw [(hcom i i0).2] at hlt'
        omega
    · rw [hRm] at hlt
      omega

end MobilityMatters.Survey.BfsAgents.DispersedAbs
