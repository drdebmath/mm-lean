module

public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsDefs

@[expose] public section

/-!
# bfs-agents / dispersed: the rule of the BFS of [8] with the cutoff (subtask of hub task 3046)

Definitions only (sorry-free), shared by the pieces of hub task 3046 (`core_of_levels`,
[Chand2025Trees] §5, Alg. 8 lines 2-3, after [8]). Agents are dispersed (`k = n`, one per node);
a visitor reads the record of the resident directly (no Meeting with Neighbor is needed).

**The rule `dbStep`.** The input record `encInfo x` gives `dg` (`dbDeg`), the **phase length**
`P = 2 dg + 4` (`dbPer`) and the **cutoff** `R = m · log₂ n + 1` (`dbCut`). The state
(`DbState`) holds the input record, the level (`lev = 0`: none yet, `lev = ℓ + 1`: level `ℓ`),
the parent port, `away` (`0`: home, `q + 1`: visiting, back by port `q`), `mx` (the deepest level
the agent knows of), the `stop` flag and the round counter. Round `clk` is offset
`j = clk mod P` of phase `ph = clk / P`.
* From round `R` on the record is frozen (`(r, none)`); a stopped agent at home only counts.
* **Exploration** (offsets `2p, 2p+1`, `p < dg`): the agents of level `ph` leave by port `p`
  (when `p < degree`) and come back the next round; a home agent without level that sees such
  visitors takes level `ph + 1`, the least arrival port of a visitor as parent port, and
  `mx := ph + 1`.
* **Convergecast and stop** (offsets `2dg .. 2dg+3`): agents of odd level visit their parent at
  `2dg` (back at `2dg+2`), agents of even level `≥ 2` at `2dg+2` (back at `2dg+4`), so the parent
  is home. A home agent with a level reads `mx := max mx (visitors' mx)`; a visitor reads the
  `stop` flag of the resident.
* **The root's decision** (last offset `P - 1`): the root (level `0`) sets `stop` when
  `2 mx + 1 ≤ ph` (the deepest level `e = mx` is known) and `(ph + 1 + mx) · P ≤ R` (the stop
  broadcast ends before the cutoff). A stopped agent at home freezes.
* No agent leaves when `clk + 2 > R`, so all agents are home in round `R`.

The first record is the input `encInfo x` (first component `0` or `1`); the rule's own records
are `Nat.pair 2 _` (`dbCode`), read back by `dbView`. `dbDone` is true only on own records with
`clk ≥ R` and no stop; `dbBack` returns the input record; `dbOut` is the parent port once stopped.

**The run** (`dbRun`, `dbSt`), with leader `i₀`, `d i = dist (start i₀) (start i)` (`dbDist`),
`e = max d` (`dbEcc`), `λ = 2 dg + 4` and `R = m log₂ n + 1` (`dbLam`, `dbR`):
at the phase boundary `k λ ≤ R` (`DbInv k`):
* `DbLevAt`: level `d i + 1` if `d i ≤ k`, else none; a parent port leading to distance `d i - 1`;
* `DbMxAt`: `mx ≤ e`, and a node at distance `d ≥ 1` is known (`mx ≥ d`) by some node at
  distance `a ≤ d` from round `(2d - a) λ` on (one level per phase up the tree);
* `DbStopAt`: `stop` exactly when `(3e+2) λ ≤ R` and `k ≥ 2e + 2 + ⌈d i / 2⌉`.

**The pieces** (each a `Prop` here, proved in its own file): `DbShape` (counter, input record,
home or visiting), `DbStepLev`, `DbStepMx`, `DbStepStop` (one phase, by component),
`DbInvAll` (the invariant at every phase boundary up to `R`), `DbFreeze` (success: from round
`(3e+2) λ` on all are stopped at home, frozen), `DbNoStop` (failure: no stop up to `R`),
`DbRec` (records of `O(log n)` bits).

| source | Lean name | status |
|---|---|---|
| [8] level-synchronous BFS, convergecast, stop broadcast, cutoff | `dbStep`, `dbOut`, `dbDone`, `dbBack`, `dbView`, `dbCode` | definitions |
| invariants and pieces | `DbShape`, `DbInv`, `DbStepLev`, `DbStepMx`, `DbStepStop`, `DbInvAll`, `DbFreeze`, `DbNoStop`, `DbRec` | definitions |
| decoding | `dbView_encInfo`, `dbView_dbCode`, `dbPer_encInfo`, `dbCut_encInfo`, `dbDeg_encInfo` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The state of an agent in the BFS of [8]. -/
structure DbState where
  /-- the input record `encInfo` of the leader election -/
  info : ℕ
  /-- `0`: no level yet; `ℓ + 1`: level `ℓ` -/
  lev : ℕ
  /-- the parent port -/
  par : ℕ
  /-- `0`: home; `q + 1`: visiting a neighbour, back by its port `q` -/
  away : ℕ
  /-- the deepest level the agent knows of -/
  mx : ℕ
  /-- the stop flag of the broadcast -/
  stop : Bool
  /-- the round counter -/
  clk : ℕ

/-- The number of nodes stored in an input record `encInfo x`. -/
def dbSize (r : ℕ) : ℕ := r.unpair.2.unpair.1

/-- The number of edges stored in an input record `encInfo x`. -/
def dbEdges (r : ℕ) : ℕ := r.unpair.2.unpair.2.unpair.1

/-- The degree bound stored in an input record `encInfo x`. -/
def dbDeg (r : ℕ) : ℕ := r.unpair.2.unpair.2.unpair.2.unpair.1

/-- The phase length `2 dg + 4`. -/
def dbPer (r : ℕ) : ℕ := 2 * dbDeg r + 4

/-- The cutoff `m · log₂ n + 1`. -/
def dbCut (r : ℕ) : ℕ := dbEdges r * Nat.log2 (dbSize r) + 1

/-- The record of a state (tag `2`, distinct from the input records). -/
def dbCode (s : DbState) : ℕ :=
  Nat.pair 2 (Nat.pair s.info (Nat.pair s.lev (Nat.pair s.par (Nat.pair s.away
    (Nat.pair s.mx (Nat.pair (cond s.stop 1 0) s.clk))))))

/-- The state of an agent that holds the input record `r`: the leader has level `0`. -/
def dbInit (r : ℕ) : DbState :=
  { info := r, lev := if r.unpair.1 = 1 then 1 else 0, par := 0, away := 0, mx := 0,
    stop := false, clk := 0 }

/-- The state held in a record: input records (first component `≤ 1`) by `dbInit`, the rule's
own records by decoding `dbCode`. -/
def dbView (r : ℕ) : DbState :=
  if r.unpair.1 ≤ 1 then dbInit r else
    let x := r.unpair.2
    { info := x.unpair.1, lev := x.unpair.2.unpair.1, par := x.unpair.2.unpair.2.unpair.1,
      away := x.unpair.2.unpair.2.unpair.2.unpair.1,
      mx := x.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1,
      stop := decide (x.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1 = 1),
      clk := x.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2 }

/-- The arrival ports (at this node) of the visitors with a level. -/
def dbExplorers (obs : Multiset (ℕ × ℕ)) : Multiset ℕ :=
  obs.filterMap fun p =>
    if (dbView p.2).away ≠ 0 ∧ (dbView p.2).lev ≠ 0 then some ((dbView p.2).away - 1) else none

/-- The least arrival port of a visitor with a level (`0` when there is none). -/
def dbFirstPort (obs : Multiset (ℕ × ℕ)) : ℕ :=
  Option.getD (((dbExplorers obs).map fun c : ℕ => (c : WithTop ℕ)).inf) 0

/-- The deepest level known by the visitors. -/
def dbChildMax (obs : Multiset (ℕ × ℕ)) : ℕ :=
  ((obs.filter fun p => (dbView p.2).away ≠ 0).map fun p => (dbView p.2).mx).sup

/-- Some agent at home on this node is stopped. -/
def dbSeesStop (obs : Multiset (ℕ × ℕ)) : Bool :=
  decide ((obs.filter fun p => (dbView p.2).away = 0 ∧ (dbView p.2).stop = true) ≠ 0)

/-- **Reading** the co-located agents at offset `j` of phase `ph`: discovery (a home agent
without level, exploration offsets), convergecast (a home agent with a level, offsets
`2dg+1`, `2dg+3`), and the stop flag (a visitor, offsets `2dg+1`, `2dg+3`). -/
def dbRead (dg j ph : ℕ) (s : DbState) (obs : Multiset (ℕ × ℕ)) : DbState :=
  if s.away = 0 then
    if j % 2 = 1 ∧ j < 2 * dg ∧ s.lev = 0 ∧ dbExplorers obs ≠ 0 then
      { s with lev := ph + 2, par := dbFirstPort obs, mx := ph + 1 }
    else if (j = 2 * dg + 1 ∨ j = 2 * dg + 3) ∧ s.lev ≠ 0 then
      { s with mx := max s.mx (dbChildMax obs) }
    else s
  else if j = 2 * dg + 1 ∨ j = 2 * dg + 3 then
    { s with stop := s.stop || dbSeesStop obs }
  else s

/-- The port a home agent leaves by at offset `j` of phase `ph` on a node of degree `d`:
exploration by the agents of level `ph`, then the two convergecast sub-slots. -/
def dbGo (d dg j ph : ℕ) (s : DbState) : Option ℕ :=
  if j % 2 = 0 ∧ j < 2 * dg ∧ s.lev = ph + 1 ∧ j / 2 < d then some (j / 2)
  else if j = 2 * dg ∧ 2 ≤ s.lev ∧ s.lev % 2 = 0 ∧ s.par < d then some s.par
  else if j = 2 * dg + 2 ∧ 3 ≤ s.lev ∧ s.lev % 2 = 1 ∧ s.par < d then some s.par
  else none

/-- **The root's decision** at the end of phase `ph`: stop when the deepest level is known and
the stop broadcast ends before the cutoff `R`. -/
def dbRootStop (P R ph : ℕ) (s : DbState) : Bool :=
  decide (s.lev = 1 ∧ 2 * s.mx + 1 ≤ ph ∧ (ph + 1 + s.mx) * P ≤ R)

/-- **The rule** (see the module docstring). -/
def dbStep : Step := fun d arr _ r obs =>
  let s := dbView r
  let P := dbPer s.info
  let R := dbCut s.info
  let dg := dbDeg s.info
  if R ≤ s.clk then (r, none)
  else if s.stop = true ∧ s.away = 0 then (dbCode { s with clk := s.clk + 1 }, none)
  else
    let j := s.clk % P
    let ph := s.clk / P
    let s1 := dbRead dg j ph s obs
    let s2 := if j = P - 1 then { s1 with stop := s1.stop || dbRootStop P R ph s1 } else s1
    if s.away ≠ 0 then (dbCode { s2 with away := 0, clk := s.clk + 1 }, some (s.away - 1))
    else
      match dbGo d dg j ph s2 with
      | some q =>
        if s.clk + 2 ≤ R then (dbCode { s2 with away := arr q + 1, clk := s.clk + 1 }, some q)
        else (dbCode { s2 with clk := s.clk + 1 }, none)
      | none => (dbCode { s2 with clk := s.clk + 1 }, none)

/-- **The output**: once stopped, the root declares itself root, every other agent its parent
port. -/
def dbOut : Out := fun _ _ r =>
  if (dbView r).stop then
    some { root := if (dbView r).lev = 1 then 1 else 0,
           parent := if (dbView r).lev = 1 then none else some (dbView r).par,
           children := ∅ }
  else none

/-- **The switch**: an own record at the cutoff, not stopped. -/
def dbDone (r : ℕ) : Bool :=
  decide (2 ≤ r.unpair.1) && decide (dbCut (dbView r).info ≤ (dbView r).clk) && !(dbView r).stop

/-- **Back**: the input record. -/
def dbBack (r : ℕ) : ℕ := (dbView r).info

/-- The phase length on a `LeaderInfo`. -/
def dbLam (x : LeaderInfo) : ℕ := 2 * x.deg + 4

/-- The cutoff on a `LeaderInfo`. -/
def dbR (x : LeaderInfo) : ℕ := x.edges * Nat.log2 x.size + 1

/-- The run from the start nodes with the input records `encInfo (info i)`. -/
def dbRun (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) :
    ℕ → Fin w.team → Fin w.n × ℕ :=
  runFrom dbStep w (homeConf w fun i => encInfo (info i))

/-- The state of agent `i` in round `t` of `dbRun`. -/
def dbSt (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ) (i : Fin w.team) :
    DbState :=
  dbView (dbRun w info t i).2

/-- The distance of agent `i`'s start node from the leader `i₀`'s. -/
noncomputable def dbDist (w : GraphAgentInstance) (i₀ i : Fin w.team) : ℕ :=
  w.H.dist (w.start i₀) (w.start i)

/-- The eccentricity of the leader's node: the deepest level. -/
noncomputable def dbEcc (w : GraphAgentInstance) (i₀ : Fin w.team) : ℕ :=
  Finset.univ.sup fun i => dbDist w i₀ i

/-- **Shape of the run**: every agent keeps its input record, its counter is `min t R`, its
records from round `1` on are own records, and it is either home on its start node, or (in a
round `t < R` with odd offset) visiting a neighbour of its start node, back by a port `q`. -/
def DbShape : Prop :=
  ∀ w : GraphAgentInstance, Admitted w → ∀ info : Fin w.team → LeaderInfo, LeaderPost w info →
    ∀ (t : ℕ) (i : Fin w.team),
      (dbSt w info t i).info = encInfo (info i) ∧
      (dbSt w info t i).clk = min t (dbR (info i)) ∧
      (1 ≤ t → (dbRun w info t i).2.unpair.1 = 2) ∧
      (((dbSt w info t i).away = 0 ∧ (dbRun w info t i).1 = w.start i) ∨
        (t % dbLam (info i) % 2 = 1 ∧ t < dbR (info i) ∧
          ∃ q, ∃ hq : q < w.D, (dbSt w info t i).away = q + 1 ∧
            q < w.G.degree (dbRun w info t i).1 ∧
            w.G.nbr (dbRun w info t i).1 ⟨q, hq⟩ = w.start i))

/-- **Levels at the phase boundary `k λ`**: level `d + 1` when `d ≤ k` (else none), and for
`1 ≤ d ≤ k` a parent port at the start node leading to a node at distance `d - 1`. -/
def DbLevAt (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (i₀ : Fin w.team)
    (k : ℕ) : Prop :=
  ∀ i : Fin w.team,
    (dbSt w info (k * dbLam (info i₀)) i).lev =
        (if dbDist w i₀ i ≤ k then dbDist w i₀ i + 1 else 0) ∧
      (1 ≤ dbDist w i₀ i → dbDist w i₀ i ≤ k →
        ∃ hp : (dbSt w info (k * dbLam (info i₀)) i).par < w.D,
          (dbSt w info (k * dbLam (info i₀)) i).par < w.G.degree (w.start i) ∧
          w.H.dist (w.start i₀) (w.G.nbr (w.start i) ⟨_, hp⟩) + 1 = dbDist w i₀ i)

/-- **Deepest levels at the phase boundary `k λ`**: `mx ≤ e`, and a node at distance `d ≥ 1`
is known by some node at distance `a ≤ d` once `2d - a ≤ k`. -/
def DbMxAt (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (i₀ : Fin w.team)
    (k : ℕ) : Prop :=
  (∀ i : Fin w.team, (dbSt w info (k * dbLam (info i₀)) i).mx ≤ dbEcc w i₀) ∧
    ∀ x : Fin w.team, ∀ a : ℕ, 1 ≤ dbDist w i₀ x → a ≤ dbDist w i₀ x →
      2 * dbDist w i₀ x - a ≤ k →
      ∃ y : Fin w.team, dbDist w i₀ y = a ∧
        dbDist w i₀ x ≤ (dbSt w info (k * dbLam (info i₀)) y).mx

/-- **Stop flags at the phase boundary `k λ`**: stopped exactly when the broadcast fits before
the cutoff and `k ≥ 2e + 2 + ⌈d / 2⌉`. -/
def DbStopAt (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (i₀ : Fin w.team)
    (k : ℕ) : Prop :=
  ∀ i : Fin w.team, (dbSt w info (k * dbLam (info i₀)) i).stop =
    decide ((3 * dbEcc w i₀ + 2) * dbLam (info i₀) ≤ dbR (info i₀) ∧
      2 * dbEcc w i₀ + 2 + (dbDist w i₀ i + 1) / 2 ≤ k)

/-- **The phase invariant** at the boundary `k λ`. -/
def DbInv (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (i₀ : Fin w.team)
    (k : ℕ) : Prop :=
  DbLevAt w info i₀ k ∧ DbMxAt w info i₀ k ∧ DbStopAt w info i₀ k

/-- **One phase, levels** (exploration of phase `k`). -/
def DbStepLev : Prop :=
  ∀ w : GraphAgentInstance, Admitted w → ∀ info : Fin w.team → LeaderInfo, LeaderPost w info →
    ∀ i₀ : Fin w.team, (info i₀).leader = true → ∀ k : ℕ,
      (k + 1) * dbLam (info i₀) ≤ dbR (info i₀) → DbInv w info i₀ k → DbLevAt w info i₀ (k + 1)

/-- **One phase, deepest levels** (discovery and convergecast of phase `k`). -/
def DbStepMx : Prop :=
  ∀ w : GraphAgentInstance, Admitted w → ∀ info : Fin w.team → LeaderInfo, LeaderPost w info →
    ∀ i₀ : Fin w.team, (info i₀).leader = true → ∀ k : ℕ,
      (k + 1) * dbLam (info i₀) ≤ dbR (info i₀) → DbInv w info i₀ k →
      DbLevAt w info i₀ (k + 1) → DbMxAt w info i₀ (k + 1)

/-- **One phase, stop flags** (the root's decision and the stop broadcast of phase `k`). -/
def DbStepStop : Prop :=
  ∀ w : GraphAgentInstance, Admitted w → ∀ info : Fin w.team → LeaderInfo, LeaderPost w info →
    ∀ i₀ : Fin w.team, (info i₀).leader = true → ∀ k : ℕ,
      (k + 1) * dbLam (info i₀) ≤ dbR (info i₀) → DbInv w info i₀ k →
      DbLevAt w info i₀ (k + 1) → DbMxAt w info i₀ (k + 1) → DbStopAt w info i₀ (k + 1)

/-- **The invariant at every phase boundary up to the cutoff.** -/
def DbInvAll : Prop :=
  ∀ w : GraphAgentInstance, Admitted w → ∀ info : Fin w.team → LeaderInfo, LeaderPost w info →
    ∀ i₀ : Fin w.team, (info i₀).leader = true → ∀ k : ℕ,
      k * dbLam (info i₀) ≤ dbR (info i₀) → DbInv w info i₀ k

/-- **Success: frozen after the stop broadcast.** When `(3e+2) λ ≤ R`, from round `(3e+2) λ` on
every agent is stopped on its start node with the level and parent port of round `(3e+2) λ`. -/
def DbFreeze : Prop :=
  ∀ w : GraphAgentInstance, Admitted w → ∀ info : Fin w.team → LeaderInfo, LeaderPost w info →
    ∀ i₀ : Fin w.team, (info i₀).leader = true →
      (3 * dbEcc w i₀ + 2) * dbLam (info i₀) ≤ dbR (info i₀) →
      ∀ t, (3 * dbEcc w i₀ + 2) * dbLam (info i₀) ≤ t → ∀ i : Fin w.team,
        (dbRun w info t i).1 = w.start i ∧ (dbSt w info t i).stop = true ∧
        (dbSt w info t i).lev = (dbSt w info ((3 * dbEcc w i₀ + 2) * dbLam (info i₀)) i).lev ∧
        (dbSt w info t i).par = (dbSt w info ((3 * dbEcc w i₀ + 2) * dbLam (info i₀)) i).par

/-- **Failure: no stop.** When `R < (3e+2) λ`, no agent is stopped up to round `R`. -/
def DbNoStop : Prop :=
  ∀ w : GraphAgentInstance, Admitted w → ∀ info : Fin w.team → LeaderInfo, LeaderPost w info →
    ∀ i₀ : Fin w.team, (info i₀).leader = true →
      dbR (info i₀) < (3 * dbEcc w i₀ + 2) * dbLam (info i₀) →
      ∀ t, t ≤ dbR (info i₀) → ∀ i : Fin w.team, (dbSt w info t i).stop = false

/-- **Records of `O(log n)` bits.** -/
def DbRec : Prop :=
  ∃ C : ℕ, ∀ w : GraphAgentInstance, Admitted w → ∀ info : Fin w.team → LeaderInfo,
    LeaderPost w info →
      RecBoundAll dbStep w (homeConf w fun i => encInfo (info i)) (C * Nat.log2 w.n + C)

theorem dbDeg_encInfo (x : LeaderInfo) : dbDeg (encInfo x) = x.deg := by
  simp [dbDeg, encInfo]

theorem dbPer_encInfo (x : LeaderInfo) : dbPer (encInfo x) = dbLam x := by
  simp [dbPer, dbLam, dbDeg, encInfo]

theorem dbCut_encInfo (x : LeaderInfo) : dbCut (encInfo x) = dbR x := by
  simp [dbCut, dbR, dbEdges, dbSize, encInfo]

/-- The input record is read as the initial state. -/
theorem dbView_encInfo (x : LeaderInfo) : dbView (encInfo x) = dbInit (encInfo x) := by
  unfold dbView
  have h : (encInfo x).unpair.1 ≤ 1 := by
    cases hx : x.leader <;> simp [encInfo, hx]
  simp only [h, ite_true]

/-- Own records decode to their state. -/
theorem dbView_dbCode (s : DbState) : dbView (dbCode s) = s := by
  cases s with
  | mk info lev par away mx stop clk =>
    cases stop <;> simp [dbView, dbCode]

end MobilityMatters.Survey.BfsAgents.DispersedAbs
