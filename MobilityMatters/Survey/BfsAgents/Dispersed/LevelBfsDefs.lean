module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import MobilityMatters.Survey.BfsAgents.Dispersed.Phases

@[expose] public section

/-!
# bfs-agents / dispersed: interfaces of the level-propagation BFS (subtask of hub task 3008)

Definitions only (sorry-free), shared by the pieces of hub task 3008 (`exists_levelBfs`,
[Chand2025Trees] Alg. 7, Lemmas 5.1-5.2).

**The rule `lvStep`** (Alg. 7 with the common length `L` of the `LeaderPost` for `log λ`).
Rounds are grouped in **slots** of `P = 4L + 4` rounds (`lvPer`); the run stops (records and
positions frozen) at round `lvEnd = P (2m + 2)`. The state of an agent (`LvState`) holds its
input record, its level (`lev = 0`: none yet, `lev = k + 1`: level `k`), its parent port, a
**scan pointer** `ptr` (the port the agent informs in the current slot, inactive when
`ptr ≥ degree`), a restart flag, `away` (`0`: home, `q + 1`: visiting, back by port `q`) and the
round counter. In round `j = clk mod P` of a slot:
* a visiting agent goes back home;
* a home agent first **reads** the visitors on its node: among those with a level it takes the
  least one, and when that level plus one is smaller than its own level it adopts it, takes the
  visitor's arrival port as parent port and sets the restart flag;
* when `j` is even and `j / 2 < 2L` (a sub-slot of Meeting with Neighbor, Alg. 1) and its pointer
  is a port of its node, it visits the neighbour behind that port when `meetMove L label (j/2)`;
* at the last round of the slot it moves its pointer: to `0` after a restart, else one port on
  (capped at the degree bound `deg` of the `LeaderPost`).
The leader starts with level `0` and pointer `0`, every other agent with no level and an
inactive pointer. The first record is the input `encInfo (info i)` (its first component is
`0` or `1`); the rule's own records are `Nat.pair 2 _` (`lvCode`), read back by `lvView`.

**The pieces** (each a `Prop` here, proved in its own file):
`LvShape` (counter, home or visiting), `LvSound` (Lemma 5.1: levels bound distances and the
parent pointers descend), `LvSlot` (the pointer from slot to slot), `LvHop` (a pointer at a port
informs that neighbour within the slot: Alg. 1), `LvDegSum` (degree sums are at most `2m`),
`LvLive` (Lemma 5.2: levels are the distances from round `2mP` on), `LvRec` (records of
`O(log n)` bits).

| source | Lean name | status |
|---|---|---|
| Alg. 7 (with Alg. 1 meetings) | `lvStep`, `lvOut`, `lvView`, `lvCode`, `lvPer`, `lvEnd` | definitions |
| invariants and Lemmas 5.1-5.2 | `LvShape`, `LvSound`, `LvSlot`, `LvHop`, `LvDegSum`, `LvLive`, `LvRec` | definitions |
| decoding of the input record | `lvView_encInfo`, `infoDeg_encInfo`, `infoLen_encInfo`, `infoEdges_encInfo` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The state of an agent in Alg. 7. -/
structure LvState where
  /-- the input record `encInfo` of the leader election -/
  info : ℕ
  /-- `0`: no level yet; `k + 1`: level `k` -/
  lev : ℕ
  /-- the parent port -/
  par : ℕ
  /-- the scan pointer: the port informed in the current slot -/
  ptr : ℕ
  /-- the level improved in the current slot -/
  rst : Bool
  /-- `0`: home; `q + 1`: visiting a neighbour, back by its port `q` -/
  away : ℕ
  /-- the round counter -/
  clk : ℕ

/-- The degree bound stored in an input record `encInfo x`. -/
def infoDeg (r : ℕ) : ℕ := r.unpair.2.unpair.2.unpair.2.unpair.1

/-- The common label length stored in an input record `encInfo x`. -/
def infoLen (r : ℕ) : ℕ := r.unpair.2.unpair.2.unpair.2.unpair.2

/-- The number of edges stored in an input record `encInfo x`. -/
def infoEdges (r : ℕ) : ℕ := r.unpair.2.unpair.2.unpair.1

/-- The length `4L + 4` of a slot. -/
def lvPer (r : ℕ) : ℕ := 4 * infoLen r + 4

/-- The round at which the run stops: `2m + 2` slots. -/
def lvEnd (r : ℕ) : ℕ := lvPer r * (2 * infoEdges r + 2)

/-- The record of a state (tag `2`, distinct from the input records). -/
def lvCode (s : LvState) : ℕ :=
  Nat.pair 2 (Nat.pair s.info (Nat.pair s.lev (Nat.pair s.par (Nat.pair s.ptr
    (Nat.pair (cond s.rst 1 0) (Nat.pair s.away s.clk))))))

/-- The state of an agent that holds the input record `r`: the leader has level `0` and pointer
`0`; the other agents have no level and the inactive pointer `deg`. -/
def lvInit (r : ℕ) : LvState :=
  { info := r, lev := if r.unpair.1 = 1 then 1 else 0, par := 0,
    ptr := if r.unpair.1 = 1 then 0 else infoDeg r, rst := false, away := 0, clk := 0 }

/-- The state held in a record: input records (first component `≤ 1`) by `lvInit`, the rule's
own records by decoding `lvCode`. -/
def lvView (r : ℕ) : LvState :=
  if r.unpair.1 ≤ 1 then lvInit r else
    let x := r.unpair.2
    { info := x.unpair.1, lev := x.unpair.2.unpair.1, par := x.unpair.2.unpair.2.unpair.1,
      ptr := x.unpair.2.unpair.2.unpair.2.unpair.1,
      rst := decide (x.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1 = 1),
      away := x.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1,
      clk := x.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2 }

/-- The offers of the visitors among the co-located agents: `(lev + 1, q)` for a visitor with a
level `lev ≠ 0` that arrived by the port `q` of this node. -/
def lvCands (obs : Multiset (ℕ × ℕ)) : Multiset (ℕ × ℕ) :=
  obs.filterMap fun p =>
    if (lvView p.2).away ≠ 0 ∧ (lvView p.2).lev ≠ 0 then
      some ((lvView p.2).lev + 1, (lvView p.2).away - 1)
    else none

/-- The best (least) offered level, `⊤` when no visitor offers one. -/
def lvBest (obs : Multiset (ℕ × ℕ)) : WithTop ℕ :=
  ((lvCands obs).map fun c => (c.1 : WithTop ℕ)).inf

/-- The least arrival port among the offers of the best level. -/
def lvBestPort (obs : Multiset (ℕ × ℕ)) : WithTop ℕ :=
  (((lvCands obs).filter fun c => (c.1 : WithTop ℕ) = lvBest obs).map
    fun c => (c.2 : WithTop ℕ)).inf

/-- **Reading** the visitors: adopt the best offer when it improves the level (minimum-level
rule), with the visitor's arrival port as parent port, and set the restart flag. -/
def lvRead (s : LvState) (obs : Multiset (ℕ × ℕ)) : LvState :=
  match lvBest obs with
  | some k => if s.lev = 0 ∨ k < s.lev then
      { s with lev := k, par := Option.getD (lvBestPort obs) 0, rst := true } else s
  | none => s

/-- **The rule of Alg. 7** (see the module docstring). -/
def lvStep : Step := fun d arr l r obs =>
  let s := lvView r
  let L := infoLen s.info
  let P := lvPer s.info
  if lvEnd s.info ≤ s.clk then (r, none)
  else if s.away ≠ 0 then (lvCode { s with away := 0, clk := s.clk + 1 }, some (s.away - 1))
  else
    let s1 := lvRead s obs
    let j := s.clk % P
    let go : Bool := decide (j % 2 = 0) && decide (j / 2 < 2 * L) && decide (s1.ptr < d) &&
      meetMove L l (j / 2)
    let s2 : LvState := if j = P - 1 then
        { s1 with ptr := if s1.rst then 0 else min (s1.ptr + 1) (infoDeg s.info), rst := false }
      else s1
    if go then (lvCode { s2 with away := arr s1.ptr + 1, clk := s.clk + 1 }, some s1.ptr)
    else (lvCode { s2 with clk := s.clk + 1 }, none)

/-- **The output**: the agent with level `0` declares the root; every other agent declares its
parent port. -/
def lvOut : Out := fun _ _ r =>
  some { root := if (lvView r).lev = 1 then 1 else 0,
         parent := if (lvView r).lev = 1 then none else some (lvView r).par,
         children := ∅ }

/-- The run of Alg. 7 from the start nodes with the input records `encInfo (info i)`. -/
def lvRun (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) :
    ℕ → Fin w.team → Fin w.n × ℕ :=
  runFrom lvStep w (homeConf w fun i => encInfo (info i))

/-- The state of agent `i` in round `t` of `lvRun`. -/
def lvSt (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ) (i : Fin w.team) :
    LvState :=
  lvView (lvRun w info t i).2

/-- **Shape of the run**: every agent keeps its input record, its counter is `min t lvEnd`, its
pointer stays `≤ deg`, and it is either home on its start node, or (in an odd round
`t < lvEnd` of the first `4L` rounds of a slot) visiting a neighbour of its start node, back by a
port `q` of the visited node. -/
def LvShape : Prop :=
  ∀ w : GraphAgentInstance, Admitted w → ∀ info : Fin w.team → LeaderInfo, LeaderPost w info →
    ∀ (t : ℕ) (i : Fin w.team),
      (lvSt w info t i).info = encInfo (info i) ∧
      (lvSt w info t i).clk = min t (lvEnd (encInfo (info i))) ∧
      (lvSt w info t i).ptr ≤ (info i).deg ∧
      (((lvSt w info t i).away = 0 ∧ (lvRun w info t i).1 = w.start i) ∨
        (t % 2 = 1 ∧ t < lvEnd (encInfo (info i)) ∧
          t % lvPer (encInfo (info i)) < 4 * (info i).len ∧
          ∃ q, ∃ hq : q < w.D, (lvSt w info t i).away = q + 1 ∧
            q < w.G.degree (lvRun w info t i).1 ∧
            w.G.nbr (lvRun w info t i).1 ⟨q, hq⟩ = w.start i))

/-- **Lemma 5.1 and monotonicity** ([Chand2025Trees] Alg. 7): with `i₀` the leader, in every
round the leader has level `0`; a level is at most the counter; every level bounds the distance
from the leader's node from above; the parent port of a non-leader with a level is a port of its
node leading to the start node of an agent with a smaller level; levels never get worse; parent
ports are `< n`. -/
def LvSound : Prop :=
  ∀ w : GraphAgentInstance, Admitted w → ∀ info : Fin w.team → LeaderInfo, LeaderPost w info →
    ∀ i₀ : Fin w.team, (info i₀).leader = true → ∀ (t : ℕ) (i : Fin w.team),
      (i = i₀ → (lvSt w info t i).lev = 1) ∧
      (lvSt w info t i).lev ≤ min t (lvEnd (encInfo (info i))) + 1 ∧
      (lvSt w info t i).par < w.n ∧
      ((lvSt w info t i).lev ≠ 0 →
        w.H.dist (w.start i₀) (w.start i) + 1 ≤ (lvSt w info t i).lev) ∧
      (i ≠ i₀ → (lvSt w info t i).lev ≠ 0 →
        ∃ hp : (lvSt w info t i).par < w.D, ∃ j : Fin w.team,
          (lvSt w info t i).par < w.G.degree (w.start i) ∧
          w.G.nbr (w.start i) ⟨(lvSt w info t i).par, hp⟩ = w.start j ∧
          (lvSt w info t j).lev ≠ 0 ∧ (lvSt w info t j).lev + 1 ≤ (lvSt w info t i).lev) ∧
      ((lvSt w info t i).lev ≠ 0 →
        (lvSt w info (t + 1) i).lev ≠ 0 ∧ (lvSt w info (t + 1) i).lev ≤ (lvSt w info t i).lev)

/-- **The pointer from slot to slot**: over a slot `k` that ends by `lvEnd`, an agent whose level
did not change moves its pointer one port on (capped at `deg`), and an agent whose level
changed restarts at port `0`. -/
def LvSlot : Prop :=
  ∀ w : GraphAgentInstance, Admitted w → ∀ info : Fin w.team → LeaderInfo, LeaderPost w info →
    ∀ (k : ℕ) (i : Fin w.team),
      lvPer (encInfo (info i)) * (k + 1) ≤ lvEnd (encInfo (info i)) →
      ((lvSt w info (lvPer (encInfo (info i)) * (k + 1)) i).lev =
          (lvSt w info (lvPer (encInfo (info i)) * k) i).lev →
        (lvSt w info (lvPer (encInfo (info i)) * (k + 1)) i).ptr =
          min ((lvSt w info (lvPer (encInfo (info i)) * k) i).ptr + 1) (info i).deg) ∧
      ((lvSt w info (lvPer (encInfo (info i)) * (k + 1)) i).lev ≠
          (lvSt w info (lvPer (encInfo (info i)) * k) i).lev →
        (lvSt w info (lvPer (encInfo (info i)) * (k + 1)) i).ptr = 0)

/-- **One hop** ([Chand2025Trees] Alg. 1 inside Alg. 7): if at the start of slot `k` (ending by
`lvEnd`) agent `i` has a level and its pointer at the port `p` of its start node, which leads to
the start node of agent `j`, then by the end of the slot `j` has a level at most one more. -/
def LvHop : Prop :=
  ∀ w : GraphAgentInstance, Admitted w → ∀ info : Fin w.team → LeaderInfo, LeaderPost w info →
    ∀ (i j : Fin w.team) (p : Fin w.D) (k : ℕ),
      p.val < w.G.degree (w.start i) → w.G.nbr (w.start i) p = w.start j →
      lvPer (encInfo (info i)) * (k + 1) ≤ lvEnd (encInfo (info i)) →
      (lvSt w info (lvPer (encInfo (info i)) * k) i).lev ≠ 0 →
      (lvSt w info (lvPer (encInfo (info i)) * k) i).ptr = p.val →
      (lvSt w info (lvPer (encInfo (info i)) * (k + 1)) j).lev ≠ 0 ∧
        (lvSt w info (lvPer (encInfo (info i)) * (k + 1)) j).lev ≤
          (lvSt w info (lvPer (encInfo (info i)) * k) i).lev + 1

/-- **Degree sums** ([Chand2025Trees] Lemma 5.2): the port degrees of any set of nodes sum to at
most `2m`. -/
def LvDegSum : Prop :=
  ∀ (w : GraphAgentInstance) (s : Finset (Fin w.n)), ∑ v ∈ s, w.G.degree v ≤ 2 * instanceEdges w

/-- **Lemma 5.2**: from round `2m · P` on, every level is the distance from the leader's node. -/
def LvLive : Prop :=
  ∀ w : GraphAgentInstance, Admitted w → ∀ info : Fin w.team → LeaderInfo, LeaderPost w info →
    ∀ i₀ : Fin w.team, (info i₀).leader = true → ∀ (t : ℕ) (i : Fin w.team),
      lvPer (encInfo (info i₀)) * (2 * (info i₀).edges) ≤ t →
      (lvSt w info t i).lev = w.H.dist (w.start i₀) (w.start i) + 1

/-- **Records of `O(log n)` bits** for Alg. 7. -/
def LvRec : Prop :=
  ∃ C : ℕ, ∀ w : GraphAgentInstance, Admitted w → ∀ info : Fin w.team → LeaderInfo,
    LeaderPost w info →
      RecBoundAll lvStep w (homeConf w fun i => encInfo (info i)) (C * Nat.log2 w.n + C)

theorem infoDeg_encInfo (x : LeaderInfo) : infoDeg (encInfo x) = x.deg := by
  simp [infoDeg, encInfo]

theorem infoLen_encInfo (x : LeaderInfo) : infoLen (encInfo x) = x.len := by
  simp [infoLen, encInfo]

theorem infoEdges_encInfo (x : LeaderInfo) : infoEdges (encInfo x) = x.edges := by
  simp [infoEdges, encInfo]

/-- The input record is read as the initial state. -/
theorem lvView_encInfo (x : LeaderInfo) : lvView (encInfo x) = lvInit (encInfo x) := by
  unfold lvView
  have h : (encInfo x).unpair.1 ≤ 1 := by
    cases hx : x.leader <;> simp [encInfo, hx]
  simp only [h, ite_true]

end MobilityMatters.Survey.BfsAgents.DispersedAbs
