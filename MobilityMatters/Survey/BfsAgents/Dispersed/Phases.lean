module

public import MobilityMatters.Survey.BfsAgents.Dispersed.Abstract

@[expose] public section

/-!
# bfs-agents / dispersed: phases of the abstract run (subtask of hub task 2989)

Definitions only (sorry-free), shared by the pieces of hub task 2989 (`exists_absSpec`,
[Chand2025Trees] §4-5 without a known `λ`):

* `runFrom step w c₀`: the synchronous run of a rule from an arbitrary configuration
  (`absRun_eq_runFrom`: the abstract run is the run from the dispersed start with record `0`);
* `PhaseEnds`: every agent's record becomes `done` for the first time in the same round `T`
  (the phase switch all agents agree on);
* `BfsFrom`: from round `T` on, one BFS tree is known by ports (`BfsPortsAt`);
* `RecBound`, `RecBoundAll`: the size of every record held;
* `seqView`, `seqStep`, `seqOut`: the sequential composition of two phases (record
  `Nat.pair tag record`; the switch happens when the first phase's record is `done`);
* `LeaderInfo`, `encInfo`, `LeaderPost`: what every agent knows after leader election (the leader
  flag, `n`, `m`, a degree bound and a common label length `L`), the input of both BFS strategies;
* `meetMove`: the movement bit of Meeting with Neighbor ([Chand2025Trees] Alg. 1) for a
  common length `L`;
* `LeaderPhaseExists`, `DegBfsExists`, `LevelBfsExists`: the statements of the three algorithmic
  pieces, so that the assembly takes them as hypotheses and imports no `sorry` stub.

| source | Lean name | status |
|---|---|---|
| run from a configuration | `runFrom`, `absRun_eq_runFrom` | PROVED |
| phase interfaces | `PhaseEnds`, `BfsFrom`, `RecBound`, `RecBoundAll` | definitions |
| sequential composition | `seqView`, `seqStep`, `seqOut` | definitions |
| Alg. 1 movement bit | `meetMove` | definition |
| Thm 4.7 output / Alg. 8 line 1 | `LeaderInfo`, `encInfo`, `LeaderPost`, `LeaderPhaseExists` | definitions |
| [8] O(diam·Δ) BFS with the O(m log n) cutoff | `DegBfsExists` | definition |
| Alg. 7 level propagation | `LevelBfsExists` | definition |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The synchronous run of the rule `step` from the configuration `c₀`. -/
def runFrom (step : Step) (w : GraphAgentInstance) (c₀ : Fin w.team → Fin w.n × ℕ) :
    ℕ → Fin w.team → Fin w.n × ℕ
  | 0 => c₀
  | t + 1 => fun i => absNext step w (runFrom step w c₀ t) i

/-- The abstract run is the run from the dispersed start with record `0`. -/
theorem absRun_eq_runFrom (step : Step) (w : GraphAgentInstance) (t : ℕ) :
    absRun step w t = runFrom step w (fun i => (w.start i, 0)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show (fun i => absNext step w (absRun step w t) i) =
      fun i => absNext step w (runFrom step w (fun i => (w.start i, 0)) t) i
    rw [ih]

/-- Every agent on its start node with the record `rec i`. -/
def homeConf (w : GraphAgentInstance) (rec : Fin w.team → ℕ) : Fin w.team → Fin w.n × ℕ :=
  fun i => (w.start i, rec i)

/-- The BFS output of agent `i` in the configuration `c`. -/
def outOf (out : Out) (w : GraphAgentInstance) (c : Fin w.team → Fin w.n × ℕ) (i : Fin w.team) :
    Option MobilityMatters.Assemble.GraphAgents.BFSOutput :=
  out (w.G.degree (c i).1) (w.labels i) (c i).2

/-- **Phase switch**: no record is `done` before round `T`, and every record is `done` in
round `T` (all agents agree on the round of the switch). -/
def PhaseEnds (step : Step) (done : ℕ → Bool) (w : GraphAgentInstance)
    (c₀ : Fin w.team → Fin w.n × ℕ) (T : ℕ) : Prop :=
  (∀ t < T, ∀ i, done (runFrom step w c₀ t i).2 = false) ∧
    ∀ i, done (runFrom step w c₀ T i).2 = true

/-- **BFS from round `T` on**: one BFS tree is known by ports in every round `t ≥ T`. -/
def BfsFrom (step : Step) (out : Out) (w : GraphAgentInstance)
    (c₀ : Fin w.team → Fin w.n × ℕ) (T : ℕ) : Prop :=
  ∃ r : Fin w.n, ∃ parent : Fin w.n → Option (Fin w.n),
    Specs.IsBFSTree w.H r parent ∧
      ∀ t ≥ T, BfsPortsAt w (fun i => (runFrom step w c₀ t i).1)
        (outOf out w (runFrom step w c₀ t)) r parent

/-- Every record held up to round `T` has at most `B` bits. -/
def RecBound (step : Step) (w : GraphAgentInstance) (c₀ : Fin w.team → Fin w.n × ℕ)
    (T B : ℕ) : Prop :=
  ∀ t ≤ T, ∀ i, Nat.size (runFrom step w c₀ t i).2 ≤ B

/-- Every record ever held has at most `B` bits. -/
def RecBoundAll (step : Step) (w : GraphAgentInstance) (c₀ : Fin w.team → Fin w.n × ℕ)
    (B : ℕ) : Prop :=
  ∀ t i, Nat.size (runFrom step w c₀ t i).2 ≤ B

/-- The **phase view** of a composed record `Nat.pair tag x`: `(0, x)` while the first phase
runs, `(1, conv x)` at the switch (the first phase's record is `done`), `(1, x)` afterwards. -/
def seqView (done₁ : ℕ → Bool) (conv : ℕ → ℕ) (r : ℕ) : ℕ × ℕ :=
  if r.unpair.1 = 0 then
    (if done₁ r.unpair.2 then (1, conv r.unpair.2) else (0, r.unpair.2))
  else (1, r.unpair.2)

/-- **Sequential composition** of the rules `step₁` and `step₂`: an agent runs `step₁` until
its record is `done₁`, then `step₂` from the record `conv` of it; the other agents' records are
read through the same view. -/
def seqStep (step₁ : Step) (done₁ : ℕ → Bool) (conv : ℕ → ℕ) (step₂ : Step) : Step :=
  fun d arr l r obs =>
    let v := seqView done₁ conv r
    let obs' := obs.map (fun p => (p.1, (seqView done₁ conv p.2).2))
    if v.1 = 0 then
      let o := step₁ d arr l v.2 obs'
      (Nat.pair 0 o.1, o.2)
    else
      let o := step₂ d arr l v.2 obs'
      (Nat.pair 1 o.1, o.2)

/-- The output map of the sequential composition. -/
def seqOut (done₁ : ℕ → Bool) (conv : ℕ → ℕ) (out₁ out₂ : Out) : Out :=
  fun d l r =>
    let v := seqView done₁ conv r
    if v.1 = 0 then out₁ d l v.2 else out₂ d l v.2

/-- **Meeting with Neighbor** ([Chand2025Trees] Alg. 1) for a common length `L`: the movement
bit of the agent with label `a` in slot `s < 2L` of `(∼a) ‖ a` read from the least significant
bit (`true`: go to the neighbour and come back in the next round). -/
def meetMove (L a s : ℕ) : Bool :=
  if s < L then a.testBit s else !(a.testBit (s - L))

/-- What every agent knows after the leader election ([Chand2025Trees] §4.3, Alg. 8 line 1). -/
structure LeaderInfo where
  /-- the agent is the leader (the root of the BFS tree) -/
  leader : Bool
  /-- the number of nodes -/
  size : ℕ
  /-- the number of edges -/
  edges : ℕ
  /-- a bound on the degrees -/
  deg : ℕ
  /-- a common label length (the replacement of `log λ`) -/
  len : ℕ

/-- The record that holds a `LeaderInfo`. -/
def encInfo (x : LeaderInfo) : ℕ :=
  Nat.pair (cond x.leader 1 0) (Nat.pair x.size (Nat.pair x.edges (Nat.pair x.deg x.len)))

/-- **After the leader election**: exactly one leader, every agent knows `n`, `m`, a degree
bound `deg` (`degree ≤ deg ≤ D` and `deg < n`, so that the record stays `O(log n)` bits; hub
task 3007) and a common length `L` with every label `< 2^L` and
`L ≤ 4 log₂ n + 4`. -/
def LeaderPost (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) : Prop :=
  (∃! i, (info i).leader = true) ∧
  (∀ i, (info i).size = instanceSize w) ∧
  (∀ i, (info i).edges = instanceEdges w) ∧
  (∃ dg, (∀ i, (info i).deg = dg) ∧ (∀ v, w.G.degree v ≤ dg) ∧ dg ≤ w.D ∧
    dg < instanceSize w) ∧
  (∃ L, (∀ i, (info i).len = L) ∧ (∀ i, w.labels i < 2 ^ L) ∧
    L ≤ 4 * Nat.log2 (instanceSize w) + 4)

/-- **Piece (b): terminating leader election without `λ`** ([Chand2025Trees] Thm 4.7 and §4.3,
with the label length found by the agents): from the dispersed start with record `0`, all agents
switch in one round `T ≤ C (n log n + D log² n) + C`, back on their start nodes, knowing a
`LeaderPost` (read by `info`), with records of `O(log n)` bits. -/
def LeaderPhaseExists : Prop :=
  ∃ step : Step, ∃ done : ℕ → Bool, ∃ info : ℕ → LeaderInfo, ∃ C : ℕ,
    ∀ w : GraphAgentInstance, Admitted w →
      ∃ T, T ≤ C * (instanceSize w * Nat.log2 (instanceSize w) +
          w.D * Nat.log2 (instanceSize w) ^ 2) + C ∧
        PhaseEnds step done w (homeConf w fun _ => 0) T ∧
        (∀ i, (runFrom step w (homeConf w fun _ => 0) T i).1 = w.start i) ∧
        LeaderPost w (fun i => info (runFrom step w (homeConf w fun _ => 0) T i).2) ∧
        RecBound step w (homeConf w fun _ => 0) T (C * Nat.log2 w.n + C)

/-- **Piece (c): the O(diam·Δ) BFS ([Chand2025Trees] §5 citing [8]) with the O(m log n)
cutoff** (Alg. 8 lines 2-3): from the start nodes with the records `encInfo (info i)` of a
`LeaderPost`, by a round `T ≤ C min(diam·D, m log n) + C` either a BFS tree is known by ports
from `T` on and the agents never become `done` (success), or all agents switch in round `T`,
back on their start nodes, `back` returns their input record, and `m log n ≤ C diam·D + C`
(the cutoff is reached only when the level-propagation BFS is not slower). -/
def DegBfsExists : Prop :=
  ∃ step : Step, ∃ out : Out, ∃ done : ℕ → Bool, ∃ back : ℕ → ℕ, ∃ C : ℕ,
    ∀ w : GraphAgentInstance, Admitted w → ∀ info : Fin w.team → LeaderInfo, LeaderPost w info →
      ∃ T, T ≤ C * min (graphDiameter w.H * w.D)
          (instanceEdges w * Nat.log2 (instanceSize w)) + C ∧
        (((∀ t i, done (runFrom step w (homeConf w fun i => encInfo (info i)) t i).2 = false) ∧
            BfsFrom step out w (homeConf w fun i => encInfo (info i)) T ∧
            RecBoundAll step w (homeConf w fun i => encInfo (info i)) (C * Nat.log2 w.n + C)) ∨
          (PhaseEnds step done w (homeConf w fun i => encInfo (info i)) T ∧
            (∀ i, (runFrom step w (homeConf w fun i => encInfo (info i)) T i).1 = w.start i) ∧
            (∀ i, back (runFrom step w (homeConf w fun i => encInfo (info i)) T i).2 =
              encInfo (info i)) ∧
            instanceEdges w * Nat.log2 (instanceSize w) ≤
              C * (graphDiameter w.H * w.D) + C ∧
            RecBound step w (homeConf w fun i => encInfo (info i)) T (C * Nat.log2 w.n + C)))

/-- **Piece (d): BFS by level propagation** ([Chand2025Trees] Alg. 7, Lemmas 5.1-5.2, with the
common length `L` of the `LeaderPost` for `log λ`): from the start nodes with the records
`encInfo (info i)`, a BFS tree is known by ports from a round `T ≤ C m log n + C` on, with
records of `O(log n)` bits. -/
def LevelBfsExists : Prop :=
  ∃ step : Step, ∃ out : Out, ∃ C : ℕ,
    ∀ w : GraphAgentInstance, Admitted w → ∀ info : Fin w.team → LeaderInfo, LeaderPost w info →
      ∃ T, T ≤ C * (instanceEdges w * Nat.log2 (instanceSize w)) + C ∧
        BfsFrom step out w (homeConf w fun i => encInfo (info i)) T ∧
        RecBoundAll step w (homeConf w fun i => encInfo (info i)) (C * Nat.log2 w.n + C)

end MobilityMatters.Survey.BfsAgents.DispersedAbs
