module

public import MobilityMatters.Survey.LeaderElectionAgents.Program.K24.Defs
public import MobilityMatters.Survey.LeaderElectionAgents.Program.K24.Run
public import MobilityMatters.Survey.LeaderElectionAgents.Program.K24.Home
public import MobilityMatters.Survey.LeaderElectionAgents.Program.K24.Ident
public import MobilityMatters.Survey.LeaderElectionAgents.Program.K24.Unique
public import MobilityMatters.Survey.LeaderElectionAgents.Program.K24.Disperse
public import MobilityMatters.Survey.LeaderElectionAgents.Program.K24.Cand
public import MobilityMatters.Survey.LeaderElectionAgents.Program.K24.DFS
public import MobilityMatters.Survey.LeaderElectionAgents.Program.K24.Walk
public import MobilityMatters.Survey.LeaderElectionAgents.Program.K24.Mem
public import MobilityMatters.Survey.LeaderElectionAgents.Program.K24.Bridge

@[expose] public section

/-!
# Leader election from an arbitrary start: the K24 program (hub task 2006, target file)

Source: [Kshemkalyani2024AgentLE] (arXiv 2403.13716v2, `arbitraryconfiguration.tex`), Alg. 1-6,
Lemmas 5-12, Theorem 2 (`O(m)` rounds, `O(n log n)` bits, any start, `k = n`).  Design held on 4 Dec
2026, released by the coordinator on 21 Dec 2026 (notes of task 2006).

`k24_meets` is the reusable result the row `obligation_Kshemkalyani2024AgentLE_no_knowledge_0`
(task 896) closes from, in the shape of `MisAgents.Program.Bridge.mis_bridge`: on every admitted
instance with `k = n`, `k24Alg` solves the goal of the family (exactly one agent, always the same,
carries the leader flag from some round on), within `K m + K` rounds and `K n (log₂ n + 1) + K`
register bits.

**The program is an own program, not a transcription of the source's algorithm**; its design
and its changes against the paper are recorded in the docstring of `K24/Defs.lean` (dispersion by
the ID-DFS rule, neighbour tables instead of home marks, a global-time meeting schedule, a walker
that waits at an unfilled node).  Model conventions of `model_no_knowledge` (audits #129, #271):
time is stabilisation (D1/D5), weaker than the source's termination; only `c = 2` of the label
range is formalised (D3); the degree bound `D` is given to the program (D2) but is not used by the
bounds, which read only `n` and `m`.

| source | Lean name | status |
|---|---|---|
| the program and the algorithm (Alg. 1-6, as changed in `Defs.lean`) | `k24Program`, `k24Alg` | DEFINED (`Defs.lean`) |
| core of Lemma 5 (meeting schedule) | `hbit_separates` | PROVED (`Defs.lean`) |
| the run, clock, frozen agents, away discipline | `KRun`, `KRun.rd_eq`, `KRun.frozen_le`, `KRun.away_ok` | PROVED (`Run.lean`) |
| homes never change (Lemma 12's home marks replaced) | `KRun.home`, `KRun.home_le` | PROVED (`Home.lean`) |
| walkers leave by real ports | `KRun.vports` | PROVED (`Ident.lean`) |
| neighbour tables are truthful (N2, part of Lemma 12) | `KRun.tab_ok` | PROVED (`Ident.lean`) |
| the identity a walker carries is truthful (N3, part of Lemma 12) | `KRun.hm_ok` | PROVED (`Ident.lean`) |
| homes unique (N1, part of Lemma 12) | `KRun.home_inj` | PROVED (`Unique.lean`) |
| a reader on an away walker's home carries its label (N4, part of Lemma 12) | `KRun.hm_walk` | PROVED (`Unique.lean`) |
| a seen port: the neighbour's table names the candidate (N5, part of Lemma 12) | `KRun.seen_tab` | PROVED (`Unique.lean`) |
| a reader in slot 0 reads the identity of its node right | `KRun.ident_home`, `KRun.ident_none_home` | PROVED (`Unique.lean`) |
| dispersion as a virtual ID-DFS run (Lemmas 9-11 replaced): round `3 t` simulates a rank-relabelled `IDDFS.IRun` | `KRun.toIRun`, `KRun.vsim` | PROVED (`Disperse.lean`) |
| all agents out of the dispersion by round `TD = 12 (∑ deg + k) + 21`, homes one per node and fixed afterwards | `KRun.dispersed`, `KRun.disperse` | PROVED (`Disperse.lean`) |
| candidates, structural: levels, `hdeg`, the survey (local minima), why a candidate gives up, the smallest key never gives up (parts of Lemmas 7-8) | `KRun.lvl_mono`, `KRun.hdeg_eq`, `KRun.surv_ok`, `KRun.sched_min`, `KRun.nonc_witness`, `KRun.cand_keep` | PROVED (`Cand.lean`) |
| candidates: surveys over by `TS`, meetings of adjacent equal-degree candidates (Lemma 5), start of the walk, no candidate left by `TC = O(m)`, some agent walks by `TC` (Lemmas 5-7) | `KRun.no_survey`, `KRun.meet`, `KRun.walk_start`, `KRun.no_cand`, `KRun.some_walk`, `KRun.cand_phase` | PROVED (`Cand.lean`) |
| global walk, pure DFS of one walker: finished at home within `2 (∑ deg + n + 1)` steps, every node covered, the window of every node | `dfs_run` | PROVED (`DFS.lean`) |
| global walk in the run: walkers follow the pure DFS, the `mx` bound, the top walker is the leader from `TC + O(m)` on (I4, winner's part) | `KRun.on_path`, `KRun.mx_bound`, `KRun.top_lead` | PROVED (`Walk.lean`) |
| global walk: every other agent steps down; one leader, all others non-candidates, from `TC + 12 + 9 Bd` on (I4 uniqueness, I5) | `KRun.other_nonc`, `KRun.walk_elect` | PROVED (`Walk.lean`) |
| register size `O(n log n)` (I1): bounded records, counter at most `TE ≤ 1000 (n + 1)⁴` | `KRun.bnd`, `KRun.rd_le`, `KRun.reg_le`, `KRun.TE_le` | PROVED (`Mem.lean`) |
| engine bridge: engine runs are `KRun`s; one leader from `TE ≤ 20000 m + 20000`; `O(n log n)` bits | `Bridge.toKRun`, `Bridge.run_goal`, `Bridge.reg_size`, `Bridge.k24_bridge` | PROVED (`Bridge.lean`) |
| [Kshemkalyani2024AgentLE] Theorem 2 for `k24Alg` in `model_no_knowledge` (any start, `k = n`, `O(m)` rounds, `O(n log n)` bits), under the model conventions above | `k24_meets` | PROVED |
-/

namespace MobilityMatters.Survey.LeaderElectionAgents.K24

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.LeaderElectionAgents.Models

/-- **[Kshemkalyani2024AgentLE] Theorem 2 for `k24Alg`** (the result the row
`obligation_Kshemkalyani2024AgentLE_no_knowledge_0` closes from): on every admitted instance with
`k = n`, the algorithm solves the leader election goal of `model_no_knowledge`, within `K m + K`
rounds, time-bounded, and with `K n (log₂ n + 1) + K` register bits (before the identifier
charge of the model). -/
theorem k24_meets :
    ∃ K : ℕ,
      ∀ w : GraphAgentInstance,
        parts_no_knowledge.instanceOk axes_no_knowledge w → w.team = w.n →
        (composeU axes_no_knowledge familyGoal false parts_no_knowledge).Solves k24Alg w ∧
        (composeU axes_no_knowledge familyGoal false parts_no_knowledge).time k24Alg w ≤
          K * instanceEdges w + K ∧
        (composeU axes_no_knowledge familyGoal false parts_no_knowledge).timeBounded k24Alg w ∧
        (composeU axes_no_knowledge familyGoal false parts_no_knowledge).bits k24Alg w ≤
          K * (w.n * (Nat.log2 w.n + 1)) + K :=
  Bridge.k24_bridge

end MobilityMatters.Survey.LeaderElectionAgents.K24
