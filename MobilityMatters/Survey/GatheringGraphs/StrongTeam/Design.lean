module

public import MobilityMatters.Survey.GatheringGraphs.StrongTeam.Runs
public import MobilityMatters.Survey.GatheringGraphs.StrongTeam.Labels
public import MobilityMatters.Survey.GatheringGraphs.FaultBudget.GroupRule
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Set.Finite.List

@[expose] public section

/-!
# Our repaired version of Algorithm GATHER of [Bouchard2022Polynomial], its obligations and the assembly

Hub task #7144. **Theorem 4.1 (p. 34) is not proved here.** The file defines *our repaired version of
GATHER* as one rule for `model_strongTeam`; it is not the printed algorithm. It names what has to be shown
of the runs of this rule (`Obligations`, 11 statements, none of them proved), and proves that these
statements give `bouchard41Strict`. No row of the survey is proved or booked. Pages are those of
`Bouchard2022Polynomial.pdf`.

## What differs from the printed algorithm

| Printed clause | Our clause | Reason |
| --- | --- | --- |
| follower, p. 10: invites, then attends | attends for `5X` rounds, then while a searcher is there | R1 |
| searcher, p. 11: stays while any follower shows the label | stays while a follower *that attends* shows it | R1 |
| follower, pp. 9, 11: map `IM(1, n)` | no map: walks along EXPLO, stops where one attends | R1, R2 |
| follower, p. 11: way back only if `w > 0` | the way back is always stored (`St.st`) | R3 |
| searcher, p. 9: `IM(0, n)` records every label | records labels up to its own | R5 |
| GROUP, p. 10: the numbers `S` and `H` | `steps`, `hold` | fit the new clauses |
| MERGE, p. 21: lists `H`, `I` of all labels | count, rank and the `quorum` smallest labels up to the own one | R5 |
| MERGE, p. 21: a list counts with a quarter of its agents | a size `s` counts with `⌈s / 5⌉` agents | R5: four tours |
| MERGE, p. 21: two halves of a group vote in turn | four tours, by rank mod 4 | enough supporters stay |
| MERGE, p. 21: ties by the label lists | ties by the later start, then by the smallest labels | R5 |
| Algorithm 3, lines 12-13, p. 27: GROUP, MERGE once in a block | twice, with `ρ` and with `1 - ρ` | R5 |
| Algorithm 3, line 27, p. 27: length of a block | `blockLen` | fits the new lengths |

Phase Build-up (p. 12), LEARN, CHECK-GATHERING (p. 28) and the rest of Algorithm 3 (p. 27) are as printed.

## The reasons

* **R1. Theorem 3.1 (p. 19) is false as printed**: refuted by hand and by simulation, NOT formalised. A
  follower records only followers in state Wait-for-attendees (`IM(1, n)`, p. 9), but a searcher stays with
  any follower that shows its label (p. 11). So a Byzantine follower that shows state Invite for ever holds
  the searchers, and the good followers never see it; p. 16 (proof of Claim 4) says that their maps are
  useful. **Counterexample:** `f = 1`, `x = 4`, `T = 1`; the oriented ring with 8 nodes (port 0 clockwise,
  port 1 back); `7 = (x - 1)(f + 1) + 1` good agents with labels `1, …, 7` on 7 distinct nodes, one of them
  with `bin = 1` and the others with `bin = 0`, all start in one round. The Byzantine agent stays on the 8th
  node and shows label `0` and a follower in state Invite. The searcher goes there in every step and never
  updates its map. Each good follower sees no searcher at the end of Invite, enters Search-for-a-group,
  gets an empty map and stays at home. The followers move only inside `IM(1, n)`, all in the same rounds and
  by the same shift, so they are always on distinct nodes. At most 2 good agents are ever together, and at
  most 2 leave GROUP together; the theorem claims `x - f = 3`. This does not refute Theorem 4.1.
* **R2.** P. 17 bounds the updates of a follower by the Byzantine labels, but good followers that have left
  are recorded too, and with shared starts there may be more of them than nodes.
* **R3.** P. 11: the interrupt of Search-for-a-group during `IM(1, n)` finds `w = 0` away from the initial
  node.
* **R4.** P. 16, Claim 3 takes the first follower that starts; the argument needs the good follower with the
  smallest label. `Lemma35` is stated for it.
* **R5. A remark on our model, not an error of the paper.** The printed searcher stores the labels that it
  reads (p. 9), and MERGE stores lists of labels (p. 21). A Byzantine agent can show any number, so this
  register is unbounded over the runs of an instance, and the model (deviation D3 of `StrongTeamRows.lean`)
  does not count such a program as a solution. Here an agent stores no foreign label above its own. This is
  why each block runs GROUP and MERGE twice: in one half the good agent with the smallest label is a
  follower. The new MERGE compares towers on the spot.

**Where each counter is capped** (`gather_capped`, `frozen`): `age`, `clk` by `lastAge`; `st`, `blen`,
`sidx` and the second entries of `Z` by the length of EXPLO; `cnt`, `rank`, `gam` by the team; `sel` by five
times the team; the labels in `Z` and `low` by the own label; `om` by the number of blocks; `run` by
`3 * learnWin`.

## Status

| Source | Lean name | Status |
| --- | --- | --- |
| GROUP, pp. 10-12 | `followStep`, `searchStep`, `groupStep`, `buildStep` | DEFINED, repaired |
| MERGE, p. 21 | `mergeMove`, `mergeEnds`, `mergeStep` | DEFINED, a different procedure |
| LEARN, CHECK-GATHERING, p. 28 | `learnStep`, `waitStep`, `checkStep` | DEFINED, as printed |
| GATHER, p. 27 | `step`, `act`, `gather`, `gatherAlgo` | DEFINED, repaired |
| Lemma 4.1, p. 29 | `Lemma41` | PROVED in `Timeline.lean` (`timeline_lemma41`) |
| clock of one agent | `HalfClock` | PROVED in `Timeline.lean` (`timeline_halfClock`) |
| registers of one agent, p. 27 | `Registers` | PROVED in `Timeline.lean` (`timeline_registers`) |
| Lemma 3.5, p. 15 | `Lemma35` | PROVED in `GroupMeet.lean` (`groupMeet_lemma35`); repaired |
| Lemma 3.6, p. 18 | `Lemma36` | PROVED in `GroupTowers.lean` (`groupTowers_lemma36`); for `Towers` |
| Theorem 3.2, p. 21 | `Theorem32` | PROVED in `MergeAll.lean` (`mergeAll_theorem32`); new MERGE, other hypothesis |
| LEARN at one node, p. 28 | `LearnRule` | PROVED in `LearnCheck.lean` (`LearnCheck.learnRule`) |
| CHECK-GATHERING at one node, p. 28 | `CheckRule` | PROVED in `LearnCheck.lean` (`LearnCheck.checkRule`) |
| Lemma 4.3, p. 30 | `Lemma43` | PROVED in `LearnLemmas.lean` (`learnLemmas_lemma43`) |
| Lemma 4.4, p. 31 | `Lemma44` | PROVED in `LearnLemmas.lean` (`learnLemmas_lemma44`) |
| Lemma 4.5, p. 33 | `Lemma45` | PROVED in `LearnLemmas.lean` (`learnLemmas_lemma45`) |
| Theorem 3.1, p. 19, as printed | none | NOT STATED (R1) |
| Theorem 3.1, repaired | `Theorem31`, `theorem31_of` | PROVED (CONDITIONAL: `Obligations`; uses `Lemma35`, `Lemma36`) |
| Corollary 4.1, p. 30 | `corollary41` | PROVED (CONDITIONAL: `Obligations`) |
| Lemma 4.2, p. 30, for any `ρ` | `lemma42` | PROVED (CONDITIONAL: `Obligations`) |
| bounded register (D3) | `gather_capped`, `frozen` | PROVED |
| polynomial time, p. 36 | `total_poly` | PROVED |
| Theorem 4.1, p. 34 | `bouchard41Strict_of_obligations` | PROVED (CONDITIONAL: `Obligations`) |

`corollary41` uses `Lemma41`, `HalfClock`, `Lemma35`, `Lemma36`, `Theorem32`; `lemma42` uses the same
without `Lemma35`. The proofs of Section 4 (pp. 28-35) were read by hand and no gap was found; this is not a
proof.  Since then all statements above are proved for the repaired program, in the files named in the table,
and `Row.lean` puts them together without a hypothesis (hub tasks #7154 to #7159, #7168).

Every obligation speaks of all runs `Team`: dormant agents, shared starts, and at most `f` agents that walk
and show any label and any state in every round.
-/

namespace MobilityMatters.Survey.GatheringGraphs.StrongTeam.Design

open MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetModels
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows
open MobilityMatters.Survey.GatheringGraphs.StrongTeamRows
open MobilityMatters.Survey.GatheringGraphs.FaultBudget.Shared
open MobilityMatters.Survey.GatheringGraphs.FaultBudget.GroupRule (lab cnt cnt_eq)
open MobilityMatters.Survey.GatheringGraphs.StrongTeam.Runs
open MobilityMatters.Survey.GatheringGraphs.StrongTeam.Labels
open MobilityMatters.Survey.Rendezvous

/-! ## A. The durations -/

section numbers
variable (N : ℕ)

/-- `P(N)`, the number of moves of `EXPLO(N)` -/
noncomputable def walkLen : ℕ := (exploSeq N).length
/-- `X_N = P(N) + 1` (p. 6) -/
noncomputable def tX : ℕ := walkLen N + 1
/-- the rounds for which a searcher holds its target after all agents have settled -/
noncomputable def hold : ℕ := tX N * N * tX N + 1
/-- the length of one step of GROUP -/
noncomputable def stepLen : ℕ := 9 * tX N + hold N
/-- the number of steps of GROUP -/
noncomputable def steps : ℕ := tX N * N * (N * tX N) + 1
/-- the length of phase Process of GROUP -/
noncomputable def groupLen : ℕ := steps N * stepLen N
/-- two good agents start MERGE less than `shift` rounds apart -/
noncomputable def shift : ℕ := tX N + groupLen N
/-- the length of a tour of MERGE with the wait after it -/
noncomputable def slotLen : ℕ := 2 * tX N + shift N
/-- the round of MERGE in which a tower knows whether it has won -/
noncomputable def verdictAt : ℕ := 1 + shift N + 4 * slotLen N
/-- the start of the last tour of MERGE -/
noncomputable def finalAt : ℕ := verdictAt N + 1 + shift N
/-- the start of the walk to the winner -/
noncomputable def goAt : ℕ := finalAt N + 2 * tX N
/-- the round in which the winners leave MERGE -/
noncomputable def syncAt : ℕ := goAt N + tX N + shift N
/-- `M_N`: MERGE never takes longer -/
noncomputable def mergeLen : ℕ := syncAt N + shift N + 1
/-- the length of one half of a block: GROUP, MERGE and the wait after them -/
noncomputable def halfLen : ℕ := 2 * groupLen N + mergeLen N + 1
/-- `T_N`: two good agents start LEARN less than `learnWin` rounds apart -/
noncomputable def learnWin : ℕ := tX N + halfLen N
/-- the length of one block, that is of one iteration of the loop of Algorithm 3 -/
noncomputable def blockLen : ℕ := 2 * halfLen N + 3 * learnWin N + 3

end numbers

/-- the number of agents that have to vouch for a tower of size `s`: `⌈s / 5⌉` -/
def quorum (s : ℕ) : ℕ := (s + 4) / 5

/-- the number of bits of the transformed label -/
def codeLen (l : ℕ) : ℕ := (transformedLabel l).length

/-! ## B. The state -/

/-- the phases of an agent -/
inductive Ph
  | wake | group | build | merge | idle | learn | opt | pess | check | done | halt
  deriving DecidableEq

/-- a number for each phase -/
def Ph.code : Ph → ℕ
  | .wake => 0 | .group => 1 | .build => 2 | .merge => 3 | .idle => 4 | .learn => 5
  | .opt => 6 | .pess => 7 | .check => 8 | .done => 9 | .halt => 10

/-- the phase of a number -/
def Ph.ofCode : ℕ → Ph
  | 0 => .wake | 1 => .group | 2 => .build | 3 => .merge | 4 => .idle | 5 => .learn
  | 6 => .opt | 7 => .pess | 8 => .check | 9 => .done | _ => .halt

instance : Encodable Ph := Encodable.ofLeftInverse Ph.code Ph.ofCode fun p => by cases p <;> rfl

/-- the state of an agent; every agent shows it to the agents of its node -/
structure St where
  /-- the phase -/
  ph : Ph
  /-- the rounds since the wake-up -/
  age : ℕ
  /-- the rounds since the phase began -/
  clk : ℕ
  /-- the second half of the block -/
  h2 : Bool
  /-- the way back to the node on which the phase began -/
  st : List ℕ
  /-- `ρ` of Algorithm 3; `true` is the bit `1` -/
  rho : Bool
  /-- `ω` of Algorithm 3 -/
  om : ℕ
  /-- `γ` of Algorithm 3 -/
  gam : ℕ
  /-- the imperfect map of a searcher: pairs (label, number of moves of EXPLO) -/
  Z : Finset (ℕ × ℕ)
  /-- a follower that left its node, or a searcher that lost its target, in this step -/
  walk : Bool
  /-- the largest number of agents in phase Process met so far -/
  cnt : ℕ
  /-- the last round of phase Process with that number -/
  bclk : ℕ
  /-- the number of moves of EXPLO that lead to the node of that round -/
  blen : ℕ
  /-- the `quorum` smallest labels of the tower, among those at most the own label -/
  low : List ℕ
  /-- the number of smaller labels in the tower -/
  rank : ℕ
  /-- the agent saw a better tower -/
  lost : Bool
  /-- the agent is in the best tower -/
  won : Bool
  /-- the size of the best winner seen -/
  sel : ℕ
  /-- the number of moves that lead to it -/
  sidx : ℕ
  /-- the number of rounds in a row with an optimist -/
  run : ℕ
  /-- `run` reached `2 T_N` -/
  hit : Bool
  deriving DecidableEq

namespace St

/-- a state as a tuple -/
def toTuple (s : St) : (Ph × ℕ × ℕ × Bool × List ℕ × Bool × ℕ × ℕ) ×
    (Finset (ℕ × ℕ) × Bool × ℕ × ℕ × ℕ) × (List ℕ × ℕ × Bool × Bool × ℕ × ℕ × ℕ × Bool) :=
  ((s.ph, s.age, s.clk, s.h2, s.st, s.rho, s.om, s.gam), (s.Z, s.walk, s.cnt, s.bclk, s.blen),
    (s.low, s.rank, s.lost, s.won, s.sel, s.sidx, s.run, s.hit))

/-- the state of a tuple -/
def ofTuple : (Ph × ℕ × ℕ × Bool × List ℕ × Bool × ℕ × ℕ) ×
    (Finset (ℕ × ℕ) × Bool × ℕ × ℕ × ℕ) × (List ℕ × ℕ × Bool × Bool × ℕ × ℕ × ℕ × Bool) → St
  | ((a1, a2, a3, a4, a5, a6, a7, a8), (b1, b2, b3, b4, b5),
      (c1, c2, c3, c4, c5, c6, c7, c8)) =>
    ⟨a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, c1, c2, c3, c4, c5, c6, c7, c8⟩

instance : Encodable St := Encodable.ofLeftInverse toTuple ofTuple fun _ => rfl

/-- the state of a dormant agent -/
def init : St :=
  ⟨.wake, 0, 0, false, [], false, 0, 1, ∅, false, 0, 0, 0, [], 0, false, false, 0, 0, 0, false⟩

instance : Infinite St :=
  Infinite.of_injective (fun c : ℕ => { init with age := c }) fun _ _ h => congrArg St.age h

instance : Denumerable St := Denumerable.ofEncodableOfInfinite St

end St

/-- the number of the present block, from `0`; the `i` of Algorithm 3 is `blk + 1` -/
noncomputable def blk (N : ℕ) (s : St) : ℕ := (s.age - tX N) / blockLen N
/-- the rounds since the present block began -/
noncomputable def bclock (N : ℕ) (s : St) : ℕ := (s.age - tX N) % blockLen N
/-- a searcher; the roles are exchanged in the second half -/
def St.searcher (s : St) : Bool := xor s.rho s.h2
/-- a searcher in phase Process -/
def St.seeks (s : St) : Prop := s.ph = .group ∧ s.searcher = true
/-- a follower in phase Process that has not left its node in this step -/
def St.attends (s : St) : Prop := s.ph = .group ∧ s.searcher = false ∧ s.walk = false
/-- an agent at the node of its tower -/
def St.home (s : St) : Prop := s.ph = .merge ∧ s.st = []
/-- an agent that knows all of the `quorum` smallest labels of its tower -/
def St.upper (s : St) : Prop := s.low.length = quorum s.cnt

/-! ## C. What an agent reads off its node

Every use that the program makes of the other agents goes through `Obs`. For a fixed own label and state it
has finitely many values: a foreign label is read only if it is at most the own label. -/

/-- the information taken from the other agents of the node -/
structure Obs where
  /-- some agent is a searcher in phase Process -/
  seeker : Bool
  /-- some agent is a follower that attends -/
  host : Bool
  /-- the labels of these followers, up to the own label -/
  hosts : Finset ℕ
  /-- the number of the others in phase Process -/
  inGroup : ℕ
  /-- the smallest labels of the tower, up to the own label -/
  low : List ℕ
  /-- the number of smaller labels in the tower -/
  rank : ℕ
  /-- a better tower is on this node -/
  beaten : Bool
  /-- the own tower says that it has won -/
  mates : Bool
  /-- the size of the largest winner on this node -/
  winner : ℕ
  /-- the winner leaves MERGE in this round -/
  sync : Bool
  /-- the number of the others in state Learning -/
  learners : ℕ
  /-- some agent is in state Optimist -/
  optimist : Bool
  /-- more than `max {y | (5y+1)(y+1)+1 ≤ p}` agents transmit `3` -/
  sure : Bool

section obs
open Classical in
/-- the number of agents of `o` whose state has the property `P` -/
noncomputable def num (o : Multiset (Option ℕ × St)) (P : St → Prop) : ℕ :=
  (o.filter fun x => P x.2).card

open Classical in
/-- the labels up to `l` of the agents of `o` whose state has the property `P` -/
noncomputable def labels (l : ℕ) (o : Multiset (Option ℕ × St)) (P : St → Prop) : Multiset ℕ :=
  ((o.filter fun x => P x.2).map fun x => x.1.getD 0).filter (· ≤ l)

/-- the towers of size `s.cnt` that start in this round -/
def Census (s x : St) : Prop := x.ph = .merge ∧ x.clk = 0 ∧ x.cnt = s.cnt

/-- a better tower is vouched for: larger, or as large and started later, or as large, started in the
same round and with smaller labels -/
def Beaten (o : Multiset (Option ℕ × St)) (s : St) : Prop :=
  (∃ c, s.cnt < c ∧ quorum c ≤ num o fun x => x.home ∧ x.cnt = c) ∨
  (∃ m < s.clk, quorum s.cnt ≤ num o fun x => x.home ∧ x.cnt = s.cnt ∧ x.clk = m) ∨
  (s.upper ∧ ∃ K < s.low,
    quorum s.cnt ≤ num o fun x => x.home ∧ x.cnt = s.cnt ∧ x.clk = s.clk ∧ x.upper ∧ x.low = K)

open Classical in
/-- the observation of an agent with label `l` and state `s` -/
noncomputable def obs (N l : ℕ) (o : Multiset (Option ℕ × St)) (s : St) : Obs where
  seeker := decide (∃ x ∈ o, x.2.seeks)
  host := decide (∃ x ∈ o, x.2.attends)
  hosts := (labels l o St.attends).toFinset
  inGroup := num o fun x => x.ph = .group
  low := ((l ::ₘ labels l o (Census s)).sort).take (quorum s.cnt)
  rank := ((labels l o (Census s)).filter (· < l)).card
  beaten := decide (Beaten o s)
  mates := decide (quorum s.cnt ≤ num o fun x =>
    x.home ∧ x.cnt = s.cnt ∧ x.clk = s.clk ∧ x.upper ∧ x.lost = false)
  winner := (((o.map fun x => x.2.cnt).filter fun c =>
    quorum c ≤ num o fun x => x.ph = .merge ∧ x.won = true ∧ x.cnt = c)).sup
  sync := decide (0 < s.sel ∧ quorum s.sel ≤ num o fun x =>
    x.ph = .merge ∧ x.won = true ∧ x.cnt = s.sel ∧ x.clk = syncAt N)
  learners := num o fun x => x.ph = .learn
  optimist := decide (∃ x ∈ o, x.2.ph = .opt)
  sure := decide (guessFaults (o.card + 1) <
    num ((none, s) ::ₘ o) fun x => x.ph = .check ∧ x.om = 3)

end obs

/-! ## D. The rule -/

section rule
variable (N D d : ℕ) (arr : Fin D → Fin D)

/-- the next move of EXPLO(N) away from the node on which the phase began -/
noncomputable def adv (s : St) : St × AgentAct (Fin D) :=
  ({ s with st := pushOf d arr (portAct D d ((exploSeq N).getD s.st.length 0)) :: s.st },
    portAct D d ((exploSeq N).getD s.st.length 0))

/-- one move back -/
def back (s : St) : St × AgentAct (Fin D) := ({ s with st := s.st.tail }, popAct D (s.st.headD 0))

/-- a tour: EXPLO(N) and the way back, in the rounds `0, …, 2 X_N - 1` -/
noncomputable def tour (r : ℕ) (s : St) : St × AgentAct (Fin D) :=
  if r < walkLen N then adv N D d arr s else if r = walkLen N then (s, .stay) else back D s

/-- **GROUP, a follower** in round `c` of a step (pp. 10-11) -/
noncomputable def followStep (ob : Obs) (c : ℕ) (s : St) : St × AgentAct (Fin D) :=
  if c < 5 * tX N then (s, .stay)
  else if c < 8 * tX N + hold N then
    if s.walk = false then ({ s with walk := !ob.seeker }, .stay)
    else if c < 6 * tX N ∨ ob.host = true ∨ walkLen N ≤ s.st.length then (s, .stay)
    else adv N D d arr s
  else back D s

/-- the smallest label of a map -/
noncomputable def mapLabel (Z : Finset (ℕ × ℕ)) : ℕ := sInf {a | ∃ j, (a, j) ∈ Z}
/-- the index of a map (Definition 3.2, p. 10) -/
noncomputable def mapIndex (Z : Finset (ℕ × ℕ)) : ℕ := sInf {j | (mapLabel Z, j) ∈ Z}

/-- **GROUP, a searcher** in round `c` of step `σ` (pp. 11-12) -/
noncomputable def searchStep (ob : Obs) (σ c : ℕ) (s : St) : St × AgentAct (Fin D) :=
  if c < tX N then (s, .stay)
  else if c < 3 * tX N then
    if σ = 0 then
      tour N D d arr (c - tX N) (if c - tX N ≤ walkLen N then
        { s with Z := s.Z ∪ ob.hosts.image fun a => (a, s.st.length) } else s)
    else (s, .stay)
  else if c < 4 * tX N then
    if s.Z.Nonempty ∧ s.st.length < mapIndex s.Z then adv N D d arr s else (s, .stay)
  else if c < 7 * tX N + hold N then
    if s.walk = true then back D s
    else if s.Z.Nonempty ∧ mapLabel s.Z ∉ ob.hosts then
      ({ s with Z := s.Z.erase (mapLabel s.Z, mapIndex s.Z), walk := true }, .stay)
    else (s, .stay)
  else back D s

/-- the start of GROUP -/
def startGroup (half : Bool) (s : St) : St :=
  { s with
    ph := .group, clk := 0, h2 := half, st := [], Z := ∅, walk := false, cnt := 0, bclk := 0,
    blen := 0 }

/-- the start of block `b`: lines 8-11 of Algorithm 3 -/
def startBlock (l b : ℕ) (s : St) : St :=
  startGroup false (if b % 3 = 0 then
    { s with om := 0, rho := ((transformedLabel l)[b / 3]?).getD false } else s)

/-- **GROUP, phase Process** (pp. 10-12), with the record of the largest meeting -/
noncomputable def groupStep (ob : Obs) (s : St) : St × AgentAct (Fin D) :=
  let c := s.clk % stepLen N
  let s1 := if s.cnt ≤ ob.inGroup + 1 then
    { s with cnt := ob.inGroup + 1, bclk := s.clk, blen := s.st.length } else s
  let r := if s.searcher = true then searchStep N D d arr ob (s.clk / stepLen N) c s1
    else followStep N D d arr ob c s1
  let s2 := if c + 1 = stepLen N then { r.1 with walk := false, st := [] } else r.1
  (if s.clk + 1 = groupLen N then { s2 with ph := .build, clk := 0, st := [] }
    else { s2 with clk := s.clk + 1 }, r.2)

/-- **GROUP, phase Build-up** (p. 12): back to the largest meeting, at the same distance in time -/
noncomputable def buildStep (s : St) : St × AgentAct (Fin D) :=
  let r := if s.clk < s.blen then adv N D d arr s else (s, .stay)
  (if s.clk = s.bclk then
    { r.1 with
      ph := .merge, clk := 0, st := [], low := [], rank := 0, lost := false, won := false,
      sel := 0, sidx := 0 }
    else { r.1 with clk := s.clk + 1 }, r.2)

/-- MERGE before the agent leaves it -/
noncomputable def mergeMove (ob : Obs) (s : St) : St × AgentAct (Fin D) :=
  if s.clk = 0 then ({ s with low := ob.low, rank := ob.rank }, .stay)
  else if s.clk < 1 + shift N then (s, .stay)
  else if s.clk < verdictAt N then
    let r := (s.clk - (1 + shift N)) % slotLen N
    if (s.clk - (1 + shift N)) / slotLen N = s.rank % 4 ∧ r < 2 * tX N then
      tour N D d arr r (if r ≤ walkLen N then { s with lost := s.lost || ob.beaten } else s)
    else (s, .stay)
  else if s.clk = verdictAt N then
    ({ s with won := !s.lost && (decide (s.low.length = quorum s.cnt) || ob.mates) }, .stay)
  else if s.won = true ∨ s.clk < finalAt N then (s, .stay)
  else if s.clk < goAt N then
    tour N D d arr (s.clk - finalAt N) (if s.clk - finalAt N ≤ walkLen N ∧ s.sel < ob.winner then
      { s with sel := ob.winner, sidx := s.st.length } else s)
  else if s.clk < goAt N + tX N ∧ s.st.length < s.sidx then adv N D d arr s
  else (s, .stay)

/-- the agent leaves MERGE in this round -/
def mergeEnds (ob : Obs) (s : St) : Prop :=
  if s.won = true then s.clk = syncAt N
  else goAt N + tX N ≤ s.clk ∧ (ob.sync = true ∨ s.clk = syncAt N + shift N)

open Classical in
/-- **MERGE** (replaces Section 3.2, pp. 19-23) -/
noncomputable def mergeStep (ob : Obs) (s : St) : St × AgentAct (Fin D) :=
  let r := mergeMove N D d arr ob s
  (if mergeEnds N ob s then
    { r.1 with ph := if s.h2 = true then .learn else .idle, clk := 0, st := [] }
    else { r.1 with clk := s.clk + 1 }, r.2)

/-- the wait at the end of a half and at the end of a block (line 27) -/
noncomputable def idleStep (l : ℕ) (s : St) : St :=
  if s.h2 = false ∧ bclock N s + 1 = halfLen N then startGroup true s
  else if bclock N s + 1 = blockLen N then startBlock l (blk N s + 1) s
  else { s with clk := s.clk + 1 }

/-- the condition of state Learning for state Optimist (p. 28), with `x` agents seen -/
def Doubt (l b om z x : ℕ) : Prop := om ≠ 0 ∨ (3 * codeLen l < 2 * (b + 1) ∧ z ≤ x + guessFaults z)

open Classical in
/-- **LEARN, state Learning** (p. 28) -/
noncomputable def learnStep (l : ℕ) (ob : Obs) (s : St) : St :=
  let x := ob.learners + 1
  let z := max s.gam x
  { s with
    gam := z, clk := 0, run := 0, hit := false,
    ph := if Doubt l (blk N s) s.om z x then .opt else .pess }

/-- **LEARN, states Optimist and Pessimist** (p. 28), and lines 15-20 of Algorithm 3 -/
noncomputable def waitStep (ob : Obs) (s : St) : St :=
  let run := if ob.optimist = true then s.run + 1 else 0
  let hit := decide (s.ph = .opt) || s.hit || decide (2 * learnWin N ≤ run)
  if s.clk + 1 = 3 * learnWin N then
    { s with
      rho := !hit, om := if hit = true then s.om + 1 else s.om, run := 0, hit := false, clk := 0,
      ph := if blk N s % 3 = 2 then .check else .idle }
  else { s with run := run, hit := hit, clk := s.clk + 1 }

/-- **CHECK-GATHERING** (p. 28) -/
def checkStep (ob : Obs) (s : St) : St :=
  { s with clk := 0, ph := if (s.om = 2 ∨ s.om = 3) ∧ ob.sure = true then .done else .idle }

/-- one round of an agent that has not stopped, without the count of the rounds -/
noncomputable def step (l : ℕ) (ob : Obs) (s : St) : St × AgentAct (Fin D) :=
  match s.ph with
  | .wake => if s.clk < walkLen N then
      ({ s with clk := s.clk + 1 }, portAct D d ((exploSeq N).getD s.clk 0))
    else (startBlock l 0 s, .stay)
  | .group => groupStep N D d arr ob s
  | .build => buildStep N D d arr s
  | .merge => mergeStep N D d arr ob s
  | .idle => (idleStep N l s, .stay)
  | .learn => (learnStep N l ob s, .stay)
  | .opt => (waitStep N ob s, .stay)
  | .pess => (waitStep N ob s, .stay)
  | .check => (checkStep ob s, .stay)
  | .done => (s, .stay)
  | .halt => (s, .stay)

/-- the last round of the loop of Algorithm 3 -/
noncomputable def lastAge (l : ℕ) : ℕ := tX N + 3 * codeLen l * blockLen N

end rule

/-- the agent has left the loop -/
def St.final (s : St) : Prop := s.ph = .done ∨ s.ph = .halt

instance : DecidablePred St.final := fun s => by unfold St.final; infer_instance

/-- the rule, as a function of the observation -/
noncomputable def act (N l D d : ℕ) (arr : Fin D → Fin D) (ob : Obs) (s : St) : St × AgentAct (Fin D) :=
  if s.final then (s, .stay)
  else if lastAge N l ≤ s.age then ({ s with ph := .halt }, .stay)
  else ({ (step N D d arr l ob s).1 with age := s.age + 1 }, (step N D d arr l ob s).2)

/-- **Our repaired version of GATHER** (p. 27) with the bound `N`; not the printed algorithm -/
noncomputable def gather (N : ℕ) : GroupRule St := fun l D d arr o s => act N l D d arr (obs N l o s) s

/-- an agent declares iff it is in phase `done` -/
def stop (s : St) : Bool := decide (s.ph = .done)

/-! ## E. The register is bounded -/

/-- the lists of at most `n` numbers up to `l` -/
theorem finite_lists (l n : ℕ) : {L : List ℕ | L.length ≤ n ∧ ∀ x ∈ L, x ≤ l}.Finite := by
  refine ((List.finite_length_le (Fin (l + 1)) n).image (List.map Fin.val)).subset ?_
  rintro L ⟨h1, h2⟩
  refine ⟨L.pmap (fun x hx => (⟨x, Nat.lt_succ_of_le hx⟩ : Fin (l + 1))) h2, by simpa using h1, ?_⟩
  rw [List.map_pmap]
  simp

/-- an observation as a tuple -/
def Obs.toTuple (x : Obs) : (Bool × Bool × Finset ℕ × ℕ × List ℕ × ℕ × Bool) ×
    (Bool × ℕ × Bool × ℕ × Bool × Bool) :=
  ((x.seeker, x.host, x.hosts, x.inGroup, x.low, x.rank, x.beaten),
    (x.mates, x.winner, x.sync, x.learners, x.optimist, x.sure))

theorem Obs.toTuple_injective : Function.Injective Obs.toTuple := by
  rintro ⟨⟩ ⟨⟩ h
  simp only [Obs.toTuple, Prod.mk.injEq] at h
  simp only [Obs.mk.injEq]
  tauto

theorem num_le (o : Multiset (Option ℕ × St)) (P : St → Prop) : num o P ≤ o.card := by
  classical exact Multiset.card_le_card (Multiset.filter_le _ _)

theorem mem_labels {l : ℕ} {o : Multiset (Option ℕ × St)} {P : St → Prop} {x : ℕ}
    (h : x ∈ labels l o P) : x ≤ l := by
  classical exact (Multiset.mem_filter.1 h).2

/-- **One decision has finitely many outcomes**, whatever the Byzantine agents show -/
theorem gather_capped (N : ℕ) (w : GraphAgentInstance) : Capped (gather N) False w := by
  classical
  intro j d arr s
  set l := w.labels j
  have hfin : (Set.range fun o : Views St False w => obs N l o.1 s).Finite := by
    refine Set.Finite.of_finite_image (f := Obs.toTuple) ?_ Obs.toTuple_injective.injOn
    refine (((Set.toFinite (Set.univ : Set Bool)).prod ((Set.toFinite (Set.univ : Set Bool)).prod
      ((Finset.finite_toSet (Finset.range (l + 1)).powerset).prod ((Set.finite_Iic w.team).prod
      ((finite_lists l (quorum s.cnt)).prod ((Set.finite_Iic w.team).prod
      (Set.toFinite (Set.univ : Set Bool)))))))).prod ((Set.toFinite (Set.univ : Set Bool)).prod
      ((Set.finite_Iic (5 * w.team)).prod ((Set.toFinite (Set.univ : Set Bool)).prod
      ((Set.finite_Iic w.team).prod (Set.toFinite (Set.univ : Set (Bool × Bool)))))))).subset ?_
    rintro _ ⟨_, ⟨⟨o, ho⟩, rfl⟩, rfl⟩
    have hc : o.card < w.team := ho.1
    have hn : ∀ P, num o P ≤ w.team := fun P => (num_le o P).trans hc.le
    have hl : ∀ P, (labels l o P).card ≤ w.team := fun P => by
      refine le_trans ?_ (hn P)
      exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (Multiset.card_map _ _).le
    refine ⟨⟨trivial, trivial, ?_, ?_, ⟨List.length_take_le _ _, fun x hx => ?_⟩, ?_, trivial⟩,
      ⟨trivial, ?_, trivial, ?_, trivial⟩⟩
    · simp only [Obs.toTuple, obs, Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff]
      intro x hx
      have := mem_labels (Multiset.mem_toFinset.1 (Finset.mem_coe.1 hx))
      simp only [Finset.coe_range, Set.mem_Iio]; omega
    · show (obs N l o s).inGroup ≤ _; exact hn fun x => x.ph = .group
    · have h1 := (Multiset.mem_sort _).1 (List.mem_of_mem_take hx)
      rcases Multiset.mem_cons.1 h1 with h1 | h1
      · exact h1.le
      · exact mem_labels h1
    · exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (hl _)
    · show (obs N l o s).winner ≤ _
      refine Multiset.sup_le.2 fun c hc' => ?_
      have h1 := (Multiset.mem_filter.1 hc').2.trans (hn _)
      unfold quorum at h1; omega
    · show (obs N l o s).learners ≤ _; exact hn fun x => x.ph = .learn
  refine (hfin.image fun ob => (act N l w.D d arr ob s).1).subset ?_
  rintro _ ⟨o, ho, rfl⟩
  exact ⟨_, ⟨⟨o, ho⟩, rfl⟩, rfl⟩

theorem act_final {N l D d : ℕ} {arr : Fin D → Fin D} {ob : Obs} {s : St} (h : s.final) :
    act N l D d arr ob s = (s, .stay) := ite_eq_left h

/-- outside the final phases the age counts the rounds, up to `lastAge` -/
theorem act_age {N l D d : ℕ} {arr : Fin D → Fin D} {ob : Obs} {s : St} (h : ¬ s.final) :
    (act N l D d arr ob s).1.final ∨
      ((act N l D d arr ob s).1.age = s.age + 1 ∧ s.age < lastAge N l) := by
  unfold act
  rw [ite_eq_right h]
  by_cases h1 : lastAge N l ≤ s.age
  · rw [ite_eq_left h1]; exact Or.inl (Or.inr rfl)
  · rw [ite_eq_right h1]; exact Or.inr ⟨rfl, by omega⟩

/-! ## F. Runs of the algorithm -/

/-- a run of GATHER by `k` agents -/
abbrev Run (N k : ℕ) (w : GraphAgentInstance) : Type := GroupRun St.init (gather N) stop k w
/-- the agents of such a run -/
abbrev Ag (N k : ℕ) : Type := Agent St.init (gather N) stop k

section runs
variable {N k f : ℕ} {w : GraphAgentInstance}
  {h : ((groupProgram St.init (gather N) stop).runAlgorithm k).program.agents = w.team}
  {e : Run N k w} {F : Set (Ag N k)}

/-- the good agents -/
abbrev Good (w : GraphAgentInstance) (i : Ag N k) : Prop := i ∈ goodTeamOf
  (p := ((groupProgram St.init (gather N) stop).runAlgorithm k).program) (w := w)

/-- **The setting of every obligation**: an admitted run of a strong team, with dormant agents, shared
starts and at most `f` walking agents that show any label and any state in every round -/
structure Team (N f : ℕ) (h : ((groupProgram St.init (gather N) stop).runAlgorithm k).program.agents
    = w.team) (e : Run N k w) (F : Set (Ag N k)) : Prop where
  run : StrongRun f h e F
  size : w.n ≤ N
  conn : w.H.Connected
  inj : Function.Injective w.labels
  many : 5 * f ^ 2 + 6 * f + 2 ≤ w.goodCount
  few : w.team ≤ w.goodCount + f

variable (e)

/-- the state that an agent shows -/
noncomputable abbrev S (t : ℕ) (i : Ag N k) : St := (shown e t i).2
/-- the round of the wake-up -/
noncomputable def wakeAt (i : Ag N k) : ℕ := sInf {t | i ∈ e.sched t}
/-- `r_{A,b+1}` of p. 29: the round in which `i` starts block `b` -/
noncomputable def blockStart (i : Ag N k) (b : ℕ) : ℕ := wakeAt e i + tX N + b * blockLen N
/-- the last round of block `b` -/
noncomputable def blockEnd (i : Ag N k) (b : ℕ) : ℕ := blockStart e i b + (blockLen N - 1)
/-- the start of a half of block `b` -/
noncomputable def halfStart (i : Ag N k) (b : ℕ) (hf : Bool) : ℕ :=
  blockStart e i b + if hf = true then halfLen N else 0

/-- every good agent starts block `b`, and the loop is not over -/
def Starts (h : ((groupProgram St.init (gather N) stop).runAlgorithm k).program.agents = w.team) (b : ℕ) :
    Prop := ∀ i, Good w i → b < 3 * codeLen (lab h i) ∧ (S e (blockStart e i b) i).ph = .group ∧
  (S e (blockStart e i b) i).clk = 0 ∧ (S e (blockStart e i b) i).h2 = false

/-- the agent is in phase Process of the given half of block `b` -/
def InHalf (N b : ℕ) (hf : Bool) (s : St) : Prop := s.ph = .group ∧ blk N s = b ∧ s.h2 = hf

/-- the agent starts MERGE in the given half of block `b` -/
def Merging (N b : ℕ) (hf : Bool) (s : St) : Prop :=
  s.ph = .merge ∧ s.clk = 0 ∧ blk N s = b ∧ s.h2 = hf

/-- the agent has just left MERGE in the given half of block `b` -/
def Left (N b : ℕ) (hf : Bool) (s : St) : Prop :=
  s.ph = (if hf = true then .learn else .idle) ∧ s.clk = 0 ∧ blk N s = b ∧ s.h2 = hf

open Classical in
/-- `x = 5f + 2` good agents in phase Process are on one node in one round -/
def Meets (f b : ℕ) (hf : Bool) : Prop := ∃ t v, 5 * f + 2 ≤
  (Finset.univ.filter fun i : Ag N k => Good w i ∧ agentPosition e t i = v ∧ InHalf N b hf (S e t i)).card

open Classical in
/-- **What GROUP leaves behind.** `s ≥ 5f + 2` is the largest count of a good agent, `t` the last round in
which a good agent with count `s` leaves GROUP, and each good agent that does so in round `t` has with it
all but at most `f` of the `s` agents. -/
def Towers (f b : ℕ) (hf : Bool) (t s : ℕ) : Prop := 5 * f + 2 ≤ s ∧
  (∃ i, Good w i ∧ Merging N b hf (S e t i) ∧ (S e t i).cnt = s) ∧
  (∀ i, Good w i → ∀ t', Merging N b hf (S e t' i) →
    (S e t' i).cnt < s ∨ ((S e t' i).cnt = s ∧ t' ≤ t)) ∧
  ∀ i, Good w i → Merging N b hf (S e t i) → (S e t i).cnt = s → s ≤
    (Finset.univ.filter fun j : Ag N k => Good w j ∧ agentPosition e t j = agentPosition e t i ∧
      Merging N b hf (S e t j) ∧ (S e t j).cnt = s).card + f

/-- all good agents leave MERGE in round `t` on node `v` -/
def Merged (b : ℕ) (hf : Bool) (t : ℕ) (v : Fin w.n) : Prop :=
  ∀ i, Good w i → agentPosition e t i = v ∧ Left N b hf (S e t i)

/-- `i` is in state Learning of block `b` in round `t` -/
def Learns (b t : ℕ) (i : Ag N k) : Prop := (S e t i).ph = .learn ∧ blk N (S e t i) = b

/-- LEARN of block `b` returned a pair whose first element is `0` -/
def Zero (b : ℕ) (i : Ag N k) : Prop := (S e (blockEnd e i b) i).rho = false

end runs

/-! ## G. The obligations -/

/-- **Lemma 4.1 (p. 29).** Every good agent wakes at most `P(N)` rounds after the first one, starts block
`0`, and starts block `b + 1` exactly `blockLen N` rounds after block `b`, unless a good agent declared or
its loop is over. -/
def Lemma41 : Prop := ∀ {N k f : ℕ} {w : GraphAgentInstance} {h} {e : Run N k w} {F}, Team N f h e F →
  (∀ i, Good w i → firstGoodWake e ≤ wakeAt e i ∧ wakeAt e i ≤ firstGoodWake e + walkLen N) ∧
  Starts e h 0 ∧
  ∀ b, Starts e h b → (∀ i, Good w i → b + 1 < 3 * codeLen (lab h i)) →
    (∀ i, Good w i → (S e (blockEnd e i b) i).ph ≠ .done) → Starts e h (b + 1)

/-- **The clock of a block** (one agent): it waits `X_N` rounds at the start of each half, keeps `ρ` until
the second half, starts the second half where it left the first MERGE, and comes to LEARN. -/
def HalfClock : Prop := ∀ {N k f : ℕ} {w : GraphAgentInstance} {h} {e : Run N k w} {F}, Team N f h e F →
  ∀ b, Starts e h b → ∀ i, Good w i →
    (∀ hf, ∀ r < tX N, agentPosition e (halfStart e i b hf + r) i = agentPosition e (halfStart e i b hf) i ∧
      InHalf N b hf (S e (halfStart e i b hf + r) i)) ∧
    (S e (halfStart e i b true) i).rho = (S e (blockStart e i b) i).rho ∧
    (∀ t, Left N b false (S e t i) → agentPosition e (halfStart e i b true) i = agentPosition e t i) ∧
    ∃ t, Learns e b t i

/-- **The registers between blocks** (one agent), lines 8-11 and 15-18 of Algorithm 3. -/
def Registers : Prop := ∀ {N k f : ℕ} {w : GraphAgentInstance} {h} {e : Run N k w} {F}, Team N f h e F →
  ∀ b, Starts e h b → ∀ i, Good w i →
    (b % 3 = 0 → (S e (blockStart e i b) i).om = 0 ∧
      (S e (blockStart e i b) i).rho = ((transformedLabel (lab h i))[b / 3]?).getD false) ∧
    (b = 0 → (S e (blockStart e i b) i).gam = 1) ∧
    ∀ b', b = b' + 1 → (S e (blockStart e i b) i).gam = (S e (blockEnd e i b') i).gam ∧
      (b % 3 ≠ 0 → (S e (blockStart e i b) i).om = (S e (blockEnd e i b') i).om ∧
        (S e (blockStart e i b) i).rho = (S e (blockEnd e i b') i).rho)

/-- **Lemma 3.5 (p. 15), repaired.** If the good agent with the smallest label is a follower and some good
agent is a searcher, then `5f + 2` good agents meet in phase Process. -/
def Lemma35 : Prop := ∀ {N k f : ℕ} {w : GraphAgentInstance} {h} {e : Run N k w} {F}, Team N f h e F →
  ∀ b hf, Starts e h b →
    (∃ i, Good w i ∧ (∀ j, Good w j → lab h i ≤ lab h j) ∧
      (S e (halfStart e i b hf) i).searcher = false) →
    (∃ j, Good w j ∧ (S e (halfStart e j b hf) j).searcher = true) → Meets e f b hf

/-- **Lemma 3.6 (p. 18).** After such a meeting GROUP leaves towers. -/
def Lemma36 : Prop := ∀ {N k f : ℕ} {w : GraphAgentInstance} {h} {e : Run N k w} {F}, Team N f h e F →
  ∀ b hf, Starts e h b → Meets e f b hf → ∃ t s, Towers e f b hf t s

/-- **Theorem 3.1 (p. 19), repaired**, with `x = 5f + 2`. -/
def Theorem31 : Prop := ∀ {N k f : ℕ} {w : GraphAgentInstance} {h} {e : Run N k w} {F}, Team N f h e F →
  ∀ b hf, Starts e h b →
    (∃ i, Good w i ∧ (∀ j, Good w j → lab h i ≤ lab h j) ∧
      (S e (halfStart e i b hf) i).searcher = false) →
    (∃ j, Good w j ∧ (S e (halfStart e j b hf) j).searcher = true) → ∃ t s, Towers e f b hf t s

/-- **Theorem 3.2 (p. 21)**, for the new MERGE: all good agents leave it in one round on one node. The
hypothesis `Towers` is not the hypothesis of the paper, which asks for `4f + 2` good agents that start MERGE
on one node in one round; the new MERGE needs `Towers`, and `Lemma36` supplies it. -/
def Theorem32 : Prop := ∀ {N k f : ℕ} {w : GraphAgentInstance} {h} {e : Run N k w} {F}, Team N f h e F →
  ∀ b hf t s, Starts e h b → Towers e f b hf t s → ∃ t' v, Merged e b hf t' v

/-- **LEARN (p. 28)** (one agent and its node). -/
def LearnRule : Prop := ∀ {N k f : ℕ} {w : GraphAgentInstance} {h} {e : Run N k w} {F}, Team N f h e F →
  ∀ b, Starts e h b → ∀ i, Good w i → ∀ t, Learns e b t i → ∀ x z,
    x = cnt e t (agentPosition e t i) (fun y => y.2.ph = .learn) →
    z = max (S e (blockStart e i b) i).gam x →
    t + 2 + 3 * learnWin N ≤ blockEnd e i b ∧
    (∀ r ≤ 3 * learnWin N + 1, agentPosition e (t + r) i = agentPosition e t i) ∧
    agentPosition e (blockEnd e i b) i = agentPosition e t i ∧
    (S e (blockEnd e i b) i).gam = z ∧
    (S e (blockEnd e i b) i).om = (S e (blockStart e i b) i).om +
      (if (S e (blockEnd e i b) i).rho = true then 0 else 1) ∧
    (Doubt (lab h i) b (S e (blockStart e i b) i).om z x →
      Zero e b i ∧ ∀ r < 3 * learnWin N, (S e (t + 1 + r) i).ph = .opt) ∧
    (¬ Doubt (lab h i) b (S e (blockStart e i b) i).om z x →
      (∀ r < 3 * learnWin N, (S e (t + 1 + r) i).ph = .pess) ∧
      (Zero e b i ↔ ∃ a ≤ learnWin N, ∀ r < 2 * learnWin N, ∃ j,
        agentPosition e (t + 1 + a + r) j = agentPosition e t i ∧ (S e (t + 1 + a + r) j).ph = .opt))

/-- **CHECK-GATHERING (p. 28)** (one agent and its node). -/
def CheckRule : Prop := ∀ {N k f : ℕ} {w : GraphAgentInstance} {h} {e : Run N k w} {F}, Team N f h e F →
  ∀ b, Starts e h b → b % 3 = 2 → ∀ i, Good w i → ∀ t, Learns e b t i → ∀ c, c = t + 1 + 3 * learnWin N →
    (S e c i).ph = .check ∧ (S e c i).om = (S e (blockEnd e i b) i).om ∧
    ((S e (c + 1) i).ph = .done ↔ ((S e c i).om = 2 ∨ (S e c i).om = 3) ∧
      guessFaults (here e c (agentPosition e c i)).card <
        cnt e c (agentPosition e c i) (fun y => y.2.ph = .check ∧ y.2.om = 3))

/-- **Lemma 4.3 (p. 30).** In the first block of a triple after which LEARN returned `0` to a good agent,
the good agents that enter state Optimist do so on one node. -/
def Lemma43 : Prop := ∀ {N k f : ℕ} {w : GraphAgentInstance} {h} {e : Run N k w} {F}, Team N f h e F →
  ∀ b, Starts e h b → (∀ b' < b, b' / 3 = b / 3 → ∀ i, Good w i → ¬ Zero e b' i) →
    ∃ v, ∀ i, Good w i → ∀ t, Learns e b t i → (S e (t + 1) i).ph = .opt → agentPosition e t i = v

/-- **Lemma 4.4 (p. 31).** If LEARN returned `0` to a good agent in block `3m + j`, `j < 2`, then in every
later block of the triple all good agents are together in LEARN, and it returns `0` to all of them. -/
def Lemma44 : Prop := ∀ {N k f : ℕ} {w : GraphAgentInstance} {h} {e : Run N k w} {F}, Team N f h e F →
  ∀ m j j', j < j' → j' ≤ 2 → Starts e h (3 * m + j) → (∃ i, Good w i ∧ Zero e (3 * m + j) i) →
    Starts e h (3 * m + j') →
    (∃ t v, Merged e (3 * m + j') true t v) ∧ ∀ i, Good w i → Zero e (3 * m + j') i

/-- **Lemma 4.5 (p. 33).** If a good agent declares in block `b`, then all good agents declare in one round
on one node, and no good agent declared before. -/
def Lemma45 : Prop := ∀ {N k f : ℕ} {w : GraphAgentInstance} {h} {e : Run N k w} {F}, Team N f h e F →
  ∀ b, Starts e h b → (∃ i, Good w i ∧ (S e (blockEnd e i b) i).ph = .done) →
    ∃ t v, (∀ j, Good w j → t ≤ blockEnd e j b ∧ (S e t j).ph = .done ∧ agentPosition e t j = v) ∧
      ∀ s < t, ∀ j, Good w j → (S e s j).ph ≠ .done

/-- **The obligations of the assembly.** None of them is proved in this file. -/
structure Obligations : Prop where
  lemma41 : Lemma41
  halfClock : HalfClock
  registers : Registers
  lemma35 : Lemma35
  lemma36 : Lemma36
  theorem32 : Theorem32
  learnRule : LearnRule
  checkRule : CheckRule
  lemma43 : Lemma43
  lemma44 : Lemma44
  lemma45 : Lemma45

/-! ## H. Counting good agents -/

section assembly
variable {N k f : ℕ} {w : GraphAgentInstance}
  {h : ((groupProgram St.init (gather N) stop).runAlgorithm k).program.agents = w.team}
  {e : Run N k w} {F : Set (Ag N k)}

theorem Team.notMem (T : Team N f h e F) {i : Ag N k} (hi : Good w i) : i ∉ F := T.run.notMem_of_good hi

/-- the number of good agents -/
theorem good_card (h : ((groupProgram St.init (gather N) stop).runAlgorithm k).program.agents = w.team) :
    (goodTeamOf (p := ((groupProgram St.init (gather N) stop).runAlgorithm k).program) (w := w)).card =
      w.goodCount := by
  rw [← Finset.card_map Fin.valEmbedding, ← Finset.card_range w.goodCount]
  congr 1
  ext x
  simp only [goodTeamOf, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hx
    exact ⟨⟨x, by have := w.hgoodCount; omega⟩, hx, rfl⟩

/-- the number of agents at a node with a property is at most the team -/
theorem cnt_le_team (h : ((groupProgram St.init (gather N) stop).runAlgorithm k).program.agents = w.team)
    (t : ℕ) (v : Fin w.n) (P : Option ℕ × St → Prop) [DecidablePred P] : cnt e t v P ≤ w.team := by
  classical
  rw [cnt_eq]
  exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin, h])

/-- all good agents are on `v` and show `P` -/
theorem goodCount_le_cnt
    (h : ((groupProgram St.init (gather N) stop).runAlgorithm k).program.agents = w.team)
    {t : ℕ} {v : Fin w.n} (P : Option ℕ × St → Prop) [DecidablePred P]
    (H : ∀ i : Ag N k, Good w i → agentPosition e t i = v ∧ P (shown e t i)) :
    w.goodCount ≤ cnt e t v P := by
  classical
  rw [cnt_eq, ← good_card (N := N) h]
  exact Finset.card_le_card fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, H i hi⟩

theorem here_card (t : ℕ) (v : Fin w.n) : (here e t v).card = cnt e t v (fun _ => True) := by
  classical
  unfold cnt; rw [Multiset.filter_true]

theorem strong_le {g : ℕ} (hg : 5 * f ^ 2 + 6 * f + 2 ≤ g) : (5 * f + 1) * (f + 1) + 1 ≤ g :=
  (strong_bound_eq f).le.trans hg

theorem five_le {g : ℕ} (hg : 5 * f ^ 2 + 6 * f + 2 ≤ g) : 5 * f + 2 ≤ g := by omega

theorem codeLen_eq (l : ℕ) : codeLen l = 4 * (Nat.log2 l + 1) + 8 := by
  unfold codeLen; rw [length_transformedLabel, length_labelCode]

theorem codeLen_mono {l l' : ℕ} (hl : l ≤ l') : codeLen l ≤ codeLen l' := by
  rw [codeLen_eq, codeLen_eq, Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  have := Nat.log_mono_right (b := 2) hl
  omega

/-! ## I. An agent that has stopped -/

/-- a dormant agent does not change -/
theorem sleep_same {i : Ag N k} {t : ℕ} (hf : e.FollowsStep t i) (hs : i ∉ e.sched t) :
    S e (t + 1) i = S e t i ∧ agentPosition e (t + 1) i = agentPosition e t i := by
  unfold S shown reportedLabel agentPosition
  rw [step_dormant hf hs]
  exact ⟨rfl, rfl⟩

/-- an agent that has left the loop never changes and never moves -/
theorem final_stays (T : Team N f h e F) {i : Ag N k} (hi : i ∉ F) {t : ℕ} (hs : (S e t i).final) :
    ∀ t' ≥ t, S e t' i = S e t i ∧ agentPosition e t' i = agentPosition e t i := by
  intro t' ht
  induction t', ht using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ t' _ ih =>
    by_cases ha : i ∈ e.sched t'
    · have h1 := step_awake (T.run.follows t' i hi) ha
      have hd : decision e t' i = (S e t' i, .stay) := act_final (by
        show (S e t' i).final; rw [ih.1]; exact hs)
      rw [hd] at h1
      exact ⟨(congrArg Prod.snd h1.2).trans ih.1, h1.1.trans ih.2⟩
    · have h1 := sleep_same (T.run.follows t' i hi) ha
      exact ⟨h1.1.trans ih.1, h1.2.trans ih.2⟩

/-- **The register is frozen** after `lastAge + 1` active rounds, in every run -/
theorem frozen (R : StrongRun f h e F) {i : Ag N k} (hi : i ∉ F) (t : ℕ) :
    ∃ s ≤ t, age e s i ≤ lastAge N (lab h i) + 1 ∧ (shown e t i).2 = (shown e s i).2 := by
  suffices H : ∀ t, (∃ s ≤ t, age e s i ≤ lastAge N (lab h i) + 1 ∧ S e t i = S e s i) ∧
      (¬ (S e t i).final → age e t i = (S e t i).age ∧ (S e t i).age ≤ lastAge N (lab h i)) from (H t).1
  intro t
  induction t with
  | zero =>
    have h0 : S e 0 i = St.init := congrArg Prod.snd (R.start_facts i).2
    have ha : age e 0 i = 0 := by simp [age]
    exact ⟨⟨0, le_rfl, by omega, rfl⟩, fun _ => by rw [h0, ha]; exact ⟨rfl, Nat.zero_le _⟩⟩
  | succ t ih =>
    obtain ⟨⟨s, hs, hK, heq⟩, hage⟩ := ih
    by_cases ha : i ∈ e.sched t
    · have h1 : S e (t + 1) i = (decision e t i).1 := congrArg Prod.snd (step_awake (R.follows t i hi) ha).2
      have h2 := (age_succ t i).1 ha
      have hl : (reportedLabel e t i).getD 0 = lab h i := by rw [R.label_true t hi]; rfl
      by_cases hf : (S e t i).final
      · have hd : decision e t i = (S e t i, .stay) := act_final hf
        have h3 : S e (t + 1) i = S e t i := by rw [h1, hd]
        exact ⟨⟨s, by omega, hK, h3.trans heq⟩, fun hn => absurd (h3 ▸ hf) hn⟩
      · obtain ⟨h4, h5⟩ := hage hf
        have h6 := act_age (N := N) (l := (reportedLabel e t i).getD 0)
          (arr := (PortGraph.mask w.G).rev (agentPosition e t i))
          (d := w.G.degree (agentPosition e t i))
          (ob := obs N ((reportedLabel e t i).getD 0) (others e t i) (S e t i)) hf
        rw [hl] at h6
        have h7 : (decision e t i).1 = (act N (lab h i) w.D (w.G.degree (agentPosition e t i))
            ((PortGraph.mask w.G).rev (agentPosition e t i))
            (obs N (lab h i) (others e t i) (S e t i)) (S e t i)).1 := by rw [← hl]; rfl
        rw [← h7, ← h1] at h6
        refine ⟨⟨t + 1, le_rfl, by omega, rfl⟩, fun hn => ?_⟩
        rcases h6 with h6 | h6
        · exact absurd h6 hn
        · omega
    · have h1 : shown e (t + 1) i = shown e t i := by
        unfold shown reportedLabel; rw [step_dormant (R.follows t i hi) ha]
      have h2 := (age_succ t i).2 ha
      have h3 : S e (t + 1) i = S e t i := congrArg Prod.snd h1
      rw [h3, h2]
      exact ⟨⟨s, by omega, hK, heq⟩, hage⟩

/-! ## J. Corollary 4.1 and Lemma 4.2 from the building blocks -/

variable (O : Obligations)
include O

/-- Theorem 3.1 from Lemmas 3.5 and 3.6 -/
theorem theorem31_of : Theorem31 := fun T b hf hS h1 h2 =>
  O.lemma36 T b hf hS (O.lemma35 T b hf hS h1 h2)

/-- `5f + 2` good agents that start a half on one node meet: they all wait there for `X_N` rounds -/
theorem meets_of_same (T : Team N f h e F) {b : ℕ} {hf : Bool} (hS : Starts e h b) {v : Fin w.n}
    (A : Finset (Ag N k)) (hA : 5 * f + 2 ≤ A.card)
    (hv : ∀ i ∈ A, Good w i ∧ agentPosition e (halfStart e i b hf) i = v) : Meets e f b hf := by
  classical
  refine ⟨firstGoodWake e + walkLen N + tX N + b * blockLen N + (if hf = true then halfLen N else 0), v,
    hA.trans (Finset.card_le_card fun i hi => ?_)⟩
  obtain ⟨hg, hp⟩ := hv i hi
  obtain ⟨h1, h2⟩ := (O.lemma41 T).1 i hg
  have h3 : firstGoodWake e + walkLen N + tX N + b * blockLen N + (if hf = true then halfLen N else 0) =
      halfStart e i b hf + (firstGoodWake e + walkLen N - wakeAt e i) := by
    unfold halfStart blockStart; omega
  obtain ⟨h4, h5⟩ := (O.halfClock T b hS i hg).1 hf (firstGoodWake e + walkLen N - wakeAt e i)
    (by unfold tX; omega)
  rw [h3]
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hg, h4.trans hp, h5⟩

/-- a meeting in the second half -/
theorem merged_of_meets_true (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) (H : Meets e f b true) :
    ∃ t v, Merged e b true t v := by
  obtain ⟨t, s, ht⟩ := O.lemma36 T b true hS H
  exact O.theorem32 T b true t s hS ht

/-- a meeting in the first half -/
theorem merged_of_meets_false (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) (H : Meets e f b false) :
    ∃ t v, Merged e b true t v := by
  obtain ⟨t, s, ht⟩ := O.lemma36 T b false hS H
  obtain ⟨t', v, hm⟩ := O.theorem32 T b false t s hS ht
  refine merged_of_meets_true O T hS (meets_of_same O T hS (v := v)
    (goodTeamOf (p := ((groupProgram St.init (gather N) stop).runAlgorithm k).program) (w := w)) ?_ ?_)
  · rw [good_card h]; exact five_le T.many
  · intro i hi
    exact ⟨hi, ((O.halfClock T b hS i hi).2.2.1 t' (hm i hi).2).trans (hm i hi).1⟩

omit O in
/-- the good agent with the smallest label -/
theorem exists_min (T : Team N f h e F) :
    ∃ i : Ag N k, Good w i ∧ ∀ j : Ag N k, Good w j → lab h i ≤ lab h j := by
  have hne : (goodTeamOf (p := ((groupProgram St.init (gather N) stop).runAlgorithm k).program)
      (w := w)).Nonempty := by
    rw [← Finset.card_pos, good_card h]; have := T.many; omega
  obtain ⟨i, hi, hm⟩ := Finset.exists_min_image _ (fun i => lab h i) hne
  exact ⟨i, hi, hm⟩

/-- **Corollary 4.1 (p. 30)** -/
theorem corollary41 (T : Team N f h e F) {b : ℕ} (hS : Starts e h b)
    (hd : ∃ i j : Ag N k, Good w i ∧ Good w j ∧
      (S e (blockStart e i b) i).rho ≠ (S e (blockStart e j b) j).rho) :
    ∃ t v, Merged e b true t v := by
  obtain ⟨c, hc, hm⟩ := exists_min T
  obtain ⟨d, hdg, hne⟩ : ∃ d : Ag N k, Good w d ∧
      (S e (blockStart e d b) d).rho ≠ (S e (blockStart e c b) c).rho := by
    obtain ⟨i, j, hi, hj, hij⟩ := hd
    by_cases h1 : (S e (blockStart e i b) i).rho = (S e (blockStart e c b) c).rho
    · exact ⟨j, hj, fun h2 => hij (h1.trans h2.symm)⟩
    · exact ⟨i, hi, h1⟩
  have hh : ∀ (hf : Bool) (i : Ag N k), Good w i → (S e (halfStart e i b hf) i).h2 = hf ∧
      (S e (halfStart e i b hf) i).rho = (S e (blockStart e i b) i).rho := by
    intro hf i hi
    have h1 := ((O.halfClock T b hS i hi).1 hf 0 (Nat.succ_pos _)).2.2.2
    refine ⟨h1, ?_⟩
    cases hf with
    | false => rfl
    | true => exact (O.halfClock T b hS i hi).2.1
  cases hr : (S e (blockStart e c b) c).rho with
  | false =>
    refine merged_of_meets_false O T hS (O.lemma35 T b false hS ⟨c, hc, hm, ?_⟩ ⟨d, hdg, ?_⟩)
    · unfold St.searcher; rw [(hh _ c hc).1, (hh _ c hc).2, hr]; rfl
    · rw [hr] at hne
      unfold St.searcher; rw [(hh _ d hdg).1, (hh _ d hdg).2, Bool.eq_true_of_not_eq_false hne]; rfl
  | true =>
    refine merged_of_meets_true O T hS (O.lemma35 T b true hS ⟨c, hc, hm, ?_⟩ ⟨d, hdg, ?_⟩)
    · unfold St.searcher; rw [(hh _ c hc).1, (hh _ c hc).2, hr]; rfl
    · rw [hr] at hne
      unfold St.searcher; rw [(hh _ d hdg).1, (hh _ d hdg).2, Bool.eq_false_of_not_eq_true hne]; rfl

open Classical in
/-- **Lemma 4.2 (p. 30)**, without a condition on `ρ` -/
theorem lemma42 (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) (v : Fin w.n)
    (hv : 5 * f + 2 ≤ (Finset.univ.filter fun i : Ag N k => Good w i ∧
      agentPosition e (blockStart e i b) i = v).card) : ∃ t v, Merged e b true t v :=
  merged_of_meets_false O T hS (meets_of_same O T hS (v := v) _ hv fun _ hi => (Finset.mem_filter.1 hi).2)

/-! ## K. Theorem 4.1 (p. 34) -/

omit O in
/-- after MERGE in the second half comes LEARN -/
theorem learns_of_merged {b t : ℕ} {v : Fin w.n} (H : Merged e b true t v) {i : Ag N k} (hi : Good w i) :
    Learns e b t i := ⟨(H i hi).2.1, (H i hi).2.2.2.1⟩

/-- the first property of the proof of Theorem 4.1: some good agent declares before the good agent with
the smallest label has finished its loop -/
theorem some_declares (T : Team N f h e F) {c : Ag N k} (hc : Good w c)
    (hm : ∀ j : Ag N k, Good w j → lab h c ≤ lab h j) :
    ∃ b < 3 * codeLen (lab h c), Starts e h b ∧
      ∃ i : Ag N k, Good w i ∧ (S e (blockEnd e i b) i).ph = .done := by
  by_contra hno
  push Not at hno
  have hgT : w.goodCount ≤ w.team := w.hgoodCount
  have hmany := T.many
  have hfew := T.few
  -- every block of the loop starts
  have hall : ∀ b < 3 * codeLen (lab h c), Starts e h b := by
    intro b
    induction b with
    | zero => intro _; exact (O.lemma41 T).2.1
    | succ b ih =>
      intro hb
      exact (O.lemma41 T).2.2 b (ih (by omega))
        (fun i hi => lt_of_lt_of_le hb (Nat.mul_le_mul_left 3 (codeLen_mono (hm i hi))))
        (hno b (by omega) (ih (by omega)))
  -- the values of `γ`
  have hup : ∀ b < 3 * codeLen (lab h c), ∀ i : Ag N k, Good w i →
      (S e (blockStart e i b) i).gam ≤ w.team ∧
      (S e (blockStart e i b) i).gam ≤ (S e (blockEnd e i b) i).gam ∧
      (S e (blockEnd e i b) i).gam ≤ w.team := by
    intro b
    induction b with
    | zero =>
      intro hb i hi
      obtain ⟨t, ht⟩ := (O.halfClock T 0 (hall 0 hb) i hi).2.2.2
      have h1 := (O.learnRule T 0 (hall 0 hb) i hi t ht _ _ rfl rfl).2.2.2.1
      have h2 := (O.registers T 0 (hall 0 hb) i hi).2.1 rfl
      have h3 := cnt_le_team (e := e) h t (agentPosition e t i) (fun y => y.2.ph = .learn)
      rw [h1, h2]
      exact ⟨by omega, le_max_left _ _, max_le (by omega) h3⟩
    | succ b ih =>
      intro hb i hi
      obtain ⟨t, ht⟩ := (O.halfClock T _ (hall _ hb) i hi).2.2.2
      have h1 := (O.learnRule T _ (hall _ hb) i hi t ht _ _ rfl rfl).2.2.2.1
      have h2 := ((O.registers T _ (hall _ hb) i hi).2.2 b rfl).1
      have h3 := cnt_le_team (e := e) h t (agentPosition e t i) (fun y => y.2.ph = .learn)
      have h4 := (ih (by omega) i hi).2.2
      rw [h1, h2]
      exact ⟨h4, le_max_left _ _, max_le h4 h3⟩
  -- another good agent, and the two positions of Proposition 2.1
  obtain ⟨d, hd, hdc⟩ := Finset.exists_mem_ne
    (s := goodTeamOf (p := ((groupProgram St.init (gather N) stop).runAlgorithm k).program) (w := w))
    (by rw [good_card h]; omega) c
  have hlt : lab h c < lab h d := lt_of_le_of_ne (hm d hd) fun he =>
    hdc (Fin.cast_injective h (T.inj he)).symm
  obtain ⟨p, q, hp, hq, hq', ⟨hp1, x1, y1, hx1, hy1, hxy1⟩, ⟨hq1, x2, y2, hx2, hy2, hxy2⟩⟩ :=
    transformedLabel_differ hlt
  have hcl := codeLen_eq (lab h c)
  rw [length_labelCode] at hp hq hq'
  have hmerge : ∀ r x y, r < codeLen (lab h c) → (transformedLabel (lab h c))[r]? = some x →
      (transformedLabel (lab h d))[r]? = some y → x ≠ y → ∃ t v, Merged e (3 * r) true t v := by
    intro r x y hr hx hy hxy
    have hb : 3 * r < 3 * codeLen (lab h c) := by omega
    have h3 : 3 * r % 3 = 0 := by omega
    have h4 : 3 * r / 3 = r := by omega
    refine corollary41 O T (hall _ hb) ⟨c, d, hc, hd, ?_⟩
    have h5 := ((O.registers T _ (hall _ hb) c hc).1 h3).2
    have h6 := ((O.registers T _ (hall _ hb) d hd).1 h3).2
    rw [h4] at h5 h6
    rw [h5, h6, hx, hy]
    exact hxy
  obtain ⟨t1, v1, M1⟩ := hmerge (p - 1) x1 y1 (by omega) hx1 hy1 hxy1
  obtain ⟨t2, v2, M2⟩ := hmerge (q - 1) x2 y2 (by omega) hx2 hy2 hxy2
  -- from the first gathering on, `γ` is at least the number of good agents
  have hseen : ∀ {b t v}, Merged e b true t v → ∀ i : Ag N k, Good w i →
      w.goodCount ≤ cnt e t (agentPosition e t i) (fun y => y.2.ph = .learn) := by
    intro b t v M i hi
    rw [(M i hi).1]
    exact goodCount_le_cnt h _ fun j hj => ⟨(M j hj).1, (M j hj).2.1⟩
  have hlow : ∀ b, 3 * (p - 1) < b → b < 3 * codeLen (lab h c) → ∀ i : Ag N k, Good w i →
      w.goodCount ≤ (S e (blockStart e i b) i).gam := by
    intro b
    induction b with
    | zero => intro h1; omega
    | succ b ih =>
      intro h1 h2 i hi
      rw [((O.registers T _ (hall _ h2) i hi).2.2 b rfl).1]
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h3 | h3
      · exact (ih h3 (by omega) i hi).trans (hup b (by omega) i hi).2.1
      · subst h3
        rw [(O.learnRule T _ (hall _ (by omega)) i hi t1 (learns_of_merged M1 hi) _ _ rfl rfl).2.2.2.1]
        exact (hseen M1 i hi).trans (le_max_right _ _)
  set b2 := 3 * (q - 1) with hb2
  have hb : b2 + 2 < 3 * codeLen (lab h c) := by omega
  have hS0 := hall b2 (by omega)
  -- the agent with the smallest label is an optimist in block `b2`
  have hC := O.learnRule T b2 hS0 c hc t2 (learns_of_merged M2 hc) _ _ rfl rfl
  have hdoubt : Doubt (lab h c) b2 (S e (blockStart e c b2) c).om
      (max (S e (blockStart e c b2) c).gam
        (cnt e t2 (agentPosition e t2 c) fun y => y.2.ph = .learn))
      (cnt e t2 (agentPosition e t2 c) fun y => y.2.ph = .learn) := by
    refine Or.inr ⟨by omega, ?_⟩
    have h1 := hseen M2 c hc
    have h2 := cnt_le_team (e := e) h t2 (agentPosition e t2 c) (fun y => y.2.ph = .learn)
    have h3 := (hup b2 (by omega) c hc).1
    have h4 := le_guessFaults (strong_le (f := f) (hmany.trans (h1.trans (le_max_right
      (S e (blockStart e c b2) c).gam _))))
    have h5 := max_le h3 h2
    omega
  obtain ⟨hzC, hoC⟩ := hC.2.2.2.2.2.1 hdoubt
  have hz0 : ∀ i : Ag N k, Good w i → Zero e b2 i := by
    intro i hi
    have hI := O.learnRule T b2 hS0 i hi t2 (learns_of_merged M2 hi) _ _ rfl rfl
    by_cases hD : Doubt (lab h i) b2 (S e (blockStart e i b2) i).om
      (max (S e (blockStart e i b2) i).gam
        (cnt e t2 (agentPosition e t2 i) fun y => y.2.ph = .learn))
      (cnt e t2 (agentPosition e t2 i) fun y => y.2.ph = .learn)
    · exact (hI.2.2.2.2.2.1 hD).1
    · refine (hI.2.2.2.2.2.2 hD).2.2 ⟨0, Nat.zero_le _, fun r hr => ⟨c, ?_, ?_⟩⟩
      · rw [show t2 + 1 + 0 + r = t2 + (1 + r) by omega, hC.2.1 _ (by omega), (M2 c hc).1, (M2 i hi).1]
      · rw [show t2 + 1 + 0 + r = t2 + 1 + r by omega]; exact hoC r (by omega)
  -- the two other blocks of the triple
  have hS1 := hall (b2 + 1) (by omega)
  have hS2 := hall (b2 + 2) hb
  obtain ⟨⟨t3, v3, M3⟩, hz1⟩ := O.lemma44 T (q - 1) 0 1 (by omega) (by omega) hS0 ⟨c, hc, hzC⟩ hS1
  obtain ⟨⟨t4, v4, M4⟩, hz2⟩ := O.lemma44 T (q - 1) 0 2 (by omega) (by omega) hS0 ⟨c, hc, hzC⟩ hS2
  have hom : ∀ i : Ag N k, Good w i → (S e (blockEnd e i (b2 + 2)) i).om = 3 := by
    intro i hi
    have a0 := (O.learnRule T _ hS0 i hi t2 (learns_of_merged M2 hi) _ _ rfl rfl).2.2.2.2.1
    have a1 := (O.learnRule T _ hS1 i hi t3 (learns_of_merged M3 hi) _ _ rfl rfl).2.2.2.2.1
    have a2 := (O.learnRule T _ hS2 i hi t4 (learns_of_merged M4 hi) _ _ rfl rfl).2.2.2.2.1
    have r0 := ((O.registers T _ hS0 i hi).1 (by omega)).1
    have r1 := (((O.registers T _ hS1 i hi).2.2 b2 rfl).2 (by omega)).1
    have r2 := (((O.registers T _ hS2 i hi).2.2 (b2 + 1) rfl).2 (by omega)).1
    have z0 : (S e (blockEnd e i b2) i).rho = false := hz0 i hi
    have z1 : (S e (blockEnd e i (b2 + 1)) i).rho = false := hz1 i hi
    have z2 : (S e (blockEnd e i (b2 + 2)) i).rho = false := hz2 i hi
    simp only [z0, z1, z2, Bool.false_eq_true, ite_false] at a0 a1 a2
    omega
  -- CHECK-GATHERING
  have hcheck := fun (i : Ag N k) (hi : Good w i) =>
    O.checkRule T _ hS2 (by omega) i hi t4 (learns_of_merged M4 hi) _ rfl
  have hpos : ∀ i : Ag N k, Good w i → agentPosition e (t4 + 1 + 3 * learnWin N) i = v4 := by
    intro i hi
    have := (O.learnRule T _ hS2 i hi t4 (learns_of_merged M4 hi) _ _ rfl rfl).2.1
      (3 * learnWin N + 1) le_rfl
    rw [show t4 + 1 + 3 * learnWin N = t4 + (3 * learnWin N + 1) by omega, this, (M4 i hi).1]
  have hdone : (S e (t4 + 1 + 3 * learnWin N + 1) c).ph = .done := by
    refine (hcheck c hc).2.2.2 ⟨Or.inr ((hcheck c hc).2.1.trans (hom c hc)), ?_⟩
    rw [hpos c hc, here_card]
    have h1 := goodCount_le_cnt (e := e) h (t := t4 + 1 + 3 * learnWin N) (v := v4)
      (fun y => y.2.ph = .check ∧ y.2.om = 3) fun j hj =>
        ⟨hpos j hj, (hcheck j hj).1, (hcheck j hj).2.1.trans (hom j hj)⟩
    have h2 := goodCount_le_cnt (e := e) h (t := t4 + 1 + 3 * learnWin N) (v := v4)
      (fun _ => True) fun j hj => ⟨hpos j hj, trivial⟩
    have h3 := cnt_le_team (e := e) h (t4 + 1 + 3 * learnWin N) v4 (fun _ => True)
    exact (guessFaults_bounds (strong_le hmany)
      (b := cnt e (t4 + 1 + 3 * learnWin N) v4 (fun _ => True) - w.goodCount)
      (by omega) (by omega)).2.trans_le h1
  have hle := (O.learnRule T _ hS2 c hc t4 (learns_of_merged M4 hc) _ _ rfl rfl).1
  refine hno _ hb hS2 c hc ?_
  rw [(final_stays T (T.notMem hc) (Or.inl hdone) _ (by omega)).1]
  exact hdone

/-- the rounds until all good agents have declared, for the bound `N` and the smallest good label `l` -/
noncomputable def total (N l : ℕ) : ℕ := walkLen N + tX N + 3 * codeLen l * blockLen N

/-- **Theorem 4.1 on one run**: a common stop at most `total` rounds after the first good wake-up -/
theorem common_stop (T : Team N f h e F) {c : Ag N k} (hc : Good w c)
    (hm : ∀ j : Ag N k, Good w j → lab h c ≤ lab h j) :
    ∃ R ≤ firstGoodWake e + total N (lab h c), SimultaneousStopAt e R := by
  obtain ⟨b, hb, hS, i, hi, hd⟩ := some_declares O T hc hm
  obtain ⟨t, v, h1, h2⟩ := O.lemma45 T b hS ⟨i, hi, hd⟩
  refine ⟨t, ?_, ⟨v, fun t' ht j hj => ?_⟩, fun j hj => ⟨?_, ?_⟩, fun s hs j hj _ => ?_⟩
  · have h3 := (h1 c hc).1
    have h4 := ((O.lemma41 T).1 c hc).2
    have h5 : (b + 1) * blockLen N ≤ 3 * codeLen (lab h c) * blockLen N := Nat.mul_le_mul_right _ hb
    rw [Nat.add_mul, Nat.one_mul] at h5
    unfold blockEnd blockStart at h3
    unfold total
    omega
  · rw [(final_stays T (T.notMem hj) (Or.inl (h1 j hj).2.1) t' ht).2]
    exact (h1 j hj).2.2
  · by_contra hn
    have h3 := congrArg (fun x : Option ℕ × St => x.2.ph) (T.run.dormant_facts (T.notMem hj) hn).2
    have h4 : (shown e t j).2.ph = .done := (h1 j hj).2.1
    simp only [h4] at h3
    exact absurd h3 (by decide)
  · rw [flag_eq]; exact decide_eq_true (h1 j hj).2.1
  · rw [flag_eq]; exact decide_eq_false (h2 s hs j hj)

end assembly

/-! ## L. The time is polynomial -/

/-- `g` is bounded by a polynomial -/
def PolyB (g : ℕ → ℕ) : Prop := ∃ c d, ∀ n, g n ≤ c * (n + 1) ^ d

theorem PolyB.const (a : ℕ) : PolyB fun _ => a := ⟨a, 0, fun n => by simp⟩
theorem PolyB.id : PolyB fun n => n := ⟨1, 1, fun n => by simp⟩
theorem PolyB.add {g g' : ℕ → ℕ} (h : PolyB g) (h' : PolyB g') : PolyB fun n => g n + g' n := by
  obtain ⟨c, d, h⟩ := h
  obtain ⟨c', d', h'⟩ := h'
  refine ⟨c + c', d + d', fun n => ?_⟩
  have h1 : (n + 1) ^ d ≤ (n + 1) ^ (d + d') := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
  have h2 : (n + 1) ^ d' ≤ (n + 1) ^ (d + d') := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
  rw [Nat.add_mul]
  exact Nat.add_le_add ((h n).trans (Nat.mul_le_mul_left _ h1)) ((h' n).trans (Nat.mul_le_mul_left _ h2))
theorem PolyB.mul {g g' : ℕ → ℕ} (h : PolyB g) (h' : PolyB g') : PolyB fun n => g n * g' n := by
  obtain ⟨c, d, h⟩ := h
  obtain ⟨c', d', h'⟩ := h'
  exact ⟨c * c', d + d', fun n => (Nat.mul_le_mul (h n) (h' n)).trans (by rw [pow_add]; ring_nf; rfl)⟩

theorem walkLen_poly : PolyB walkLen := ⟨exploC, 6, fun n => (exploSeq_isUXS.2.1 n).le⟩
theorem tX_poly : PolyB tX := walkLen_poly.add (.const 1)
theorem hold_poly : PolyB hold := ((tX_poly.mul .id).mul tX_poly).add (.const 1)
theorem stepLen_poly : PolyB stepLen := ((PolyB.const 9).mul tX_poly).add hold_poly
theorem steps_poly : PolyB steps := ((tX_poly.mul .id).mul (PolyB.id.mul tX_poly)).add (.const 1)
theorem groupLen_poly : PolyB groupLen := steps_poly.mul stepLen_poly
theorem shift_poly : PolyB shift := tX_poly.add groupLen_poly
theorem slotLen_poly : PolyB slotLen := ((PolyB.const 2).mul tX_poly).add shift_poly
theorem verdictAt_poly : PolyB verdictAt :=
  ((PolyB.const 1).add shift_poly).add ((PolyB.const 4).mul slotLen_poly)
theorem finalAt_poly : PolyB finalAt := (verdictAt_poly.add (.const 1)).add shift_poly
theorem goAt_poly : PolyB goAt := finalAt_poly.add ((PolyB.const 2).mul tX_poly)
theorem syncAt_poly : PolyB syncAt := (goAt_poly.add tX_poly).add shift_poly
theorem mergeLen_poly : PolyB mergeLen := (syncAt_poly.add shift_poly).add (.const 1)
theorem halfLen_poly : PolyB halfLen :=
  (((PolyB.const 2).mul groupLen_poly).add mergeLen_poly).add (.const 1)
theorem learnWin_poly : PolyB learnWin := tX_poly.add halfLen_poly
theorem blockLen_poly : PolyB blockLen :=
  (((PolyB.const 2).mul halfLen_poly).add ((PolyB.const 3).mul learnWin_poly)).add (.const 3)

/-- the bound `2 ^ 2 ^ GK` that the agents compute is at most `4 N ^ 2 + 2` (p. 24) -/
theorem bound_le (n : ℕ) : 2 ^ 2 ^ gk n ≤ 4 * n ^ 2 + 2 := by
  unfold gk
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have h0 : Nat.clog 2 n = 0 := Nat.clog_of_right_le_one (by omega) _
    rw [h0]; simp
  · have hc : 0 < Nat.clog 2 n := Nat.clog_pos one_lt_two hn
    have key : ∀ m, 0 < m → 2 ^ Nat.clog 2 m ≤ 2 * m := by
      intro m hm
      rcases Nat.lt_or_ge m 2 with h1 | h1
      · have : m = 1 := by omega
        subst this; simp
      · have h2 := Nat.pow_pred_clog_lt_self one_lt_two (x := m) h1
        have h3 : 0 < Nat.clog 2 m := Nat.clog_pos one_lt_two h1
        have h4 : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m).pred := by
          rw [← pow_succ', ← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_pos h3]
        omega
    calc 2 ^ 2 ^ Nat.clog 2 (Nat.clog 2 n) ≤ 2 ^ (2 * Nat.clog 2 n) :=
          Nat.pow_le_pow_right two_pos (key _ hc)
      _ = (2 ^ Nat.clog 2 n) ^ 2 := by rw [Nat.mul_comm, pow_mul]
      _ ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left (key n (by omega)) 2
      _ ≤ 4 * n ^ 2 + 2 := by nlinarith

/-- one polynomial for all bounds `n` and all smallest labels `l` -/
theorem total_poly : ∃ c d, ∀ n l, total (2 ^ 2 ^ gk n) l ≤ c * (n + Nat.size l + 1) ^ d := by
  obtain ⟨c, d, hL⟩ := blockLen_poly
  refine ⟨37 * (c * 4 ^ d), 2 * d + 1, fun n l => ?_⟩
  set M := n + Nat.size l + 1 with hM
  have h1 : 2 ^ 2 ^ gk n + 1 ≤ 4 * M ^ 2 := by
    have h2 := bound_le n
    have h3 : (n + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  have h4 : blockLen (2 ^ 2 ^ gk n) ≤ c * 4 ^ d * M ^ (2 * d) := by
    refine (hL _).trans ?_
    rw [Nat.mul_assoc, pow_mul, ← Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 d)
  have h5 : codeLen l ≤ 4 * Nat.size l + 12 := by
    rw [codeLen_eq]
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp
    · have := length_labelCode_eq_size (l := l) (by omega)
      rw [length_labelCode] at this
      omega
  have h6 : walkLen (2 ^ 2 ^ gk n) + tX (2 ^ 2 ^ gk n) ≤ blockLen (2 ^ 2 ^ gk n) := by
    unfold blockLen learnWin tX; omega
  have h7 : total (2 ^ 2 ^ gk n) l ≤ 37 * M * blockLen (2 ^ 2 ^ gk n) := by
    unfold total
    have h8 : 1 + 3 * codeLen l ≤ 37 * M := by omega
    calc _ ≤ blockLen (2 ^ 2 ^ gk n) + 3 * codeLen l * blockLen (2 ^ 2 ^ gk n) :=
          Nat.add_le_add_right h6 _
      _ = (1 + 3 * codeLen l) * blockLen (2 ^ 2 ^ gk n) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h8
  calc _ ≤ 37 * M * (c * 4 ^ d * M ^ (2 * d)) := h7.trans (Nat.mul_le_mul_left _ h4)
    _ = 37 * (c * 4 ^ d) * M ^ (2 * d + 1) := by ring

/-! ## M. The assembly -/

/-- the number with the binary string `K`, least significant bit first -/
def readBits (K : List Bool) : ℕ := K.foldr Nat.bit 0

theorem readBits_bits (n : ℕ) : readBits (Nat.bits n) = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [readBits]
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb]
    exact congrArg (Nat.bit b) ih

/-- the team that the program declares does not depend on the bound -/
theorem agents_gather (n n' : ℕ) : model_strongTeam.agents (teamProgram St.init (gather n) stop) =
    model_strongTeam.agents (teamProgram St.init (gather n') stop) := rfl

/-- **Our repaired version of GATHER as an advised algorithm**: the advice is `GK`, and
the program is `gather (2 ^ 2 ^ GK)` -/
noncomputable def gatherAlgo : AdvisedAlgo model_strongTeam where
  prog K := teamProgram St.init (gather (2 ^ 2 ^ readBits K)) stop
  oracle := gkOracle
  sameTeam _ := agents_gather _ _

theorem gatherAlgo_run (w : TeamInstance) :
    gatherAlgo.run w = teamProgram St.init (gather (2 ^ 2 ^ gk w.2.1)) stop := by
  show teamProgram St.init (gather (2 ^ 2 ^ readBits (gkOracle w))) stop = _
  unfold gkOracle; rw [readBits_bits]

/-- **The assembly.** The obligations give Theorem 4.1 (p. 34) with the simultaneous stop, with one program
and one polynomial for all `f`, `N` and graphs. -/
theorem bouchard41Strict_of_obligations (O : Obligations) : bouchard41Strict := by
  obtain ⟨c, d, hcd⟩ := total_poly
  refine ⟨c, d, gatherAlgo, rfl, ?_, fun w hw hst => ?_⟩
  · obtain ⟨w, hw, had, hst⟩ := strongTeam_inhabited
      (teamProgram St.init (gather (2 ^ 2 ^ gk 5)) stop) 0 5 (by unfold strongSize; omega)
    have hrun : gatherAlgo.run w = teamProgram St.init (gather (2 ^ 2 ^ gk 5)) stop := by
      rw [gatherAlgo_run, hw]
    exact ⟨w, hrun ▸ had, hst⟩
  · have hrun : gatherAlgo.run w = _ := gatherAlgo_run w
    rw [hrun] at hw ⊢
    obtain ⟨hsz, hag, hok⟩ := hw
    have hinj : Function.Injective w.1.labels := hok.2.1
    have hconn : w.1.H.Connected := hok.2.2.2.2.2.2.1 trivial
    set n := 2 ^ 2 ^ gk w.2.1 with hn
    refine solves_of_stop St.init (gather n) stop w
      ((Finset.univ.sup fun j : Fin w.1.team => lastAge n (w.1.labels j)) + 1) (time41 c d w)
      (gather_capped n w.1) (fun h e F R i hi t => ?_) (fun h e F R => ?_)
    · obtain ⟨s, h1, h2, h3⟩ := frozen R hi t
      refine ⟨s, h1, h2.trans (Nat.succ_le_succ ?_), h3⟩
      exact Finset.le_sup (f := fun j : Fin w.1.team => lastAge n (w.1.labels j)) (Finset.mem_univ _)
    · have T : Team n w.2.2 h e F :=
        ⟨R, hsz.trans (le_of_gk _), hconn, hinj, hst.1, hst.2⟩
      obtain ⟨i, hi, hm⟩ := exists_min T
      obtain ⟨r, hr, hS⟩ := common_stop O T hi hm
      refine ⟨r, hr.trans (Nat.add_le_add_left ?_ _), hS⟩
      have hl : sInf {l | ∃ j : Fin w.1.team, j.val < w.1.goodCount ∧ w.1.labels j = l} = lab h i := by
        refine IsLeast.csInf_eq ⟨⟨Fin.cast h i, (Finset.mem_filter.1 hi).2, rfl⟩, ?_⟩
        rintro _ ⟨j, hj, rfl⟩
        exact hm (Fin.cast h.symm j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
      unfold time41 goodMinLen
      rw [hl]
      exact hcd _ _

end MobilityMatters.Survey.GatheringGraphs.StrongTeam.Design
