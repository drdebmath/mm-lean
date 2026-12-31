module

public import MobilityMatters.Survey.Dispersion.IDDFSCodeFacts
public import MobilityMatters.Survey.LeaderElectionAgents.Models.NoKnowledge
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts

@[expose] public section

/-!
# Leader election from an arbitrary start: the K24 program, parent definition (hub task 2006)

Source: [Kshemkalyani2024AgentLE] (arXiv 2403.13716v2, `arbitraryconfiguration.tex`):
`Singleton_Election` (Alg. 2-3), `Multiplicity_Election` (Alg. 4-5), `Global_Election` (Alg. 6),
Lemmas 5-12.  Design held on 4 Dec 2026, released by the coordinator on 21 Dec 2026 (notes of task 2006).  Moved
unchanged from `Program/K24.lean` (contract files (a)+(b)), so that the run and the lemma files
can import it and `K24.lean` can import them.

**An own program after the three phases of [Kshemkalyani2024AgentLE]**, not a line-by-line
formalisation (the row is existential: ruling of 4 Dec, answer 2; every change is listed below).
It is meant to prove the *result* (from any start with `k = n`: one stable leader in `O(m)`
rounds with `O(n log n)` bits).

## Rounds

Every agent counts the rounds (`rd`; all agents act from round 0 under `IsFSync`: ruling of
4 Dec, answer 3).  A round has a **slot** `rd % 3`.  Walkers decide only in slot 0.  Candidates
leave in slot 1 and come back in slot 2, so a candidate is at home in the snapshots of slots 0
and 1.  A non-candidate or a leader stops counting (`rule`), so its register is frozen once the
run is stable (finding GA-regbits-unbounded).

## The phases

* **Dispersion** (status `init`), in place of `Multiplicity_Election`: the ID-DFS walker
  `IDDFS.rule` of task 2007, run in slot 0.  The coordinator's strategy note of 4 Dec asks for
  this reuse.  An agent alone in round 0 settles at once.  At a node holding several agents, the
  smallest label settles and the others walk.  A walker settles at the first empty node it finds,
  and then it is a candidate.
* **Candidates** (`survey`, `sched`), after `Singleton_Election`.  First a survey: visit each
  port once, in `hdeg` cycles.  Then the meeting schedule `hbit`: in the global block
  `b = (rd / 3) / hdeg`, visit the ports `0 .. hdeg - 1` when `hbit label b`, else stay home.  A
  candidate becomes a non-candidate (`nonc`) when it sees one of these:
  - a neighbour node of smaller degree;
  - a neighbour candidate of equal degree and larger label (at the neighbour, or as a visitor);
  - a visitor whose home has smaller degree.
* **Start condition**: once every port of the home is `seen`, i.e. its owner was seen as a
  non-candidate at home, the candidate starts its walk (`gwalk`).  Non-candidates never move
  again.  So the homes of walkers are pairwise non-adjacent and surrounded by permanent
  residents.
* **Neighbour tables** (`tab`), replacing home marks and `Confirm_Empty` (design choice D1):
  every agent at home records, for each port `j`, `1 + label` of a visiting candidate whose port
  back is `j`.  Such an entry is a fact that never becomes stale: the home beyond port `j` is the
  home of that label, forever.  A walker leaving a node by port `p` copies the owner's entry
  `p` (`hm`), and keeps the identity of the node it stands on (`curHm`).  So an empty node is
  either known (the home of an away walker) or **unfilled**.
* **Global walk** (`gwalk`), after `Global_Election`: a DFS of the whole graph
  (`IDDFS.rule` against one fake settled agent: the identity of the node).  Nodes are
  identified by the owner's label, else by `hm`.  At an unfilled node the walker **waits** until
  the dispersion fills it.  The walker loses (`lose`) when it sees a larger walker label
  (`topMx`), directly or through a resident's `mx`.  It then returns home by its stack and
  becomes a non-candidate.  A finished DFS (back at home, every port scanned) makes it the
  leader (`lead`).  A leader steps down when it sees a larger label.
* Every resident keeps `mx`, the largest walker label it has seen (D2: residents keep only the
  largest identifier; walkers carry their own DFS record).

## Design changes against the paper and the posts of 18 Dec (all recorded, no hypothesis added)

* Multiplicity groups disperse with the ID-DFS walker instead of a group DFS; there are no
  followers (D3 is void).
* Home marks become neighbour tables, recorded by the residents from visitors (E6).
* Each candidate walks at most once.  A walker waits at an unfilled node instead of stopping.
  The walk identifier is the label alone.  Without restarts, `(roundNo, ID)` is not needed, so
  D4 is void.
* The meeting schedule is aligned on the global round (`hbit`, period `per x`, a power of two),
  because dispersal settlers become candidates in different rounds.  `pbit` of part 1 is
  withdrawn.  A home of degree 0 (the one-node graph) is never left: the schedule visits only
  when `0 < deg` (19 Dec, so that every visit goes through a real port).
* Source gaps G1-G5 of the contract stay as posted.  G1: equal degrees are tie-broken by
  label.  G5: no timeout, so a candidate keeps polling until every neighbour is a
  non-candidate.

| source | Lean name | status |
|---|---|---|
| the record of an agent (Alg. 1-6) | `St`, `Sts` | DEFINED |
| its code in the register, without `D` | `enc`, `dec` | DEFINED |
| decoding inverts the code | `dec_enc` | PROVED |
| the meeting schedule (Alg. 3, global-time variant) | `half`, `per`, `hbit` | DEFINED |
| two labels differ in a block of every window of `2 (per x + per y)` blocks (core of Lemma 5) | `hbit_separates` | PROVED |
| the rule (Alg. 1-6 as changed above) | `rule`, `step`, `dispStep`, `candStep`, `walkStep`, `loseStep` | DEFINED |
| a non-candidate stays a non-candidate and never moves | `rule_nonc` | PROVED |
| the program and the algorithm of the model | `k24Program`, `k24Alg` | DEFINED |
-/

namespace MobilityMatters.Survey.LeaderElectionAgents.K24

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion
open MobilityMatters.Survey.Dispersion.CoverDFS (be bd bd_be toAct arrN key noOutput)
open MobilityMatters.Survey.Dispersion.IDDFSCode (lEnc lDec bEnc bDec stEnc stDec lDec_lEnc
  bDec_bEnc stDec_stEnc)
open MobilityMatters.Survey.LeaderElectionAgents.Models (parts_no_knowledge)

/-! ## The status -/

/-- **The status of an agent.** -/
inductive Sts
  | init
  | survey
  | sched
  | nonc
  | gwalk
  | lose
  | lead
  deriving DecidableEq

/-- The code of a status. -/
def stsE : Sts → ℕ
  | .init => 0
  | .survey => 1
  | .sched => 2
  | .nonc => 3
  | .gwalk => 4
  | .lose => 5
  | .lead => 6

/-- The status a number stands for. -/
def stsD : ℕ → Sts
  | 1 => .survey
  | 2 => .sched
  | 3 => .nonc
  | 4 => .gwalk
  | 5 => .lose
  | 6 => .lead
  | _ => .init

/-- `stsD` undoes `stsE`. -/
@[simp] theorem stsD_stsE (s : Sts) : stsD (stsE s) = s := by cases s <;> rfl

/-- A status of an agent that lives at its home: a candidate, a non-candidate, the leader. -/
def Sts.home : Sts → Bool
  | .survey => true
  | .sched => true
  | .nonc => true
  | .lead => true
  | _ => false

/-- A candidate status. -/
def Sts.cand : Sts → Bool
  | .survey => true
  | .sched => true
  | _ => false

/-! ## The record -/

/-- **The record of an agent.**  `hdeg` the degree of the home; `pos` the next port of the
survey; `op`, `back` the port of the current visit and the port back; `away` not at home (a
visit, or a walk); `seen` the ports whose owner was seen as a non-candidate (a bitmask); `hm`
`0` or `1 +` the label of the home the agent stands on or goes to; `mx` the largest walker label
seen (a walker's or leader's own label); `tab` the neighbour table (`0` or `1 + label`, by
port); `dd` the DFS record of the dispersal walk, then of the global walk. -/
structure St where
  sts : Sts := .init
  rd : ℕ := 0
  hdeg : ℕ := 0
  pos : ℕ := 0
  op : ℕ := 0
  away : Bool := false
  back : ℕ := 0
  seen : ℕ := 0
  hm : ℕ := 0
  mx : ℕ := 0
  tab : List ℕ := []
  dd : IDDFS.St := {}
  deriving DecidableEq

/-! ## The code of the record -/

/-- **The code of the record**: nested pairs; the bitmask, the table and the walker's record
are coded without the degree bound (`IDDFSCode`). -/
def enc (s : St) : ℕ :=
  Nat.pair
    (Nat.pair (Nat.pair (stsE s.sts) s.rd) (Nat.pair s.hdeg (Nat.pair s.pos s.op)))
    (Nat.pair
      (Nat.pair (Nat.pair (be s.away) s.back) (Nat.pair (bEnc s.seen) s.hm))
      (Nat.pair s.mx (Nat.pair (lEnc s.tab) (stEnc s.dd))))

/-- The record a number stands for. -/
def dec (x : ℕ) : St :=
  let a := (Nat.unpair x).1
  let b := (Nat.unpair x).2
  let a1 := (Nat.unpair a).1
  let a2 := (Nat.unpair a).2
  let b1 := (Nat.unpair b).1
  let c := (Nat.unpair b).2
  { sts := stsD (Nat.unpair a1).1
    rd := (Nat.unpair a1).2
    hdeg := (Nat.unpair a2).1
    pos := (Nat.unpair (Nat.unpair a2).2).1
    op := (Nat.unpair (Nat.unpair a2).2).2
    away := bd (Nat.unpair (Nat.unpair b1).1).1
    back := (Nat.unpair (Nat.unpair b1).1).2
    seen := bDec (Nat.unpair (Nat.unpair b1).2).1
    hm := (Nat.unpair (Nat.unpair b1).2).2
    mx := (Nat.unpair c).1
    tab := lDec (Nat.unpair (Nat.unpair c).2).1
    dd := stDec (Nat.unpair (Nat.unpair c).2).2 }

/-- **Decoding inverts the code**, for every record (every part of the code is
self-delimiting). -/
theorem dec_enc (s : St) : dec (enc s) = s := by
  cases s
  simp only [dec, enc, Nat.unpair_pair, stsD_stsE, bd_be, bDec_bEnc, lDec_lEnc, stDec_stEnc]

/-! ## The meeting schedule of the candidates -/

/-- The exponent of the half period of the label `x`. -/
def hexp (x : ℕ) : ℕ := Nat.size (Nat.size x + 1)

/-- The half period: `2 ^ hexp x ≥ size x + 2`. -/
def half (x : ℕ) : ℕ := 2 ^ hexp x

/-- The period of the schedule of `x`, a power of two. -/
def per (x : ℕ) : ℕ := 2 * half x

/-- **The bit of the global block `b`** for the label `x` (`true`: visit every port during the
block; `false`: stay home): in each period, `half x` ones, a zero, then the bits of `x`. -/
def hbit (x b : ℕ) : Bool :=
  if b % per x < half x then true
  else if b % per x = half x then false
  else x.testBit (b % per x - half x - 1)

/-- The half period holds the bits of the label and the zero. -/
theorem size_add_two_le_half (x : ℕ) : x.size + 2 ≤ half x := by
  have := Nat.lt_size_self (x.size + 1)
  unfold half hexp
  omega

/-- In the window of `2 P` blocks from `b0`, the block `r + (P (b0 / P) + P)` has residue `r`. -/
theorem place {P r : ℕ} (hr : r < P) (b0 : ℕ) :
    b0 ≤ r + (P * (b0 / P) + P) ∧ r + (P * (b0 / P) + P) < b0 + 2 * P ∧
      (r + (P * (b0 / P) + P)) % P = r := by
  have h1 := Nat.div_add_mod b0 P
  have h2 := Nat.mod_lt b0 (show P > 0 by omega)
  refine ⟨by omega, by omega, ?_⟩
  rw [← Nat.mul_add_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- The bit in the first half of a period. -/
theorem hbit_low {x b : ℕ} (h : b % per x < half x) : hbit x b = true := by
  simp [hbit, h]

/-- The bit at the middle of a period. -/
theorem hbit_mid {x b : ℕ} (h : b % per x = half x) : hbit x b = false := by
  simp [hbit, h]

/-- The bits of the label. -/
theorem hbit_bit {x b k : ℕ} (h : b % per x = half x + 1 + k) : hbit x b = x.testBit k := by
  unfold hbit
  rw [h]
  have e1 : ¬ (half x + 1 + k < half x) := by omega
  have e2 : ¬ (half x + 1 + k = half x) := by omega
  simp only [e1, e2, ↓reduceIte]
  congr 1
  omega

/-- `per x ≤ half y` when the exponent of `x` is smaller. -/
theorem per_le_half {x y : ℕ} (h : hexp x < hexp y) : per x ≤ half y := by
  unfold per half
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show hexp x + 1 ≤ hexp y by omega)
  rw [Nat.pow_succ] at this
  omega

/-- The block `half x + (per y q + per y)` has residue `half x` modulo `per x` when the exponent
of `x` is smaller. -/
theorem mod_per_of_lt {x y : ℕ} (h : hexp x < hexp y) (q : ℕ) :
    (half x + (per y * q + per y)) % per x = half x := by
  obtain ⟨d, hd⟩ : ∃ d, hexp y = hexp x + (d + 1) := ⟨hexp y - hexp x - 1, by omega⟩
  have hpy : per y = per x * 2 ^ (d + 1) := by
    unfold per half
    rw [hd, Nat.pow_add, Nat.mul_assoc]
  have hx := size_add_two_le_half x
  rw [hpy, Nat.mul_assoc, ← Nat.mul_add, ← Nat.mul_add_one, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by unfold per; omega)]

/-- **Two distinct labels have different bits in some block of every window of
`2 (per x + per y)` global blocks.**  In that block one of two neighbours of the same degree
visits every port while the other stays home, so they meet: the core of Lemma 5 of
[Kshemkalyani2024AgentLE], for candidates that start in different rounds. -/
theorem hbit_separates {x y : ℕ} (hxy : x ≠ y) (b0 : ℕ) :
    ∃ b, b0 ≤ b ∧ b < b0 + 2 * (per x + per y) ∧ hbit x b ≠ hbit y b := by
  have hx := size_add_two_le_half x
  have hy := size_add_two_le_half y
  rcases lt_trichotomy (hexp x) (hexp y) with h | h | h
  · have hp := per_le_half h
    have hlt : half x < per y := by unfold per at hp ⊢; omega
    obtain ⟨h1, h2, h3⟩ := place hlt b0
    refine ⟨_, h1, by omega, ?_⟩
    rw [hbit_mid (mod_per_of_lt h _), hbit_low (by rw [h3]; unfold per at hp; omega)]
    decide
  · have hh : half x = half y := by unfold half; rw [h]
    have hp : per x = per y := by unfold per; rw [hh]
    obtain ⟨k, hk⟩ : ∃ k, x.testBit k ≠ y.testBit k := by
      by_contra hc
      exact hxy (Nat.eq_of_testBit_eq fun i => by
        by_contra h'
        exact hc ⟨i, h'⟩)
    have hks : k < x.size ∨ k < y.size := by
      by_contra hc
      have hkx : x.size ≤ k := by omega
      have hky : y.size ≤ k := by omega
      have e1 : x.testBit k = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (Nat.lt_size_self x) (Nat.pow_le_pow_right (by norm_num) hkx))
      have e2 : y.testBit k = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (Nat.lt_size_self y) (Nat.pow_le_pow_right (by norm_num) hky))
      exact hk (by rw [e1, e2])
    have hr : half x + 1 + k < per x := by unfold per; omega
    obtain ⟨h1, h2, h3⟩ := place hr b0
    refine ⟨_, h1, by omega, ?_⟩
    rw [hbit_bit h3, hbit_bit (k := k) (by rw [← hp, h3, hh])]
    exact hk
  · have hp := per_le_half h
    have hlt : half y < per x := by unfold per at hp ⊢; omega
    obtain ⟨h1, h2, h3⟩ := place hlt b0
    refine ⟨_, h1, by omega, ?_⟩
    rw [hbit_mid (mod_per_of_lt h _), hbit_low (by rw [h3]; unfold per at hp; omega)]
    decide

/-! ## What an agent reads at its node -/

/-- An **owner**: an agent at its home (a candidate, a non-candidate or the leader, not away). -/
def isOwner (a : ℕ × St) : Bool := a.2.sts.home && !a.2.away

/-- A **visitor**: a candidate away on a visit. -/
def isVis (a : ℕ × St) : Bool := a.2.sts.cand && a.2.away

/-- The owner of the node among the co-located agents. -/
noncomputable def owner (O : Multiset (ℕ × St)) : Option (ℕ × St) :=
  if h : ∃ a ∈ O, isOwner a = true then some (Classical.choose h) else none

/-- **The identity of the node**: the owner's label, else the label the agent carries (`hm`),
else none (an unfilled node). -/
noncomputable def ident (O : Multiset (ℕ × St)) (s : St) : Option ℕ :=
  match owner O with
  | some a => some a.1
  | none => if s.hm = 0 then none else some (s.hm - 1)

/-- The identity of the node, as `hm` codes it. -/
noncomputable def curHm (O : Multiset (ℕ × St)) (s : St) : ℕ :=
  match ident O s with
  | some y => y + 1
  | none => 0

/-- What a walker carries when it leaves by port `p`: the owner's table entry for `p`. -/
noncomputable def hmOf (O : Multiset (ℕ × St)) (p : ℕ) : ℕ :=
  match owner O with
  | some a => a.2.tab.getD p 0
  | none => 0

/-- The largest walker label known to the co-located agents. -/
noncomputable def topMx (O : Multiset (ℕ × St)) : ℕ := (O.map (fun a => a.2.mx)).sup

/-- `1 +` the label of a visitor whose port back is `j`, or `0`. -/
noncomputable def visLab (O : Multiset (ℕ × St)) (j : ℕ) : ℕ :=
  if h : ∃ a ∈ O, isVis a = true ∧ a.2.back = j then (Classical.choose h).1 + 1 else 0

/-- **What an agent at home records** in every round: the table entries of its visitors (a
known entry is kept), and the largest walker label. -/
noncomputable def resident (deg : ℕ) (O : Multiset (ℕ × St)) (s : St) : St :=
  { s with
    tab := (List.range deg).map (fun j => if s.tab.getD j 0 = 0 then visLab O j else s.tab.getD j 0)
    mx := max s.mx (topMx O) }

/-! ## The dispersal walker (status `init`, slot 0) -/

/-- The agents the ID-DFS walker reads: the node's identity as one settled agent, and the
co-located dispersal walkers. -/
noncomputable def dispO (O : Multiset (ℕ × St)) (s : St) : Multiset (ℕ × IDDFS.St) :=
  (match ident O s with
    | some y => ({(y, ({ set := true } : IDDFS.St))} : Multiset (ℕ × IDDFS.St))
    | none => 0) +
  (O.filter (fun a => a.2.sts = .init)).map (fun a => (a.1, a.2.dd))

/-- **The step of a dispersal walker**: the ID-DFS rule; settling makes it a candidate. -/
noncomputable def dispStep (deg : ℕ) (arr : ℕ → ℕ) (x : ℕ) (s : St) (O : Multiset (ℕ × St)) :
    St × AgentAct ℕ :=
  let r := IDDFS.rule deg arr (x, s.dd) (dispO O s)
  if r.1.set then ({ s with sts := .survey, hdeg := deg, pos := 0, dd := {}, hm := 0 }, .stay)
  else
    match r.2 with
    | .leave p => ({ s with dd := r.1, hm := hmOf O p }, .leave p)
    | _ => ({ s with dd := r.1, hm := curHm O s }, .stay)

/-! ## The candidate (statuses `survey`, `sched`) -/

/-- Every port below `deg` is `seen`. -/
def allSeen (deg seen : ℕ) : Bool := (List.range deg).all (fun p => seen.testBit p)

/-- **The start of the global walk**: the DFS record of a walker that has just scanned nothing
at its home. -/
def startWalk (x : ℕ) (s : St) : St :=
  { s with
    sts := .gwalk
    away := true
    mx := x
    hm := x + 1
    dd := { md := true, vis := 2 ^ x } }

/-- **A candidate at home in slot 2** reads its visitors: a visitor from a home of smaller
degree, or of equal degree and a larger label, makes it a non-candidate. -/
noncomputable def candHome (deg x : ℕ) (s : St) (O : Multiset (ℕ × St)) : St :=
  if ∃ a ∈ O, isVis a = true ∧ (a.2.hdeg < deg ∨ (a.2.hdeg = deg ∧ x < a.1))
  then { s with sts := .nonc } else s

/-- **A candidate on a visit** (slot 2, at a neighbour of degree `deg`): a smaller degree, or a
candidate owner of equal degree and a larger label, makes it a non-candidate; a non-candidate
owner makes the port `seen`. -/
noncomputable def atNbr (deg x : ℕ) (s : St) (O : Multiset (ℕ × St)) : St :=
  if deg < s.hdeg then { s with sts := .nonc }
  else
    match owner O with
    | none => s
    | some (y, o) =>
      if o.sts = .nonc then { s with seen := s.seen ||| 2 ^ s.op }
      else if o.sts.cand = true ∧ deg = s.hdeg ∧ x < y then { s with sts := .nonc }
      else s

/-- Coming back from a visit: the survey moves on, and ends after the last port. -/
def comeBack (s t : St) : St :=
  { t with
    away := false
    pos := if s.sts = .survey then s.pos + 1 else s.pos
    sts := if t.sts = .survey ∧ s.hdeg ≤ s.pos + 1 then .sched else t.sts }

/-- **The step of a candidate**: slot 0 at home, start the walk when every port is `seen`;
slot 1, leave for the next survey port, or (schedule) for the port of the cycle when the block's
bit is set; slot 2, read the neighbour and come back, or read the visitors at home. -/
noncomputable def candStep (deg : ℕ) (arr : ℕ → ℕ) (x : ℕ) (s : St) (O : Multiset (ℕ × St)) :
    St × AgentAct ℕ :=
  if s.away then
    (if s.rd % 3 = 2 then (comeBack s (atNbr deg x s O), .leave s.back) else (s, .stay))
  else
    let r := resident deg O s
    if s.rd % 3 = 0 then
      (if allSeen deg r.seen then (startWalk x r, .stay) else (r, .stay))
    else if s.rd % 3 = 1 then
      (if s.sts = .survey then
        (if r.pos < deg then ({ r with away := true, op := r.pos, back := arr r.pos }, .leave r.pos)
         else ({ r with sts := .sched }, .stay))
      else
        (if 0 < deg ∧ hbit x (s.rd / 3 / deg) = true then
          ({ r with away := true, op := s.rd / 3 % deg, back := arr (s.rd / 3 % deg) },
            .leave (s.rd / 3 % deg))
         else (r, .stay)))
    else (candHome deg x r O, .stay)

/-! ## The global walker (statuses `gwalk`, `lose`, slot 0) -/

/-- The DFS is over: explore mode, every port scanned, empty stack (the walker is at home). -/
def finished (deg : ℕ) (d : IDDFS.St) : Bool := d.md && !decide (d.nx < deg) && d.stk.isEmpty

/-- The way home of a walker that lost: back from a probe, then up the stack; `none` at home. -/
def retPort (d : IDDFS.St) : Option (IDDFS.St × ℕ) :=
  if d.md then
    match d.stk with
    | [] => none
    | p :: rest => some ({ d with stk := rest }, p)
  else
    match d.rp with
    | some p => some ({ d with md := true }, p)
    | none => none

/-- **The step of a walker that lost**: one step home; at home it is a non-candidate. -/
def loseStep (s : St) : St × AgentAct ℕ :=
  match retPort s.dd with
  | some (d, p) => ({ s with dd := d }, .leave p)
  | none => ({ s with sts := .nonc, away := false, hm := 0 }, .stay)

/-- **The step of a global walker**: lose to a larger label; declare at the end of the DFS;
wait at an unfilled node; else one step of the DFS (the ID-DFS rule against the node's
identity as a settled agent). -/
noncomputable def walkStep (deg : ℕ) (arr : ℕ → ℕ) (x : ℕ) (s : St) (O : Multiset (ℕ × St)) :
    St × AgentAct ℕ :=
  if x < topMx O then loseStep { s with sts := .lose, mx := topMx O }
  else if finished deg s.dd then ({ s with sts := .lead, away := false, hm := 0 }, .stay)
  else
    match ident O s with
    | none => (s, .stay)
    | some y =>
      let r := IDDFS.rule deg arr (x, s.dd) ({(y, ({ set := true } : IDDFS.St))} :
        Multiset (ℕ × IDDFS.St))
      match r.2 with
      | .leave p => ({ s with dd := r.1, hm := hmOf O p }, .leave p)
      | _ => ({ s with dd := r.1, hm := y + 1 }, .stay)

/-! ## The rule -/

/-- **One step**, by status, from the degree of the node, its arrival ports, the agent's label
and record, and the labels and records of the co-located agents. -/
noncomputable def step (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ × St) (O : Multiset (ℕ × St)) :
    St × AgentAct ℕ :=
  match me.2.sts with
  | .init => if me.2.rd % 3 = 0 then dispStep deg arr me.1 me.2 O else (me.2, .stay)
  | .survey => candStep deg arr me.1 me.2 O
  | .sched => candStep deg arr me.1 me.2 O
  | .nonc => (resident deg O me.2, .stay)
  | .lead =>
    (if me.1 < (resident deg O me.2).mx then { resident deg O me.2 with sts := .nonc }
     else resident deg O me.2, .stay)
  | .gwalk => if me.2.rd % 3 = 0 then walkStep deg arr me.1 me.2 O else (me.2, .stay)
  | .lose => if me.2.rd % 3 = 0 then loseStep me.2 else (me.2, .stay)

/-- **The rule**: one step, and the round counter moves on, except at a non-candidate or the
leader (their registers freeze). -/
noncomputable def rule (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ × St) (O : Multiset (ℕ × St)) :
    St × AgentAct ℕ :=
  let r := step deg arr me O
  (if r.1.sts = .nonc ∨ r.1.sts = .lead then r.1 else { r.1 with rd := me.2.rd + 1 }, r.2)

/-- **A non-candidate stays a non-candidate and never moves.** -/
theorem rule_nonc {deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × St} {O : Multiset (ℕ × St)}
    (h : me.2.sts = .nonc) :
    (rule deg arr me O).1.sts = .nonc ∧ (rule deg arr me O).2 = .stay := by
  have hs : step deg arr me O = (resident deg O me.2, .stay) := by
    unfold step
    rw [h]
  simp [rule, hs, resident, h]

/-! ## The program -/

/-- The output of an agent: its flag says whether it is the leader. -/
def outOf (s : St) : AgentOutput := { noOutput with flag := some (decide (s.sts = .lead)) }

/-- **The program**: one internal state, one value of carried data, the record in the
register (coded without `D`). -/
noncomputable def k24Program : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, enc {}⟩
  compute := fun D s v =>
    let out := rule v.degree (arrN D v.arrival) (key v.own, dec v.own.reg)
      (v.others.map (fun m => (key m, dec m.reg)))
    (s, ⟨⟨none, 0⟩, v.own.label, enc out.1⟩, toAct D out.2)
  output := fun _ => ⟨fun _ v => outOf (dec v.own.reg)⟩

/-- **The algorithm of the model** `no_knowledge`: `k24Program`, admissible because the
communication is local (the silence guard is vacuous). -/
noncomputable def k24Alg : parts_no_knowledge.UniformAlgo :=
  ⟨k24Program, fun h => absurd h (by decide)⟩

end MobilityMatters.Survey.LeaderElectionAgents.K24
