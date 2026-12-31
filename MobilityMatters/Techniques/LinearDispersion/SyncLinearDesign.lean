module

public import Mathlib.Data.Multiset.Sort
public import Mathlib.Logic.Relation
public import MobilityMatters.Techniques.LinearDispersion.LinearTimeSpec
public import MobilityMatters.Techniques.LinearDispersion.Rule

@[expose] public section

/-!
# General-start synchronous dispersion in `O(k)` rounds: a design (hub task 7460)

A concrete rule `slRule : ARule 1`, an invariant, eight named obligations about its runs, and a
proof that the obligations give the statement of hub task 1181 (`LinearTimeRun.exists_syncLinearCert`,
row `base_6`).  **The obligations are not proved here**, so no survey row follows from this file.
All eight are proved in files that import this one: `StartOk` in `SyncLinearPhases` (`startOk`),
`UnifyOk` in `SyncLinearUnify` (`unifyOk`), `CoverOk` in `SyncLinearClaim` (`coverOk`, through
`SyncLinearTours.coverOk_of_grow` from `SyncLinearClaim.growInvOk`), `ExpandOk` in
`SyncLinearSettle` (`expandOk`, through `SyncLinearEnd.expandOk_of_by` from `growInvOk` and
`expandBy`), `UncoverOk` in `SyncLinearClaim` (`uncoverOk`, through
`SyncLinearTours.uncoverOk_of_grow` from `growInvOk`), `GrowEndOk` in `SyncLinearSettle`
(`growEndOk`, through `SyncLinearEnd.growEndOk_of_expand` from `growInvOk` and `expandBy`),
`LinkOk` in `SyncLinearLink` (`linkOk`) and `RegOk 1792` in `SyncLinearSettle` (`regOk`, through
`SyncLinearRegs.regOk_of_obligations`).  `SyncLinearSettle.expandBy` proves
`SyncLinearEnd.ExpandBy` without a condition; the remaining hypotheses of the conditional
implications are proved in `SyncLinearClaim` and `SyncLinearSettle`.

## Source, and what is ours

[Kshemkalyani2025Almost] §8.1 p. 21 (Theorem 8.1; the merging idea is on p. 20) is a sketch: grow the
trees with the rooted algorithm and, at a meeting, run the subsuming phase of the older merging
algorithm.  It does not specify the collapse of a tree whose settled robots oscillate, concurrent
meetings, or the time of a causal chain of collapses.  **The rule below is our own completion, not the
printed algorithm**: merging is done in global stages `N = 1, 2, 4, …` of `2672 N + 576` rounds.

*A gap in the argument, not a refutation.*  Collapses nested in each other along a causal chain at
least double in size and sum to at most `2k`; collapses of disjoint trees sum to at most `k`.  The two
facts do not give `O(k)` for a chain that mixes both kinds: in a complete binary merging with all
collapses on one chain, each nested family sums to at most `2k` and each disjoint one to at most `k`,
but the whole to about `(k/2) log k`.  The source does not discuss this, and we did not decide whether
a run of the printed scheme can do it.  Stages avoid the question.

**Scope.**  `SyncLinearCert` speaks about runs with `act t = Set.univ` for every `t`, so round `0` is
common to all robots and their clocks agree.  The rule uses this.  Nothing here speaks about delayed
starts or ASYNC.  Neither the rule nor the initial light uses `k` or `n`.

## The rule

A robot is *settled* (`stl`), *neutral* (`neu`: settled for good unless a growing tree takes its node
over; no clock, never moves), *unsettled* (`free`) or a *leader* (`lead`).  A slot is 8 rounds; the
clock `T` starts at `0` in each stage, and `r = T % 8` is the position in the slot.

* `r = 0`: a leader or walker reads the record of the node, decides, and issues a command;
  `r = 4`: the same at a node whose settled robot is there only in rounds 4, 5;
* `r = 1 … 6`: the settled robot obeys the command (each command is idempotent);
* `r = 7`: leaders, walkers and unsettled robots move; probers leave or come back;
* a robot that covers two nodes is at the first in rounds 0, 1 and at the second in rounds 4, 5; it
  walks at most 3 links in rounds 1 … 3 and back in rounds 5 … 7.

Phases of stage `N`: **U**, `16N + 8` slots: the root's robot tours its component, freezes it if it has
at least `2N` robots, makes it neutral if nobody is unsettled, and else rebuilds one rooted tree with
one label and one leader.  **G**, `300N + 40` slots: the leader repeats a COVER tour (one robot for two
nodes), an EXPAND tour (parallel probing, new nodes) and an UNCOVER tour.  **L**, `18N + 24` slots:
trees that met a foreign tree link to it.

The rule sees no arrival port.  A robot that needs one (`retp`, `q`, `fr`, `ap`, the paths of a
coverer) computes it from the reverse ports (`rev`) of the node *before* it moves.

## Proof outline (L1 to L7 of the contract, notes of task 7460) and where each part is

* L1 (COVER: consecutive nodes of the pairing order are at distance at most 3): in `CoverOk`.
* L2, L3 (enough probers; no dead end, by `hconn`, `hkn`; at most `t` ports into the own tree, by
  `nbr_inj`): in `ExpandOk`.
* L4 (growth fits in `300N + 40` slots): `grow_stopped`, PROVED (CONDITIONAL: `CoverOk`,
  `ExpandOk`, `UncoverOk`).
* L5 (i) (kept links are acyclic): the label argument is `kept_links_acyclic`, PROVED; its use on the
  pointers is in `LinkOk`.  L5 (ii) (a tree that met another one is joined to another one): inside
  `stage_size`, PROVED.
* L6 (size): `unified_size`, `grown_size`, `stage_size`, PROVED.  Every labelled component has at least
  `N` robots after phase U, **also one without an unsettled robot**: a component of fewer than `2N`
  robots without an unsettled one was made neutral, so a labelled component is either frozen (at least
  `2N`) or has a leader; that leader was unsettled at the start of the stage, and there the invariant
  gives at least `N`.  Growth only adds robots, so a tree that is FULL at the end of phase G still has
  at least `N`, which is what a tree that met it needs.
* L7 (total time): `start_eq`, PROVED; `cert_of_obligations`, PROVED (CONDITIONAL on all eight
  obligations).

## Status

| source | Lean name | status |
|---|---|---|
| our completion of [Kshemkalyani2025Almost] §8.1 p. 21: registers, rule, initial light | `Reg`, `core`, `slRule`, `slInit` | DEFINED |
| encoding in one number, round trip, size | `encode`, `decode_encode`, `size_encode_le` | PROVED |
| sample runs of `core`: eight instances with 3 to 7 nodes, `k = n`, idle stretches skipped | `sample_path4`, `sample_ring4`, `sample_star5`, `sample_complete4`, `sample_path6`, `sample_loop3`, `sample_path7`, `sample_path5` | PROVED (eight instances, a sanity check only) |
| the clause on the roots; the pointer invariant without it | `Snap.RootTop`; `Snap.ForestButTop` | DEFINED |
| invariant and snapshots | `Forest` (`ForestButTop` and `RootTop`), `StageInv`, `Unified`, `Grown`, `Linked` | DEFINED |
| round 0 | `StartOk` | STATED ONLY here; PROVED in `SyncLinearPhases` (`startOk`) |
| phase U | `UnifyOk` | STATED ONLY here; PROVED in `SyncLinearUnify` (`unifyOk`) |
| phase G, one COVER tour | `CoverOk` | STATED ONLY here; PROVED in `SyncLinearClaim` (`coverOk`, through `SyncLinearTours.coverOk_of_grow` from `SyncLinearClaim.growInvOk`) |
| phase G, one EXPAND tour | `ExpandOk` | STATED ONLY here; PROVED in `SyncLinearSettle` (`expandOk`) |
| phase G, one UNCOVER tour | `UncoverOk` | STATED ONLY here; PROVED in `SyncLinearClaim` (`uncoverOk`, through `SyncLinearTours.uncoverOk_of_grow` from `SyncLinearClaim.growInvOk`) |
| phase G, state at the end | `GrowEndOk` | STATED ONLY here; PROVED in `SyncLinearSettle` (`growEndOk`) |
| phase L | `LinkOk` | STATED ONLY here; PROVED in `SyncLinearLink` (`linkOk`) |
| registers, every round, all robots; labels below `L`, `k ≤ L` | `RegOk` | STATED ONLY here; PROVED as `RegOk 1792` in `SyncLinearSettle` (`regOk`, through `SyncLinearRegs.regOk_of_obligations`) |
| registers field by field; labels below `L`, `k ≤ L` | `FieldsOk`, `regOk_of_fieldsOk` | STATED ONLY here; the implication is PROVED; `FieldsOk` is PROVED (CONDITIONAL: obligations 2 to 7, through `StagesOk` and `UnifyOk`) in `SyncLinearRegs` (`fieldsOk_of_stages`); the hypotheses are proved in `SyncLinearClaim`, `SyncLinearSettle` and `SyncLinearUnify` |
| stage step `I(N) → I(2N)` | `stage_step` | PROVED (CONDITIONAL: `UnifyOk`, `CoverOk`, `ExpandOk`, `UncoverOk`, `GrowEndOk`, `LinkOk`) |
| L4, growth stops within `300N + 40` slots | `grow_stopped` | PROVED (hypotheses: `StageInv` and `Unified`; CONDITIONAL: `CoverOk`, `ExpandOk`, `UncoverOk`) |
| L5 (i), label argument for kept links | `kept_links_acyclic` | PROVED (about a map on numbers; its use on the pointers is in `LinkOk`) |
| L6, at least `N` robots after phases U and G | `unified_size`, `grown_size` | PROVED (hypotheses: `StageInv` and `Unified`; the size bound before and `Grown`) |
| L5 (ii) and L6, at least `2N` robots after phase L | `stage_size` | PROVED (hypotheses: the size bound after G, `Grown`, `Linked`) |
| a run of `slRule`, labels any natural numbers | `Run` (a `WRun`) | DEFINED |
| dispersion within `6752 k + 6752` rounds, labels any natural numbers | `disperse_of_obligations` | PROVED (CONDITIONAL: `StartOk`, `UnifyOk`, `CoverOk`, `ExpandOk`, `UncoverOk`, `GrowEndOk`, `LinkOk`) |
| L7, the certificate for `slRule`, `slInit` | `cert_of_obligations` | PROVED (CONDITIONAL: `RegOk C`, `StartOk`, `UnifyOk`, `CoverOk`, `ExpandOk`, `UncoverOk`, `GrowEndOk`, `LinkOk`) |
| [Kshemkalyani2025Almost] Thm 8.1 p. 21, statement of hub task 1181 | `exists_syncLinearCert_of_obligations` | PROVED (CONDITIONAL: `StartOk`, `UnifyOk`, `CoverOk`, `ExpandOk`, `UncoverOk`, `GrowEndOk`, `LinkOk`, `∃ C, RegOk C`) |

**The clause `Grown.met`** (28 Dec 2026).  `Grown.stopped` accepts a component of at least `2N` robots
whatever its leader's event is, but in phase L a leader with the event `meet` goes to a door.  The clause
`met` gives it one.  The other clauses do not imply it (`SyncLinearPhases.grown_without_door`).
`GrowEndOk` has to prove it, `LinkOk` may use it, and the assembly below does not change.

**`StageInv` in the obligations of phase G** (29 Dec 2026, hub task 7725).  `CoverOk`, `ExpandOk`,
`UncoverOk` and `GrowEndOk` now also assume `StageInv` at the start of the stage; before, they assumed
only `Unified`.  Reason: they are proved from the joint invariant of phase G, and `SyncLinearPhases.GrowInvOk`
speaks only about stages that begin with `StageInv`.  The obligations are weaker now, and nothing is lost:
`stage_step` has this hypothesis, and hands it on to them, through `grow_stopped` for the first three.
The statements of `stage_step`, `cert_of_obligations` and `exists_syncLinearCert_of_obligations` keep their form.

**The clause `Forest.top`** (29 Dec 2026, hub task 7729).  `Snap.Forest` now also says that a settled robot
with the root flag has no parent pointer and no link (`Snap.RootTop`), so `StageInv`, `Unified`, `Grown`
and `Linked` contain the clause.  The seven older clauses are `Snap.ForestButTop`; they do not imply it, and
without it phase U and phase L fail from some snapshots (`SyncLinearUnify.unified_fails_without_rootTop`,
`SyncLinearLink.linked_fails_without_top`; these snapshots are not claimed to occur in a run).  With it
`UnifyOk` and `LinkOk` are proved without a further condition.  The price: `StartOk`, `UnifyOk`, `GrowEndOk`
and `LinkOk` have the clause in their conclusions; it is proved for the first, second and last of these, and
**`GrowEndOk` gives it at the end of phase G**: PROVED in `SyncLinearSettle` (`growEndOk`).

**Evidence for the obligations** (evidence, not a proof).  The Lean rule itself, `core`, was run in bulk
for hub task 7583: 58301 runs, all connected graphs with 4 nodes without loops among them, and random
graphs up to 40 nodes.  Every clause of `StageInv`, `Unified`, `Grown` (with `met`) and `Linked`, the slot
bounds of the tours, `FieldsOk`, and the time and the dispersion of the certificate held in all of them;
the checker is a separate program that is not verified.  These runs were made before the clause
`Forest.top` was added, and it is not said here that they tested it.  Details and limits: docstring of
`SyncLinearPhases`.

## Flat list of proof tasks (sizes are rough guesses in lines of Lean)

1. `StartOk` (200): one round; the pointer relation is empty.  Done: `SyncLinearPhases.startOk`.
2. `UnifyOk` (1500): the two tours over tree and link edges, on lists of ports.  Done: `SyncLinearUnify.unifyOk`.
3. `CoverOk` (1200): L1 for the tour, and the schedule of the coverers.  Done: `SyncLinearClaim.coverOk`.
4. `ExpandOk` (2000): L2, L3; probes and claims of several trees in the same slot.  Done: `SyncLinearSettle.expandOk`.
5. `UncoverOk` (700): each second home gets an unsettled robot.  Done: `SyncLinearClaim.uncoverOk`.
6. `GrowEndOk` (1200), with the clauses `met` and `Forest.top`: the invariant of phase G for all trees together; needs the invariants of 3 to 5.  Done: `SyncLinearSettle.growEndOk`.
7. `LinkOk` (1500): the two joint steps, the chains of links, `kept_links_acyclic`, the edge count.
   Done: `SyncLinearLink.linkOk`.
8. `FieldsOk` (600): every counter is at most a count of robots, ports or rounds; needs 1 to 7.
   Done: `SyncLinearSettle.regOk` (through `SyncLinearRegs.regOk_of_obligations`).

Moved from `Survey/Dispersion/SyncLinearDesign.lean` (hub task 445), names and namespace unchanged: dispersion and
leader election both use it.
-/

namespace MobilityMatters.Survey.Dispersion.SyncLinearDesign

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.LinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule
  (encT decT decT_encT size_encT_le b2n toAct)

/-! ## Registers -/

/-- The role of a robot: neutral, settled with a label, unsettled, leader. -/
inductive Role
  | neu | stl | free | lead
  deriving DecidableEq

/-- What a walker (phase U) or a leader (phases G, L) is doing. -/
inductive Mode
  | idle | t1 | abort | t2 | t2end | cover | expand | ret | uncover
  | find1 | w1 | at1 | upA | collect | find2 | w2 | at2 | upB
  deriving DecidableEq

/-- Commands to the settled robot of the node (`take`, `unpair`: also to unsettled robots). -/
inductive Cmd
  | no | enter | f2 | commit | neut | pair | setf | door | take | unpair | link | noroot
  deriving DecidableEq

/-- Why an EXPAND tour stopped: all settled, at least `2N` robots, a foreign tree, enough nodes. -/
inductive Ev
  | no | full | big | meet | quota
  deriving DecidableEq

/-- The record of a settled node; every pointer is a port of the node.  `par` parent, `kid` first
child, `sib` next sibling (a port of the parent), `link` the link to a foreign tree, `lsib` the next
sibling in the child list of the link's target, `door` the port of a meeting, `minIn` the least label
that arrived in phase L, `root` the root flag; `par2`, `kid2`, `sib2` the tree under construction. -/
@[ext] structure NodeRec where
  par : Option ℕ := none
  kid : Option ℕ := none
  sib : Option ℕ := none
  link : Option ℕ := none
  lsib : Option ℕ := none
  door : Option ℕ := none
  minIn : Option ℕ := none
  root : Bool := false
  par2 : Option ℕ := none
  kid2 : Option ℕ := none
  sib2 : Option ℕ := none

/-- **The register** of a robot, decoded.  `id` is the label of the light and is not stored.

* all: `fresh` (before round 0), `role`, tree label `lab`, stage `N`, clock `T`;
* settled: records `rec0`, `rec1` of the homes; `two` (covers two nodes), `here` (`0` under way, `1`,
  `2` at that home), path of `plen ≤ 3` ports out (`o0 o1 o2`) and back (`b0 b1 b2`), `trip` (`1`
  first trip, `2` later ones, `3` last way back); `transit`: a freed robot walks back with the coverer;
* walker: `walk`, `mode`, direction `down`, port `q` to the node before, next sibling `nx`, port `fr`
  come back from, depth `dep`, counts `cs`, `cf`, `carry` (unsettled robots follow), next move `mv`
  with depth change `dmv` (`1` down, `2` up), `fini`, `pf`;
* leader: robots `s` and nodes `t` of the tree, command `cmd a1 a2 a3`, `pend`, `wait`, `off`, `vf`,
  `probe` (`1` about to leave, `2` away, `3` back), `res`, `resp`, `retp`, `claim`, `clp`, `ok`,
  `added`, `quota`, `ev`, `scan`, `tgt`, `col`, `lk`, `ln`, `ap`, `got` (node read in this slot). -/
@[ext] structure Reg where
  id : ℕ := 0
  fresh : Bool := false
  role : Role := .stl
  lab : ℕ := 0
  N : ℕ := 1
  T : ℕ := 0
  rec0 : NodeRec := {}
  rec1 : NodeRec := {}
  two : Bool := false
  here : ℕ := 1
  plen : ℕ := 0
  o0 : ℕ := 0
  o1 : ℕ := 0
  o2 : ℕ := 0
  b0 : ℕ := 0
  b1 : ℕ := 0
  b2 : ℕ := 0
  trip : ℕ := 0
  transit : Bool := false
  walk : Bool := false
  mode : Mode := .idle
  down : Bool := true
  q : Option ℕ := none
  nx : Option ℕ := none
  fr : Option ℕ := none
  dep : ℕ := 0
  cs : ℕ := 0
  cf : ℕ := 0
  carry : Bool := false
  mv : Option ℕ := none
  dmv : ℕ := 0
  fini : Bool := false
  pf : Option ℕ := none
  s : ℕ := 0
  t : ℕ := 0
  cmd : Cmd := .no
  a1 : Option ℕ := none
  a2 : Option ℕ := none
  a3 : Option ℕ := none
  pend : Bool := false
  wait : Bool := false
  off : ℕ := 0
  vf : Option ℕ := none
  probe : ℕ := 0
  res : ℕ := 0
  resp : Option ℕ := none
  retp : Option ℕ := none
  claim : ℕ := 0
  clp : Option ℕ := none
  ok : ℕ := 0
  added : ℕ := 0
  quota : ℕ := 0
  ev : Ev := .no
  scan : ℕ := 0
  tgt : ℕ := 0
  col : Option ℕ := none
  lk : ℕ := 0
  ln : Option ℕ := none
  ap : Option ℕ := none
  got : Bool := false

/-- What a step gives: the new register and the port to leave by. -/
abbrev Out : Type := Reg × Option ℕ

/-- The register of a neutral robot. -/
def neuReg (i : ℕ) : Reg := { id := i, role := .neu, N := 0 }

/-- The register of a settled robot at rest. -/
def stlReg (i lab N T : ℕ) (r : NodeRec) : Reg :=
  { id := i, role := .stl, lab := lab, N := N, T := T, rec0 := r }

/-- The register of an unsettled robot at rest. -/
def freeReg (i lab N T : ℕ) : Reg := { id := i, role := .free, lab := lab, N := N, T := T }

/-- The register of a leader at rest. -/
def leadReg (i lab N T s t : ℕ) (e : Ev) : Reg :=
  { id := i, role := .lead, lab := lab, N := N, T := T, s := s, t := t, ev := e }

/-! ## The stage clock -/

/-- End of phase U. -/
def G0 (N : ℕ) : ℕ := 8 * (16 * N + 8)
/-- End of phase G. -/
def L0 (N : ℕ) : ℕ := G0 N + 8 * (300 * N + 40)
/-- The slot before `L1` is the first joint step of phase L. -/
def L1 (N : ℕ) : ℕ := L0 N + 8 * (4 * N + 4)
/-- The slot before `L2` is the second joint step of phase L. -/
def L2 (N : ℕ) : ℕ := L1 N + 8 * (12 * N + 12)
/-- End of the stage. -/
def LE (N : ℕ) : ℕ := L2 N + 8 * (2 * N + 8)

/-! ## Small helpers -/

/-- Minimum of two optional numbers, `none` being infinite. -/
def omin : Option ℕ → Option ℕ → Option ℕ
  | none, y => y
  | some a, none => some a
  | some a, some b => some (min a b)

/-- Minimum of a list, `none` if it is empty. -/
def minO (l : List ℕ) : Option ℕ := l.foldr (fun a m => omin (some a) m) none

/-- `c < l`, where `none` is infinite. -/
def ltO : Option ℕ → ℕ → Bool
  | none, _ => false
  | some c, l => decide (c < l)

/-- A settled robot that is at one of its homes and is not walking. -/
def holder (b : Reg) : Bool := b.role == .stl && !b.walk && b.here != 0

/-- The record of the home at which a settled robot is. -/
def recHere (h : Reg) : NodeRec := if h.here == 2 then h.rec1 else h.rec0

/-- Write the record of the home at which a settled robot is. -/
def setRec (a : Reg) (R : NodeRec) : Reg :=
  if a.here == 2 then { a with rec1 := R } else { a with rec0 := R }

/-- An unsettled robot of the tree of `o`, not on its way home with a coverer. -/
def mate (o b : Reg) : Bool := b.role == .free && b.lab == o.lab && !b.transit

/-- Number of co-located unsettled robots of the own tree. -/
def nfree (o : Reg) (co : List Reg) : ℕ := (co.filter (mate o)).length

/-- Has `o` the least identifier among the unsettled robots of its tree here? -/
def minFree (o : Reg) (co : List Reg) : Bool := !co.any (fun b => mate o b && decide (b.id < o.id))

/-- Settle with a record. -/
def becomeSet (a : Reg) (R : NodeRec) (par sib : Option ℕ) : Reg :=
  stlReg a.id a.lab a.N a.T { R with par := par, sib := sib }

/-- Issue a command. -/
def issue (a : Reg) (c : Cmd) (x y z : Option ℕ) : Reg :=
  { a with cmd := c, a1 := x, a2 := y, a3 := z }

/-- Begin a tour at the root. -/
def startTour (a : Reg) (m : Mode) : Reg :=
  { a with mode := m, down := true, nx := none, wait := false }

/-- The `i`-th port of the way out of a coverer. -/
def outAt (a : Reg) : ℕ → ℕ
  | 0 => a.o0
  | 1 => a.o1
  | _ => a.o2

/-- The `i`-th port of the way back of a coverer. -/
def backAt (a : Reg) : ℕ → ℕ
  | 0 => a.b0
  | 1 => a.b1
  | _ => a.b2

/-! ## Settled robots -/

/-- A settled robot obeys the command of `L`. -/
def applyCmd (a L : Reg) : Reg :=
  let R := recHere a
  match L.cmd with
  | .enter => setRec a { R with par2 := L.a1, sib2 := L.a2, kid2 := L.a3 }
  | .f2 => setRec a { R with kid2 := L.a1 }
  | .commit => setRec { a with lab := L.lab }
      { par := R.par2, kid := R.kid2, sib := R.sib2, root := L.a1.isSome,
        par2 := R.par2, kid2 := R.kid2, sib2 := R.sib2 }
  | .neut => neuReg a.id
  | .setf => setRec a { R with kid := L.a1 }
  | .door => setRec a { R with kid := L.a1, door := L.a2 }
  | .link => setRec a { R with link := L.a1, lsib := L.a2 }
  | .noroot => setRec a { R with root := false }
  | _ => a

/-- A settled robot with one home: arrivals of phase L, and release by a coverer. -/
def settlerRest (a : Reg) (co : List Reg) (r : ℕ) : Out :=
  let a := if decide (L0 a.N ≤ a.T) && r == 0 then
      { a with rec0 := { a.rec0 with
          minIn := omin a.rec0.minIn
            (minO ((co.filter fun b => b.role == .lead && b.mode == .at1).map (·.lab)))
          kid := match minO ((co.filter fun b => b.role == .lead && b.mode == .at2).filterMap
              (·.ap)) with
            | some p => some p
            | none => a.rec0.kid } }
    else a
  match (if r == 4 then
      co.find? fun b => b.role == .stl && b.trip == 1 && b.lab == a.lab && b.here == 2
    else none) with
  | some b => ({ freeReg a.id a.lab a.N a.T with
      transit := true, plen := b.plen, b0 := b.b0, b1 := b.b1, b2 := b.b2 }, none)
  | none => (a, none)

/-- A settled robot with one home. -/
def settlerOne (o : Reg) (co : List Reg) (r : ℕ) : Out :=
  match co.find? fun b => (b.walk || b.role == .lead || b.role == .stl) && b.cmd != .no &&
      b.cmd != .take && b.cmd != .unpair && (b.walk || b.lab == o.lab) with
  | some b =>
    if b.cmd == .pair then
      ({ o with
          two := true, trip := 1, here := 0, plen := b.plen,
          o0 := b.o0, o1 := b.o1, o2 := b.o2, b0 := b.b0, b1 := b.b1, b2 := b.b2 }, some b.o0)
    else
      let a := applyCmd o b
      if a.role == .neu then (a, none) else settlerRest a co r
  | none => settlerRest o co r

/-- A robot that covers two nodes. -/
def settlerTwo (o : Reg) (co : List Reg) (r : ℕ) : Out :=
  let a := if o.here == 0 then o else
    match co.find? fun b => (b.role == .lead || b.role == .stl) && b.lab == o.lab &&
        b.cmd != .no && b.cmd != .take && b.cmd != .pair with
    | some b => if b.cmd == .unpair then (if o.here == 2 then { o with trip := 3 } else o)
        else applyCmd o b
    | none => o
  let a := if r == 4 && a.trip == 1 && a.here == 2 then
      match co.find? fun b => b.role == .stl && b.lab == o.lab && b.trip == 0 with
      | some b => { a with rec1 := b.rec0, trip := 2 }
      | none => { a with trip := 2 }
    else a
  if 1 ≤ r ∧ r ≤ 3 then
    ({ a with here := if r == 3 then 2 else 0 },
      if r - 1 < a.plen then some (outAt a (r - 1)) else none)
  else if 5 ≤ r ∧ r ≤ 7 then
    let p := if r - 5 < a.plen then some (backAt a (r - 5)) else none
    if r == 7 then
      (if a.trip == 3 then { a with here := 1, trip := 0, two := false, rec1 := {}, plen := 0 }
        else { a with here := 1 }, p)
    else ({ a with here := 0 }, p)
  else (a, none)

/-- A settled robot that is not walking. -/
def settler (o : Reg) (co : List Reg) (r : ℕ) : Out :=
  let x := if o.two || o.trip != 0 then settlerTwo o co r else settlerOne o co r
  if x.1.role == .stl && o.cmd != .no && decide (5 ≤ r) then ({ x.1 with cmd := .no }, x.2) else x

/-! ## Probing, and unsettled robots -/

/-- What stands at this node: `0` nobody, `1` a neutral robot, `2` the own tree, `3` another tree. -/
def look (o : Reg) (co : List Reg) : ℕ :=
  (co.map fun b => if b.role == .neu then 1 else
    if holder b then (if b.lab == o.lab then 2 else 3) else 0).foldr max 0

/-- A prober at the neighbour: it looks in rounds 0 and 4 and goes back in round 7. -/
def prober (o : Reg) (co : List Reg) (r : ℕ) : Out :=
  if r == 0 then ({ o with res := look o co }, none)
  else if r == 4 then ({ o with res := max o.res (look o co) }, none)
  else if r == 7 then ({ o with probe := 3 }, o.retp)
  else (o, none)

/-- Leave for the port `p`, if the node has it. -/
def startProbe (deg : ℕ) (rv : ℕ → ℕ) (a : Reg) (p : ℕ) : Out :=
  if p < deg then
    ({ a with res := 0, probe := 2, resp := some p, retp := some (rv p) }, some p)
  else ({ a with res := 0, probe := 3, resp := none }, none)

/-- An unsettled robot at the node of its leader `b`. -/
def follow (deg : ℕ) (rv : ℕ → ℕ) (o b : Reg) (co : List Reg) (r : ℕ) : Out :=
  let takes := b.cmd == .take && o.claim != 0
  if takes && !co.any (fun c => c.role == .neu) then (becomeSet o {} b.a1 b.a2, none)
  else
    let o := if takes then { o with claim := 0 } else o
    match (if b.cmd == .unpair && minFree o co then
        co.find? fun c => c.role == .stl && c.lab == o.lab && c.here == 2 else none) with
    | some c => (becomeSet o c.rec1 c.rec1.par c.rec1.sib, none)
    | none =>
      if r == 7 then
        if b.probe == 1 then
          startProbe deg rv o
            ((co.filter fun c => mate o c && decide (c.id < o.id)).length + 1 + b.off)
        else if b.claim == 1 then
          (if minFree o co then ({ o with claim := 1 }, b.mv) else (o, none))
        else if b.claim == 2 then ({ o with claim := 0 }, b.mv)
        else (o, if b.carry then b.mv else none)
      else (o, none)

/-- An unsettled robot. -/
def freeStep (deg : ℕ) (rv : ℕ → ℕ) (o : Reg) (co : List Reg) (r : ℕ) : Out :=
  if o.transit then
    if 5 ≤ r ∧ r ≤ 7 then
      (if r == 7 then { o with transit := false, plen := 0 } else o,
        if r - 5 < o.plen then some (backAt o (r - 5)) else none)
    else (o, none)
  else if o.probe == 2 then prober o co r
  else
    match (if r == 1 then co.find? fun b => b.walk && b.mode == .t2end && b.fini else none) with
    | some b =>
      let a := { o with lab := b.lab }
      if co.any (fun c => c.role == .free && decide (c.id < o.id)) then (a, none)
      else ({ a with role := .lead, mode := .idle, s := b.cs + b.cf, t := b.cs }, none)
    | none =>
      match co.find? fun b => (b.role == .lead && b.lab == o.lab) || (b.walk && b.carry) with
      | none => (o, none)
      | some b =>
        if b.walk then ({ o with lab := b.lab }, if r == 7 then b.mv else none)
        else follow deg rv o b co r

/-! ## Phase U: the walker -/

/-- At the root the walker obeys its own command. -/
def selfCmd (a : Reg) : Reg :=
  if a.dep == 0 && a.cmd != .no then
    let b := applyCmd a a
    if b.role == .neu then b else { b with cmd := .no }
  else a

/-- The cyclic order of the edges of a node: children, parent, link.  After the link comes the
first edge again, except at the root, where the tour ends (`none`). -/
def wrapEdge (R : NodeRec) (atRoot : Bool) : Option ℕ :=
  if atRoot then none else R.kid.or (R.par.or R.link)

/-- The edge after the parent. -/
def afterPar (R : NodeRec) (atRoot : Bool) : Option ℕ := R.link.or (wrapEdge R atRoot)

/-- The edge after the last child. -/
def afterKids (R : NodeRec) (atRoot : Bool) : Option ℕ := R.par.or (afterPar R atRoot)

/-- The edge by which the tour goes on from this node; `none`: back to the node before. -/
def nextEdge (o : Reg) (R : NodeRec) (q : Option ℕ) : Option ℕ :=
  let root := o.dep == 0
  let after (e : Option ℕ) : Option ℕ :=
    if e == R.par then afterPar R root else if e == R.link then wrapEdge R root
    else o.nx.or (afterKids R root)
  let c := if o.down then (if root then R.kid else after q) else after o.fr
  if !root && c == q then none else c

/-- The sibling pointer of this node in the child list of the node behind the port `p`. -/
def sibOf (R : NodeRec) (p : Option ℕ) : Option ℕ :=
  if p == R.par then R.sib else if p == R.link then R.lsib else none

/-- First tour: count, and write the new tree into the scratch pointers. -/
def walkT1 (rv : ℕ → ℕ) (o : Reg) (R : NodeRec) (nf : ℕ) : Reg :=
  let a := if o.down then { o with cs := o.cs + 1, cf := o.cf + nf } else o
  if o.down && decide (2 * o.N ≤ a.cs + a.cf) then
    let a := selfCmd (issue a .enter o.q o.pf none)
    if o.dep == 0 then { a with walk := false, mode := .idle, cmd := .no }
    else { a with mode := .abort, mv := o.q, dmv := 2 }
  else
    let q := if o.down then o.q else R.par2
    match nextEdge o R q with
    | none =>
      let a := selfCmd (if o.down then issue a .enter o.q o.pf none else a)
      if o.dep == 0 then
        { a with mode := .t2, down := true, carry := true, cmd := .no, q := none }
      else { a with nx := sibOf R q, fr := q.map rv, down := false, mv := q, dmv := 2 }
    | some p =>
      let a := selfCmd (if o.down then issue a .enter o.q o.pf (some p)
        else issue a .f2 (some p) none none)
      { a with
          pf := if o.down then none else R.kid2, q := some (rv p), down := true,
          mv := some p, dmv := 1, nx := sibOf R (some p) }

/-- Second tour: commit the new tree (or make the robots neutral) on the way back. -/
def walkT2 (o : Reg) (R : NodeRec) : Reg :=
  match (if o.down then R.kid2 else o.nx) with
  | some p => { o with mv := some p, dmv := 1, down := true }
  | none =>
    let c : Cmd := if o.cf == 0 then .neut else .commit
    let a := { o with nx := R.sib2 }
    if o.dep == 0 then
      let b := selfCmd (issue a c (some 1) none none)
      if b.role == .neu then b
      else { b with mode := .t2end, fini := true, carry := false, mv := none }
    else { issue a c none none none with mv := R.par2, dmv := 2, down := false }

/-- The depth after a move. -/
def newDep (o : Reg) : ℕ :=
  if o.mv.isNone then o.dep else if o.dmv == 1 then o.dep + 1
  else if o.dmv == 2 then o.dep - 1 else o.dep

/-- The robot of the root in phase U. -/
def walker (rv : ℕ → ℕ) (o : Reg) (co : List Reg) (r : ℕ) : Out :=
  if r == 0 then
    match (if o.dep == 0 then some o.rec0 else (co.find? holder).map (·.rec0)) with
    | none => (o, none)
    | some R =>
      (match o.mode with
        | .t1 => walkT1 rv o R (co.filter fun b => b.role == .free || b.role == .lead).length
        | .abort => if o.dep == 0 then { o with walk := false, mode := .idle, mv := none }
            else { o with mv := R.par2, dmv := 2 }
        | .t2 => walkT2 o R
        | .t2end => becomeSet o o.rec0 o.rec0.par o.rec0.sib
        | _ => o, none)
  else if r == 7 then
    ({ o with dep := newDep o, mv := none, cmd := .no, dmv := 0 }, o.mv)
  else (o, none)

/-! ## Phases G and L: the leader -/

/-- The settled robot of the own tree here, if this is a reading round and the node is not yet
read in this slot. -/
def rd (a : Reg) (co : List Reg) (r : ℕ) : Option Reg :=
  if (r == 0 || r == 4) && !a.got then co.find? fun b => holder b && b.lab == a.lab else none

/-- Go to the parent. -/
def goUp (a : Reg) (R : NodeRec) : Reg :=
  { a with nx := R.sib, mv := R.par, dmv := 2, down := false }

/-- Go to a child. -/
def goDown (a : Reg) (p : ℕ) : Reg := { a with mv := some p, dmv := 1, down := true }

/-- One step of a tour; `none` if it ends here, at the root. -/
def tourStep (a : Reg) (R : NodeRec) : Option Reg :=
  match (if a.down then R.kid else a.nx) with
  | some p => some (goDown a p)
  | none => if a.dep == 0 then none else some (goUp a R)

/-- The EXPAND tour ends with the event `e`. -/
def event (a : Reg) (e : Ev) : Reg :=
  if a.dep == 0 then startTour { a with ev := e, scan := 0 } .uncover
  else { a with ev := e, scan := 0, mode := .ret }

/-- The COVER tour ends; EXPAND begins, for `⌈t/4⌉` new nodes. -/
def endCover (a : Reg) : Reg :=
  { startTour a .expand with added := 0, quota := (a.t + 3) / 4, probe := 0, scan := 0, claim := 0 }

/-- The leader at a new node it wants to take. -/
def claimAway (a : Reg) (co : List Reg) (r : ℕ) : Reg :=
  let ok := if (r == 0 || r == 4) && co.any holder then 3 else a.ok
  if r == 4 then
    let neutral := co.any fun b => b.role == .neu
    if ok == 3 || co.any (fun b => b.role == .lead && b.claim == 3 && decide (b.lab < a.lab)) then
      { a with ok := 0, claim := 2, mv := a.retp }
    else if !neutral && nfree a co == 0 then becomeSet a {} a.retp a.vf
    else { issue a .take a.retp a.vf none with
      ok := if neutral then 2 else 1, claim := 2, mv := a.retp }
  else { a with ok := ok }

/-- The leader back from the new node. -/
def claimBack (a : Reg) : Reg :=
  if a.ok == 0 then event (issue { a with claim := 0 } .door a.vf a.clp none) .meet
  else
    let b := { a with
      claim := 0, vf := a.clp, t := a.t + 1, added := a.added + 1,
      s := if a.ok == 2 then a.s + 1 else a.s, ok := 0 }
    if b.t == b.s then event b .full
    else if 2 * b.N ≤ b.s then event b .big
    else if b.quota ≤ b.added then event b .quota
    else { b with probe := 1 }

/-- COVER: the nodes in the order "even depth at the first visit, odd depth at the last"; one robot
for each two consecutive ones. -/
def coverStep (a : Reg) (co : List Reg) (r : ℕ) : Reg :=
  if a.wait then
    if r == 4 && !a.got then
      let b := { a with got := true, wait := false }
      { (if a.lk == 1 then { b with mv := a.ln, dmv := 1, down := true }
        else if a.lk == 2 then { b with mv := a.ln, dmv := 2, down := false }
        else endCover b) with lk := 0, ln := none }
    else a
  else
    match rd a co r with
    | none => a
    | some h =>
      let R := recHere h
      let a := { a with got := true }
      let nxt := if a.down then R.kid else a.nx
      let emit := if a.dep % 2 == 0 then a.down else nxt.isNone
      if emit && a.pend then
        let b := { issue a .pair none none none with
          pend := false, wait := true
          o0 := backAt a (a.plen - 1), o1 := backAt a (a.plen - 2), o2 := backAt a (a.plen - 3)
          b0 := a.o0, b1 := a.o1, b2 := a.o2 }
        match nxt with
        | some p => { b with lk := 1, ln := some p }
        | none => if a.dep == 0 then { b with lk := 0 }
            else { b with lk := 2, ln := R.par, nx := R.sib }
      else
        let b := if emit then { a with pend := true, plen := 0 } else a
        match tourStep b R with
        | some c => c
        | none => endCover b

/-- EXPAND, all probers back: a foreign tree, else a node to take, else the next ports. -/
def expandDecide (deg : ℕ) (rv : ℕ → ℕ) (a : Reg) (co : List Reg) : Reg :=
  let seen := a :: co.filter fun b => b.role == .free && b.lab == a.lab
  match minO ((seen.filter fun b => b.probe == 3 && b.res == 3).filterMap (·.resp)) with
  | some p => { issue a .door a.vf (some p) none with
      probe := 0, got := false, ev := .meet, scan := 2 }
  | none =>
    match minO ((seen.filter fun b => b.probe == 3 && decide (b.res ≤ 1)).filterMap (·.resp)) with
    | some p => { issue a .setf (some p) none none with
        probe := 0, claim := 1, clp := some p, retp := some (rv p), mv := some p, got := true,
        scan := 1 }
    | none =>
      let off := a.off + nfree a co + 1
      if off < deg then { a with probe := 1, off := off }
      else { a with probe := 0, off := off, scan := 3 }

/-- EXPAND. -/
def expandStep (deg : ℕ) (rv : ℕ → ℕ) (a : Reg) (co : List Reg) (r : ℕ) : Reg :=
  if a.probe == 3 && r != 0 then a
  else
    let a := if a.probe == 3 then expandDecide deg rv a co else a
    if a.scan == 1 then a
    else if a.scan == 0 && a.probe == 1 then a
    else
      match rd a co r with
      | none => a
      | some h =>
        let R := recHere h
        let a := { a with got := true }
        if a.scan == 2 then event a .meet
        else if a.scan == 3 then
          let a := { a with scan := 0 }
          match a.vf with
          | some p => goDown a p
          | none => if a.dep == 0 then a else goUp a R
        else if a.down then { a with off := 0, vf := R.kid, probe := 1 }
        else match a.nx with
          | some p => goDown a p
          | none => if a.dep == 0 then a else goUp a R

/-- UNCOVER: an unsettled robot settles at each second home. -/
def uncoverStep (a : Reg) (co : List Reg) (r : ℕ) : Reg :=
  match rd a co r with
  | none => a
  | some h =>
    let R := recHere h
    let a := { a with got := true }
    if h.here == 2 && nfree a co == 0 then { becomeSet a R R.par R.sib with cmd := .unpair }
    else
      let a := if h.here == 2 then issue a .unpair none none none else a
      match tourStep a R with
      | some b => b
      | none =>
        if a.ev == .quota then { startTour a .cover with ev := .no, pend := false, plen := 0 }
        else { a with mode := .idle }

/-- Back to the root after an event. -/
def retStep (a : Reg) (co : List Reg) (r : ℕ) : Reg :=
  if a.dep == 0 && r == 0 then uncoverStep { startTour a .uncover with got := false } co r
  else match rd a co r with
    | none => a
    | some h => { a with got := true, mv := (recHere h).par, dmv := 2 }

/-- Tour for the least label that arrived in the first joint step. -/
def collectStep (a : Reg) (co : List Reg) (r : ℕ) : Reg :=
  match rd a co r with
  | none => a
  | some h =>
    let R := recHere h
    let a := { a with got := true, col := if a.down then omin a.col R.minIn else a.col }
    match tourStep a R with
    | some b => b
    | none => startTour a .find2

/-- Tour to the door. -/
def findStep (a : Reg) (co : List Reg) (r : ℕ) (m : Mode) : Reg :=
  match rd a co r with
  | none => a
  | some h =>
    let R := recHere h
    let a := { a with got := true }
    match R.door with
    | some p => { a with clp := some p, mode := m }
    | none => (tourStep a R).getD a

/-- Phase L. -/
def linkStep (rv : ℕ → ℕ) (a : Reg) (co : List Reg) (r : ℕ) : Reg :=
  match a.mode with
  | .find1 => findStep a co r .w1
  | .find2 => findStep a co r .w2
  | .w1 =>
    if r == 0 && decide (L1 a.N ≤ a.T + 8) then
      { a with retp := a.clp.map rv, mv := a.clp, mode := .at1 }
    else a
  | .at1 =>
    match (if r == 0 then co.find? holder else none) with
    | some y => { a with tgt := y.lab, mv := a.retp, mode := .upA }
    | none => a
  | .upA =>
    if a.dep == 0 then
      (if r == 0 then collectStep { startTour a .collect with col := none } co r else a)
    else match rd a co r with
      | none => a
      | some h => { a with got := true, mv := (recHere h).par, dmv := 2 }
  | .collect => collectStep a co r
  | .w2 =>
    if r == 0 && decide (L2 a.N ≤ a.T + 8) then
      if decide (a.tgt < a.lab) && ltO a.col a.lab then { a with mode := .idle }
      else { a with retp := a.clp.map rv, ap := a.clp.map rv, mv := a.clp, mode := .at2 }
    else a
  | .at2 =>
    match (if r == 0 then co.find? holder else none) with
    | some y =>
      { a with
          ln := match minO ((co.filter fun b => b.role == .lead && b.mode == .at2 &&
              decide (a.ap.getD 0 < b.ap.getD 0)).filterMap (·.ap)) with
            | some p => some p
            | none => y.rec0.kid
          mv := a.retp, mode := .upB, lk := 1 }
    | none => a
  | .upB =>
    match rd a co r with
    | none => a
    | some h =>
      let R := recHere h
      let a := { a with got := true }
      if a.lk == 1 then
        let b := { issue a .link a.clp a.ln none with lk := 0 }
        if a.dep == 0 then b else { b with mv := R.par, dmv := 2 }
      else if a.dep == 0 then { issue a .noroot none none none with mode := .idle }
      else { a with mv := R.par, dmv := 2 }
  | _ => a

/-- What a leader does at the first round of phases G and L. -/
def leadStart (o : Reg) : Reg :=
  if o.T == G0 o.N && o.mode == .idle then
    { startTour o .cover with dep := 0, carry := true, ev := .no, pend := false, plen := 0 }
  else if o.T == L0 o.N then
    (if o.ev == .meet then { startTour o .find1 with dep := 0, carry := false }
      else { o with carry := false })
  else o

/-- A leader. -/
def leader (deg : ℕ) (rv : ℕ → ℕ) (o : Reg) (co : List Reg) (r : ℕ) : Out :=
  if o.probe == 2 then prober o co r
  else if r == 7 then
    if o.probe == 1 then startProbe deg rv { o with cmd := .no, got := false } o.off
    else
      let a : Reg := match o.mv with
        | some p =>
          if o.mode == Mode.cover && o.pend then
            { (match o.plen with
                | 0 => { o with o0 := p, b0 := rv p }
                | 1 => { o with o1 := p, b1 := rv p }
                | _ => { o with o2 := p, b2 := rv p } : Reg) with plen := o.plen + 1 }
          else o
        | none => o
      ({ a with
          dep := newDep o
          claim := if o.claim == 1 then 3 else if o.claim == 2 then 4 else o.claim
          mv := none, cmd := .no, dmv := 0, got := false }, o.mv)
  else
    let a := leadStart o
    (if a.claim == 3 then claimAway a co r
      else if a.claim == 4 then
        (match rd a co r with
          | none => a
          | some _ => claimBack { a with got := true })
      else match a.mode with
        | .cover => coverStep a co r
        | .expand => expandStep deg rv a co r
        | .ret => retStep a co r
        | .uncover => uncoverStep a co r
        | _ => linkStep rv a co r, none)

/-! ## The clock and the whole rule -/

/-- At the end of phases U and G a robot forgets its scratch fields. -/
def norm (a : Reg) : Reg :=
  match a.role with
  | .neu => a
  | .stl => stlReg a.id a.lab a.N a.T a.rec0
  | .free => freeReg a.id a.lab a.N a.T
  | .lead => leadReg a.id a.lab a.N a.T a.s a.t a.ev

/-- At the end of a stage `N` doubles, the clock restarts, and a leader is unsettled again. -/
def newStage (a : Reg) : Reg :=
  match a.role with
  | .neu => a
  | .stl => stlReg a.id a.lab (2 * a.N) 0
      { a.rec0 with door := none, minIn := none, par2 := none, kid2 := none, sib2 := none }
  | .free => freeReg a.id a.lab (2 * a.N) 0
  | .lead => freeReg a.id a.lab (2 * a.N) 0

/-- One tick of the clock. -/
def tick (a : Reg) : Reg :=
  let b := { a with T := a.T + 1 }
  if b.T == LE b.N then newStage b
  else if b.T == G0 b.N || b.T == L0 b.N then norm b
  else b

/-- Round 0: the least identifier at each node settles there. -/
def firstStep (o : Reg) (co : List Reg) : Reg :=
  let m := (co.map (·.id)).foldr min o.id
  if m == o.id then stlReg o.id m 1 0 { root := true } else freeReg o.id m 1 0

/-- A neutral robot stays as it is unless a leader takes its node. -/
def neutralStep (o : Reg) (co : List Reg) : Reg :=
  match co.find? fun b => b.role == .lead && b.cmd == .take with
  | none => o
  | some b => tick (becomeSet { o with lab := b.lab, N := b.N, T := b.T } {} b.a1 b.a2)

/-- **One Compute on decoded lights**, from the degree, the reverse ports, the own register and the
registers of the co-located robots. -/
def core (deg : ℕ) (rv : ℕ → ℕ) (o : Reg) (co : List Reg) : Out :=
  if o.fresh then (firstStep o co, none)
  else if o.role == .neu then (neutralStep o co, none)
  else
    let r := o.T % 8
    let o := if o.T == 0 && o.role == .stl && o.rec0.root then
      { o with walk := true, mode := .t1, down := true } else o
    let x := match o.role with
      | .lead => leader deg rv o co r
      | .free => freeStep deg rv o co r
      | _ => if o.walk then walker rv o co r else settler o co r
    if x.1.role == .neu then x else (tick x.1, x.2)

/-! ## Encoding in one number -/

/-- An optional number, shifted by one. -/
def o2n : Option ℕ → ℕ
  | none => 0
  | some a => a + 1

/-- Inverse of `o2n`. -/
def n2o : ℕ → Option ℕ
  | 0 => none
  | a + 1 => some a

/-- Inverse of `b2n`. -/
def n2b (a : ℕ) : Bool := a == 1

/-- Number of a role. -/
def Role.code : Role → ℕ
  | .neu => 0 | .stl => 1 | .free => 2 | .lead => 3

/-- Role of a number. -/
def Role.dec : ℕ → Role
  | 0 => .neu | 1 => .stl | 2 => .free | _ => .lead

/-- Number of a mode. -/
def Mode.code : Mode → ℕ
  | .idle => 0 | .t1 => 1 | .abort => 2 | .t2 => 3 | .t2end => 4 | .cover => 5 | .expand => 6
  | .ret => 7 | .uncover => 8 | .find1 => 9 | .w1 => 10 | .at1 => 11 | .upA => 12
  | .collect => 13 | .find2 => 14 | .w2 => 15 | .at2 => 16 | .upB => 17

/-- Mode of a number. -/
def Mode.dec : ℕ → Mode
  | 0 => .idle | 1 => .t1 | 2 => .abort | 3 => .t2 | 4 => .t2end | 5 => .cover | 6 => .expand
  | 7 => .ret | 8 => .uncover | 9 => .find1 | 10 => .w1 | 11 => .at1 | 12 => .upA
  | 13 => .collect | 14 => .find2 | 15 => .w2 | 16 => .at2 | _ => .upB

/-- Number of a command. -/
def Cmd.code : Cmd → ℕ
  | .no => 0 | .enter => 1 | .f2 => 2 | .commit => 3 | .neut => 4 | .pair => 5 | .setf => 6
  | .door => 7 | .take => 8 | .unpair => 9 | .link => 10 | .noroot => 11

/-- Command of a number. -/
def Cmd.dec : ℕ → Cmd
  | 0 => .no | 1 => .enter | 2 => .f2 | 3 => .commit | 4 => .neut | 5 => .pair | 6 => .setf
  | 7 => .door | 8 => .take | 9 => .unpair | 10 => .link | _ => .noroot

/-- Number of an event. -/
def Ev.code : Ev → ℕ
  | .no => 0 | .full => 1 | .big => 2 | .meet => 3 | .quota => 4

/-- Event of a number. -/
def Ev.dec : ℕ → Ev
  | 0 => .no | 1 => .full | 2 => .big | 3 => .meet | _ => .quota

theorem n2o_o2n (a : Option ℕ) : n2o (o2n a) = a := by cases a <;> rfl
theorem n2b_b2n (a : Bool) : n2b (b2n a) = a := by cases a <;> rfl
theorem Role.dec_code (a : Role) : Role.dec a.code = a := by cases a <;> rfl
theorem Mode.dec_code (a : Mode) : Mode.dec a.code = a := by cases a <;> rfl
theorem Cmd.dec_code (a : Cmd) : Cmd.dec a.code = a := by cases a <;> rfl
theorem Ev.dec_code (a : Ev) : Ev.dec a.code = a := by cases a <;> rfl

/-- The stored fields of a register as numbers (all but `id`, which is the label of the light). -/
def fields (a : Reg) : List ℕ :=
  [b2n a.fresh, a.role.code, a.lab, a.N, a.T,
   o2n a.rec0.par, o2n a.rec0.kid, o2n a.rec0.sib, o2n a.rec0.link, o2n a.rec0.lsib,
   o2n a.rec0.door, o2n a.rec0.minIn, b2n a.rec0.root, o2n a.rec0.par2, o2n a.rec0.kid2,
   o2n a.rec0.sib2,
   o2n a.rec1.par, o2n a.rec1.kid, o2n a.rec1.sib, o2n a.rec1.link, o2n a.rec1.lsib,
   o2n a.rec1.door, o2n a.rec1.minIn, b2n a.rec1.root, o2n a.rec1.par2, o2n a.rec1.kid2,
   o2n a.rec1.sib2,
   b2n a.two, a.here, a.plen, a.o0, a.o1, a.o2, a.b0, a.b1, a.b2, a.trip, b2n a.transit,
   b2n a.walk, a.mode.code, b2n a.down, o2n a.q, o2n a.nx, o2n a.fr, a.dep, a.cs, a.cf,
   b2n a.carry, o2n a.mv, a.dmv, b2n a.fini, o2n a.pf,
   a.s, a.t, a.cmd.code, o2n a.a1, o2n a.a2, o2n a.a3, b2n a.pend, b2n a.wait, a.off, o2n a.vf,
   a.probe, a.res, o2n a.resp, o2n a.retp, a.claim, o2n a.clp, a.ok, a.added, a.quota,
   a.ev.code, a.scan, a.tgt, o2n a.col, a.lk, o2n a.ln, o2n a.ap, b2n a.got]

/-- Read the fields back. -/
def ofFields (l : List ℕ) : Reg where
  fresh := n2b (l.getD 0 0)
  role := Role.dec (l.getD 1 0)
  lab := l.getD 2 0
  N := l.getD 3 0
  T := l.getD 4 0
  rec0 :=
    { par := n2o (l.getD 5 0), kid := n2o (l.getD 6 0), sib := n2o (l.getD 7 0)
      link := n2o (l.getD 8 0), lsib := n2o (l.getD 9 0), door := n2o (l.getD 10 0)
      minIn := n2o (l.getD 11 0), root := n2b (l.getD 12 0), par2 := n2o (l.getD 13 0)
      kid2 := n2o (l.getD 14 0), sib2 := n2o (l.getD 15 0) }
  rec1 :=
    { par := n2o (l.getD 16 0), kid := n2o (l.getD 17 0), sib := n2o (l.getD 18 0)
      link := n2o (l.getD 19 0), lsib := n2o (l.getD 20 0), door := n2o (l.getD 21 0)
      minIn := n2o (l.getD 22 0), root := n2b (l.getD 23 0), par2 := n2o (l.getD 24 0)
      kid2 := n2o (l.getD 25 0), sib2 := n2o (l.getD 26 0) }
  two := n2b (l.getD 27 0)
  here := l.getD 28 0
  plen := l.getD 29 0
  o0 := l.getD 30 0
  o1 := l.getD 31 0
  o2 := l.getD 32 0
  b0 := l.getD 33 0
  b1 := l.getD 34 0
  b2 := l.getD 35 0
  trip := l.getD 36 0
  transit := n2b (l.getD 37 0)
  walk := n2b (l.getD 38 0)
  mode := Mode.dec (l.getD 39 0)
  down := n2b (l.getD 40 0)
  q := n2o (l.getD 41 0)
  nx := n2o (l.getD 42 0)
  fr := n2o (l.getD 43 0)
  dep := l.getD 44 0
  cs := l.getD 45 0
  cf := l.getD 46 0
  carry := n2b (l.getD 47 0)
  mv := n2o (l.getD 48 0)
  dmv := l.getD 49 0
  fini := n2b (l.getD 50 0)
  pf := n2o (l.getD 51 0)
  s := l.getD 52 0
  t := l.getD 53 0
  cmd := Cmd.dec (l.getD 54 0)
  a1 := n2o (l.getD 55 0)
  a2 := n2o (l.getD 56 0)
  a3 := n2o (l.getD 57 0)
  pend := n2b (l.getD 58 0)
  wait := n2b (l.getD 59 0)
  off := l.getD 60 0
  vf := n2o (l.getD 61 0)
  probe := l.getD 62 0
  res := l.getD 63 0
  resp := n2o (l.getD 64 0)
  retp := n2o (l.getD 65 0)
  claim := l.getD 66 0
  clp := n2o (l.getD 67 0)
  ok := l.getD 68 0
  added := l.getD 69 0
  quota := l.getD 70 0
  ev := Ev.dec (l.getD 71 0)
  scan := l.getD 72 0
  tgt := l.getD 73 0
  col := n2o (l.getD 74 0)
  lk := l.getD 75 0
  ln := n2o (l.getD 76 0)
  ap := n2o (l.getD 77 0)
  got := n2b (l.getD 78 0)

/-- The 79 fields, padded to `128` numbers. -/
def padded (a : Reg) : List ℕ := fields a ++ List.replicate 49 0

theorem length_padded (a : Reg) : (padded a).length = 2 ^ 7 := by
  simp [padded, fields]

/-- The register as one number. -/
def encode (a : Reg) : ℕ := encT 7 (padded a)

/-- The fields of a number. -/
def decode (x : ℕ) : Reg := ofFields (decT 7 x)

theorem ofFields_padded (a : Reg) : ofFields (padded a) = { a with id := 0 } := by
  apply Reg.ext <;>
    first
    | rfl
    | exact n2o_o2n _
    | exact n2b_b2n _
    | exact Role.dec_code _
    | exact Mode.dec_code _
    | exact Cmd.dec_code _
    | exact Ev.dec_code _
    | (apply NodeRec.ext <;> first | exact n2o_o2n _ | exact n2b_b2n _)

/-- Decoding gives the register back, but for the identifier, which is not stored. -/
theorem decode_encode (a : Reg) : decode (encode a) = { a with id := 0 } := by
  rw [decode, encode, decT_encT 7 _ (length_padded a), ofFields_padded]

/-- If every field is at most `B`, the number has at most `128 · size B` bits. -/
theorem size_encode_le (a : Reg) (B : ℕ) (h : ∀ x ∈ fields a, x ≤ B) :
    Nat.size (encode a) ≤ 128 * Nat.size B := by
  refine size_encT_le 7 (padded a) (Nat.size B) fun x hx => Nat.size_le_size ?_
  rcases List.mem_append.1 hx with hx | hx
  · exact h x hx
  · rw [List.eq_of_mem_replicate hx]; exact Nat.zero_le _

/-! ## The rule of the engine -/

/-- The decoded light: the stored fields, and the label as identifier. -/
def view {D : ℕ} (m : AMem 1 D) : Reg := { decode m.reg with id := m.label.getD 0 }

theorem view_id {D : ℕ} (m : AMem 1 D) : (view m).id = m.label.getD 0 := rfl

/-- A light as one number (label and register), to list the co-located lights in a fixed order. -/
def key {D : ℕ} (m : AMem 1 D) : ℕ := Nat.pair (m.label.getD 0) m.reg

/-- The decoded light of a key. -/
def unkey (x : ℕ) : Reg := { decode x.unpair.2 with id := x.unpair.1 }

theorem unkey_key {D : ℕ} (m : AMem 1 D) : unkey (key m) = view m := by
  simp only [unkey, key, view, Nat.unpair_pair]

/-- The decoded lights of the co-located robots, in the order of their keys. -/
def views {D : ℕ} (co : Multiset (AMem 1 D)) : List Reg :=
  ((co.map key).sort (· ≤ ·)).map unkey

theorem mem_views {D : ℕ} {co : Multiset (AMem 1 D)} {b : Reg} (h : b ∈ views co) :
    ∃ m ∈ co, b = view m := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.1 ((Multiset.mem_sort _).1 hx)
  exact ⟨m, hm, unkey_key m⟩

/-- The reverse ports as a function on numbers. -/
def revN {D : ℕ} (rv : Fin D → Fin D) (q : ℕ) : ℕ := if h : q < D then (rv ⟨q, h⟩).val else 0

/-- The light that stores a register. -/
def store {D : ℕ} (own : AMem 1 D) (a : Reg) : AMem 1 D :=
  { mem := { entry := none, data := 0 }, label := own.label, reg := encode a }

/-- Reading back a stored register (the run resets the label of the new light). -/
theorem view_store {D : ℕ} (own : AMem 1 D) (a : Reg) (h : a.id = own.label.getD 0) :
    view { store own a with label := own.label } = a := by
  simp only [view, store, decode_encode]
  rw [← h]

/-- **The rule.**  Our completion of [Kshemkalyani2025Almost] §8.1, not the printed algorithm. -/
def slRule : ARule 1 := fun D deg rv own others =>
  (store own (core deg (revN rv) (view own) (views others)).1,
    toAct D (core deg (revN rv) (view own) (views others)).2)

/-- **The initial light**, the same for all robots (the run adds the label). -/
def slInit : ∀ D, AMem 1 D := fun _ =>
  { mem := { entry := none, data := 0 }, label := none, reg := encode { fresh := true } }

/-! ## Sample runs of `core`

A sanity check of the definitions, not a part of the argument.  A graph is a list: the entry `p` of
the entry `v` is the neighbour behind the port `p` of `v` and the port at its other end. -/

/-- A configuration: the node and the register of each robot. -/
abbrev Cfg : Type := List (ℕ × Reg)

/-- One synchronous round. -/
def tStep (g : List (List (ℕ × ℕ))) (c : Cfg) : Cfg :=
  c.map fun x =>
    let ports := g.getD x.1 []
    let y := core ports.length (fun p => (ports.getD p (0, 0)).2) x.2
      ((c.filter fun z => z.1 == x.1 && z.2.id != x.2.id).map (·.2))
    ((match y.2 with | some p => (ports.getD p (99, 0)).1 | none => x.1), y.1)

/-- `m` rounds; the empty configuration if a robot leaves through a port that does not exist. -/
def tRounds (g : List (List (ℕ × ℕ))) : ℕ → Cfg → Cfg
  | 0, c => c
  | m + 1, c =>
    let d := tStep g c
    if d.all fun x => decide (x.1 < 99) && decide (x.2.T < 100000) then tRounds g m d else []

/-- Does nothing but the clock of this robot change until the next phase begins? -/
def tQuiet (a : Reg) : Bool :=
  a.role == .neu || (!a.walk && !a.two && !a.transit && a.mv.isNone && a.cmd == .no &&
    (a.role != .lead || a.mode == .idle || a.mode == .w1 || a.mode == .w2))

/-- Conditions at the end of phase U (`Unified.count` and the root clause of `ActiveAt`, trees being
told apart by their labels) and at the end of phase G (`Stopped`); at both, and at the start of a
stage, settled and neutral robots are on different nodes. -/
def tCheck (c : Cfg) (N T : ℕ) : Bool :=
  let leads := c.filter fun x => x.2.role == .lead
  let homes : List ℕ := (c.filter fun x => x.2.role == .stl || x.2.role == .neu).map fun x => x.1
  if T == 0 then decide homes.Nodup && leads.isEmpty
  else if T == G0 N then
    decide homes.Nodup && leads.all fun x =>
      let team := c.filter fun y => y.2.role != .neu && y.2.lab == x.2.lab
      x.2.s == team.length && decide (x.2.s < 2 * N) && decide (N ≤ x.2.s) &&
        x.2.t == (team.filter fun y => y.2.role == .stl).length &&
        team.all fun y => y.2.role == .stl || y.1 == x.1
  else if T == L0 N then
    decide homes.Nodup &&
      leads.all fun x => x.2.mode == .idle && (x.2.ev == .big || x.2.ev == .meet)
  else true

/-- A whole run, slot by slot, for at most `m` steps.  Idle stretches are skipped: if all robots are
quiet, the clocks are set to one slot before the next phase boundary or joint step. -/
def tRun (g : List (List (ℕ × ℕ))) : ℕ → Cfg → Cfg
  | 0, _ => []
  | m + 1, c =>
    match c.find? fun x => x.2.role != .neu with
    | none => c
    | some x =>
      let N := x.2.N
      let T := x.2.T
      let stops := [G0 N - 8, L0 N - 8, L1 N - 8, L2 N - 8, LE N - 8]
      if !tCheck c N T then []
      else if c.all (fun y => tQuiet y.2) && T != 0 && T != G0 N && T != L0 N &&
          !stops.contains T then
        match stops.find? fun b => decide (T < b) with
        | some b => tRun g m
            (c.map fun y => if y.2.role == .neu then y else (y.1, { y.2 with T := b }))
        | none => []
      else tRun g m (tRounds g 8 c)

/-- Do the robots, started on the nodes of the list `start`, end neutral on different nodes? -/
def tOk (g : List (List (ℕ × ℕ))) (start : List ℕ) : Bool :=
  let c := tRun g 600
    (tRounds g 1 (start.zipIdx.map fun x => (x.1, { id := x.2, fresh := true })))
  c.length == start.length && c.all (fun x => x.2.role == .neu) && decide (c.map (·.1)).Nodup

/-- Sample run: two groups on a path of 4 nodes (both trees meet; one drops its link). -/
theorem sample_path4 :
    tOk [[(1, 0)], [(0, 0), (2, 0)], [(1, 1), (3, 0)], [(2, 1)]] [0, 0, 1, 1] = true := by
  decide +kernel

/-- Sample run: two groups on a ring of 4 nodes. -/
theorem sample_ring4 :
    tOk [[(1, 0), (3, 0)], [(0, 0), (2, 1)], [(3, 1), (1, 1)], [(0, 1), (2, 0)]]
      [0, 0, 2, 2] = true := by
  decide +kernel

/-- Sample run: three groups on a star with 4 leaves (two leaders claim the centre together). -/
theorem sample_star5 :
    tOk [[(1, 0), (2, 0), (3, 0), (4, 0)], [(0, 0)], [(0, 1)], [(0, 2)], [(0, 3)]]
      [1, 1, 2, 2, 3] = true := by
  decide +kernel

/-- Sample run: one group on the complete graph with 4 nodes. -/
theorem sample_complete4 :
    tOk [[(1, 0), (2, 0), (3, 0)], [(0, 0), (2, 1), (3, 1)], [(0, 1), (1, 1), (3, 2)],
      [(0, 2), (1, 2), (2, 2)]] [3, 3, 3, 3] = true := by
  decide +kernel

/-- Sample run: three groups on a path of 6 nodes. -/
theorem sample_path6 :
    tOk [[(1, 0)], [(0, 0), (2, 0)], [(1, 1), (3, 0)], [(2, 1), (4, 0)], [(3, 1), (5, 0)], [(4, 1)]]
      [0, 0, 2, 2, 5, 5] = true := by
  decide +kernel

/-- Sample run: one group on a path of 3 nodes with a self-loop in the middle. -/
theorem sample_loop3 :
    tOk [[(1, 1)], [(1, 0), (0, 0), (2, 0)], [(1, 2)]] [1, 1, 1] = true := by
  decide +kernel

/-- Sample run: one group in the middle of a path of 7 nodes. -/
theorem sample_path7 :
    tOk [[(1, 0)], [(0, 0), (2, 0)], [(1, 1), (3, 0)], [(2, 1), (4, 0)], [(3, 1), (5, 0)],
      [(4, 1), (6, 0)], [(5, 1)]] [3, 3, 3, 3, 3, 3, 3] = true := by
  decide +kernel

/-- Sample run: three robots next to two single ones on a path of 5 nodes (the tree takes over
neutral robots). -/
theorem sample_path5 :
    tOk [[(1, 0)], [(0, 0), (2, 0)], [(1, 1), (3, 0)], [(2, 1), (4, 0)], [(3, 1)]]
      [0, 0, 0, 1, 2] = true := by
  decide +kernel

/-! ## Snapshots and components -/

/-- The runs of the rule. -/
abbrev Run (n D k : ℕ) : Type := WRun 1 slRule slInit n D k

/-- Every robot is active in every round. -/
def Sync {n D k : ℕ} (R : Run n D k) : Prop := ∀ t, R.act t = Set.univ

/-- What a round begins with: the graph, the positions and the decoded lights. -/
structure Snap (n D k : ℕ) where
  G : PortGraph (Fin n) D
  pos : Fin k → Fin n
  reg : Fin k → Reg

/-- The snapshot of a run at the beginning of round `t`. -/
def snap {n D k : ℕ} (R : Run n D k) (t : ℕ) : Snap n D k :=
  ⟨R.G, R.pos t, fun i => view (R.lt t i)⟩

/-- The pointer of a settled robot towards another tree node: its parent (`true`) or its link. -/
def upPort (a : Reg) : Bool → Option ℕ
  | true => a.rec0.par
  | false => a.rec0.link

/-- The next entry of the child list that the pointer belongs to. -/
def nextPort (a : Reg) : Bool → Option ℕ
  | true => a.rec0.sib
  | false => a.rec0.lsib

namespace Snap

variable {n D k : ℕ} (S : Snap n D k)

/-- The role of a robot. -/
def role (i : Fin k) : Role := (S.reg i).role

/-- The node behind a valid port. -/
def hop (v : Fin n) (p : ℕ) : Option (Fin n) :=
  if h : p < D then (if p < S.G.degree v then some (S.G.nbr v ⟨p, h⟩) else none) else none

/-- The parent pointer (`b = true`) or the link of `i` leads to the node of `j`. -/
def Points (i : Fin k) (b : Bool) (j : Fin k) : Prop :=
  S.role i = .stl ∧ S.role j = .stl ∧
    ∃ p, upPort (S.reg i) b = some p ∧ S.hop (S.pos i) p = some (S.pos j)

/-- `i` points to `j`, or `i` is an unsettled robot or a leader on the node of `j`. -/
def Joined (i j : Fin k) : Prop :=
  (∃ b, S.Points i b j) ∨
    ((S.role i = .free ∨ S.role i = .lead) ∧ S.role j = .stl ∧ S.pos i = S.pos j)

/-- `i` and `j` are in the same component. -/
def Same (i j : Fin k) : Prop := Relation.EqvGen S.Joined i j

open Classical in
/-- The robots of the component of `i`. -/
noncomputable def team (i : Fin k) : Finset (Fin k) := Finset.univ.filter fun j => S.Same i j

/-- The settled robots of the component of `i`. -/
noncomputable def settled (i : Fin k) : Finset (Fin k) := (S.team i).filter fun j => S.role j = .stl

open Classical in
/-- The parent pointers and links of the component of `i`. -/
noncomputable def edges (i : Fin k) : Finset (Fin k × Bool) :=
  Finset.univ.filter fun x => S.Same i x.1 ∧ S.role x.1 = .stl ∧ upPort (S.reg x.1) x.2 ≠ none

/-- `l` is the child list that begins with the port `o` of the parent: the entry `x` is reached by the
port at the other end of its pointer. -/
def Chained : Option ℕ → List (Fin k × Bool) → Prop
  | o, [] => o = none
  | o, x :: l => o = (upPort (S.reg x.1) x.2).map (revN (S.G.rev (S.pos x.1))) ∧
      Chained (nextPort (S.reg x.1) x.2) l

/-- **The clause on the roots**: a settled robot with the root flag has no parent pointer and no link. -/
def RootTop : Prop :=
  ∀ i, S.role i = .stl → (S.reg i).rec0.root = true →
    (S.reg i).rec0.par = none ∧ (S.reg i).rec0.link = none

/-- The pointer invariant **without the clause on the roots**: clauses (a) to (d) of the contract.  It is
used alone only in counterexamples; the invariant is `Forest`. -/
structure ForestButTop : Prop where
  /-- one settled or neutral robot per node -/
  apart : ∀ i j, i ≠ j → (S.role i = .stl ∨ S.role i = .neu) → (S.role j = .stl ∨ S.role j = .neu) →
    S.pos i ≠ S.pos j
  /-- unsettled robots and leaders stand on a labelled node -/
  home : ∀ i, S.role i = .free ∨ S.role i = .lead → ∃ j, S.role j = .stl ∧ S.pos i = S.pos j
  /-- every pointer leads to a labelled node -/
  ups : ∀ i b, S.role i = .stl → upPort (S.reg i) b ≠ none → ∃ j, S.Points i b j
  /-- the child list of a node lists exactly the pointers to it -/
  kids : ∀ j, S.role j = .stl → ∃ l : List (Fin k × Bool),
    l.Nodup ∧ (∀ x, x ∈ l ↔ S.Points x.1 x.2 j) ∧ S.Chained (S.reg j).rec0.kid l
  /-- each component is a tree: one pointer less than nodes -/
  tree : ∀ i, S.role i ≠ .neu → (S.edges i).card + 1 = (S.settled i).card
  /-- each component has one root flag -/
  root : ∀ i, S.role i ≠ .neu → ∃! r, S.Same i r ∧ S.role r = .stl ∧ (S.reg r).rec0.root = true
  /-- a label is the identifier of a robot of the component -/
  label : ∀ i, S.role i ≠ .neu → ∃ j, S.Same i j ∧ (S.reg j).id = (S.reg i).lab

/-- **The pointer invariant**: clauses (a) to (d) of the contract, and the clause on the roots. -/
structure Forest : Prop extends S.ForestButTop where
  /-- the flagged root is the top of its tree: no parent pointer and no link -/
  top : S.RootTop

theorem mem_team {i j : Fin k} : j ∈ S.team i ↔ S.Same i j := by simp [team]

variable {S}

theorem Same.refl (i : Fin k) : S.Same i i := Relation.EqvGen.refl i
theorem Same.symm {i j : Fin k} (h : S.Same i j) : S.Same j i := Relation.EqvGen.symm _ _ h
theorem Same.trans {i j l : Fin k} (h : S.Same i j) (h' : S.Same j l) : S.Same i l :=
  Relation.EqvGen.trans _ _ _ h h'

end Snap

/-! ## The state at the phase boundaries -/

/-- Registers at the start of stage `N`: neutral, settled or unsettled robots at rest, clock `0`. -/
def StageReg (N : ℕ) (a : Reg) : Prop :=
  a = neuReg a.id ∨
  (∃ lab r, a = stlReg a.id lab N 0 r ∧ r.door = none ∧ r.minIn = none) ∨
  ∃ lab, a = freeReg a.id lab N 0

/-- Registers at the end of phases U and G: robots at rest, common clock `T`. -/
def PhaseReg (N T : ℕ) (a : Reg) : Prop :=
  a = neuReg a.id ∨
  (∃ lab r, a = stlReg a.id lab N T r ∧ r.minIn = none) ∨
  (∃ lab, a = freeReg a.id lab N T) ∨
  ∃ lab s t e, a = leadReg a.id lab N T s t e

variable {n D k : ℕ}

/-- **The invariant `I(N)`** at the start of stage `N`. -/
structure StageInv (S : Snap n D k) (N : ℕ) : Prop where
  forest : S.Forest
  regs : ∀ i, StageReg N (S.reg i)
  /-- clause (e): a component with an unsettled robot has at least `N` robots -/
  size : ∀ i, S.role i = .free → N ≤ (S.team i).card

/-- `ld` leads its component: one label, no links, all unsettled robots at the root, and fewer than
`2N` robots. -/
structure ActiveAt (S : Snap n D k) (N : ℕ) (ld : Fin k) : Prop where
  lead : S.role ld = .lead
  only : ∀ i, S.Same ld i → S.role i = .lead → i = ld
  lab : ∀ i, S.Same ld i → (S.reg i).lab = (S.reg ld).lab
  link : ∀ i, S.Same ld i → (S.reg i).rec0.link = none
  root : ∃ r, S.Same ld r ∧ S.role r = .stl ∧ (S.reg r).rec0.root = true ∧
    ∀ i, S.Same ld i → S.role i ≠ .stl → S.pos i = S.pos r
  small : (S.team ld).card < 2 * N

/-- **After phase U**, compared with the start `S₀` of the stage: every labelled component is frozen
(at least `2N` robots, no leader) or active. -/
structure Unified (S₀ S : Snap n D k) (N : ℕ) : Prop where
  forest : S.Forest
  regs : ∀ i, PhaseReg N (G0 N) (S.reg i)
  /-- the components that keep a label are components of the start -/
  same : ∀ i j, S.role i ≠ .neu → (S.Same i j ↔ S₀.Same i j)
  /-- a leader was unsettled -/
  lead0 : ∀ i, S.role i = .lead → S₀.role i = .free
  comp : ∀ i, S.role i ≠ .neu →
    (2 * N ≤ (S.team i).card ∧ ∀ j, S.Same i j → S.role j ≠ .lead) ∨
      ∃ ld, S.Same i ld ∧ ActiveAt S N ld
  /-- a leader knows its numbers of robots and of nodes -/
  count : ∀ i, S.role i = .lead →
    (S.reg i).s = (S.team i).card ∧ (S.reg i).t = (S.settled i).card
  doors : ∀ i, S.role i = .stl → (S.reg i).rec0.door = none

/-- The tree of the leader `ld` met another tree: the port `p` of its node `v` leads to the node of
`y`. -/
structure MeetAt (S : Snap n D k) (N : ℕ) (ld v : Fin k) (p : ℕ) (y : Fin k) : Prop where
  active : ActiveAt S N ld
  ev : (S.reg ld).ev = .meet
  mem : S.Same ld v
  stl : S.role v = .stl
  door : (S.reg v).rec0.door = some p
  hop : S.hop (S.pos v) p = some (S.pos y)
  other : S.role y = .stl
  foreign : ¬ S.Same ld y
  uniq : ∀ j q, S.Same ld j → S.role j = .stl → (S.reg j).rec0.door = some q → j = v

/-- **After phase G**, compared with the end `S₀` of phase U: an unsettled robot or a leader is in a
component of at least `2N` robots or in a tree that met another one. -/
structure Grown (S₀ S : Snap n D k) (N : ℕ) : Prop where
  forest : S.Forest
  regs : ∀ i, PhaseReg N (L0 N) (S.reg i)
  /-- components only grow -/
  mono : ∀ i j, S₀.Same i j → S.Same i j
  /-- every labelled component contains an old one -/
  old : ∀ i, S.role i ≠ .neu → ∃ j, S₀.role j ≠ .neu ∧ S.Same i j
  stopped : ∀ i, S.role i = .free ∨ S.role i = .lead →
    2 * N ≤ (S.team i).card ∨ ∃ ld v p y, S.Same i ld ∧ MeetAt S N ld v p y
  /-- a leader with the event `meet` has met a foreign tree, whatever the size of its component -/
  met : ∀ ld, S.role ld = .lead → (S.reg ld).ev = .meet → ∃ v p y, MeetAt S N ld v p y

/-- **The drop rule**: the tree of `ld`, whose door leads to `y`, gives up its link iff its label is
larger than the label of `y` and a tree with a smaller label has its door to it. -/
def Drops (S : Snap n D k) (N : ℕ) (ld y : Fin k) : Prop :=
  (S.reg y).lab < (S.reg ld).lab ∧
    ∃ w v p z, MeetAt S N w v p z ∧ S.Same ld z ∧ (S.reg w).lab < (S.reg ld).lab

/-- **After phase L**, compared with the end `S₀` of phase G, *without* clause (e) of the next
invariant, which is proved in `stage_size`. -/
structure Linked (S₀ S : Snap n D k) (N : ℕ) : Prop where
  forest : S.Forest
  regs : ∀ i, StageReg (2 * N) (S.reg i)
  /-- nobody becomes unsettled -/
  free0 : ∀ i, S.role i = .free → S₀.role i = .free ∨ S₀.role i = .lead
  /-- components only merge -/
  mono : ∀ i j, S₀.Same i j → S.Same i j
  /-- a link that is not dropped joins the two components -/
  keep : ∀ ld v p y, MeetAt S₀ N ld v p y → ¬ Drops S₀ N ld y → S.Same ld y

/-! ## Times -/

/-- The first round of stage number `s`, in which `N = 2 ^ s`. -/
def start : ℕ → ℕ
  | 0 => 1
  | s + 1 => start s + LE (2 ^ s)

/-- The first round of slot `j` of phase G in stage number `s`. -/
def slotT (s j : ℕ) : ℕ := start s + G0 (2 ^ s) + 8 * j

/-- The number of slots of phase G in stage number `s`. -/
def growSlots (s : ℕ) : ℕ := 300 * 2 ^ s + 40

theorem start_eq (s : ℕ) : start s + 2671 = 2672 * 2 ^ s + 576 * s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [start, LE, L2, L1, L0, G0, pow_succ]
    omega

/-! ## The tours of a growth iteration, seen in the leader's register -/

/-- Robot `i` leads and begins an iteration at slot `j`, with `m` nodes. -/
structure IterAt (S : Snap n D k) (N j : ℕ) (i : Fin k) (m : ℕ) : Prop where
  lead : S.role i = .lead
  t : (S.reg i).t = m
  pos : 0 < m
  lt : m < (S.reg i).s
  small : (S.reg i).s < 2 * N
  mode : ((S.reg i).mode = .idle ∧ j = 0) ∨
    ((S.reg i).mode = .cover ∧ (S.reg i).dep = 0 ∧ (S.reg i).down = true ∧
      (S.reg i).pend = false ∧ (S.reg i).wait = false)

/-- Robot `i` leads and begins an EXPAND tour, with `m` nodes. -/
structure ExpandAt (S : Snap n D k) (N : ℕ) (i : Fin k) (m : ℕ) : Prop where
  lead : S.role i = .lead
  t : (S.reg i).t = m
  pos : 0 < m
  lt : m < (S.reg i).s
  small : (S.reg i).s < 2 * N
  mode : (S.reg i).mode = .expand ∧ (S.reg i).dep = 0 ∧ (S.reg i).down = true ∧
    (S.reg i).probe = 0 ∧ (S.reg i).scan = 0 ∧ (S.reg i).claim = 0 ∧ (S.reg i).added = 0 ∧
    (S.reg i).quota = (m + 3) / 4

/-- Robot `i` leads and begins an UNCOVER tour, with `m` nodes, after the event `e`. -/
structure UncoverAt (S : Snap n D k) (i : Fin k) (m : ℕ) (e : Ev) : Prop where
  lead : S.role i = .lead
  t : (S.reg i).t = m
  ev : (S.reg i).ev = e
  ne : e ≠ .no
  mode : (S.reg i).dep = 0 ∧ ((S.reg i).mode = .ret ∨
    ((S.reg i).mode = .uncover ∧ (S.reg i).down = true ∧ (S.reg i).nx = none))

/-- Robot `i` is settled, or it is a leader at rest whose tree is large or met another one. -/
def Stopped (S : Snap n D k) (i : Fin k) : Prop :=
  S.role i = .lead → (S.reg i).mode = .idle ∧ ((S.reg i).ev = .big ∨ (S.reg i).ev = .meet)

/-! ## The obligations

Each one is about every synchronous run of `slRule`; its other hypotheses are written out. -/

/-- **Obligation 1** (round 0): the invariant `I(1)` holds after the first round. -/
def StartOk : Prop :=
  ∀ (n D k : ℕ) (R : Run n D k), Sync R → StageInv (snap R 1) 1

/-- **Obligation 2** (phase U), from `I(N)` at the start of the stage. -/
def UnifyOk : Prop :=
  ∀ (n D k : ℕ) (R : Run n D k), Sync R → ∀ s,
    StageInv (snap R (start s)) (2 ^ s) →
    Unified (snap R (start s)) (snap R (slotT s 0)) (2 ^ s)

/-- **Obligation 3** (phase G, COVER; L1): the tour takes at most `3m + 2` slots.  Hypotheses: the stage
began with `StageInv`, phase U ended as stated, an iteration begins at slot `j`, and there is time left. -/
def CoverOk : Prop :=
  ∀ (n D k : ℕ) (R : Run n D k), Sync R → ∀ s,
    StageInv (snap R (start s)) (2 ^ s) →
    Unified (snap R (start s)) (snap R (slotT s 0)) (2 ^ s) →
    ∀ j i m, IterAt (snap R (slotT s j)) (2 ^ s) j i m → j + (3 * m + 2) ≤ growSlots s →
      ∃ j' ≤ j + (3 * m + 2), ExpandAt (snap R (slotT s j')) (2 ^ s) i m

/-- The slots of an EXPAND tour from `m` nodes: at most `m + ⌈m/4⌉` nodes at the end, 15 slots for
each and 4 for each new one. -/
def expandCost (m : ℕ) : ℕ := 15 * (m + (m + 3) / 4) + 4 * ((m + 3) / 4) + 6

/-- **Obligation 4** (phase G, EXPAND; L2, L3): within `expandCost m` slots the leader settles for
good, or it is at the root after an event; after the event `quota` the tree has `⌈m/4⌉` more nodes.
Hypotheses as in `CoverOk`. -/
def ExpandOk : Prop :=
  ∀ (n D k : ℕ) (R : Run n D k), Sync R → ∀ s,
    StageInv (snap R (start s)) (2 ^ s) →
    Unified (snap R (start s)) (snap R (slotT s 0)) (2 ^ s) →
    ∀ j i m, ExpandAt (snap R (slotT s j)) (2 ^ s) i m → j + expandCost m ≤ growSlots s →
      (snap R (slotT s (growSlots s))).role i ≠ .lead ∨
      ∃ j' ≤ j + expandCost m, ∃ m' e, UncoverAt (snap R (slotT s j')) i m' e ∧
        m' ≤ m + (m + 3) / 4 ∧ (e = .quota → m + (m + 3) / 4 ≤ m')

/-- **Obligation 5** (phase G, UNCOVER): the tour takes at most `2m + 2` slots; after `quota` the next
iteration begins, else the robot has stopped at the end of the phase.  Hypotheses as in `CoverOk`. -/
def UncoverOk : Prop :=
  ∀ (n D k : ℕ) (R : Run n D k), Sync R → ∀ s,
    StageInv (snap R (start s)) (2 ^ s) →
    Unified (snap R (start s)) (snap R (slotT s 0)) (2 ^ s) →
    ∀ j i m e, UncoverAt (snap R (slotT s j)) i m e → j + (2 * m + 2) ≤ growSlots s →
      (e = .quota → ∃ j' ≤ j + (2 * m + 2), IterAt (snap R (slotT s j')) (2 ^ s) j' i m) ∧
      (e ≠ .quota → Stopped (snap R (slotT s (growSlots s))) i)

/-- **Obligation 6** (end of phase G): *if* every leader has stopped, the trees are as stated.
Hypotheses: the stage began with `StageInv`, phase U ended as stated, and the leaders stopped in time
(`grow_stopped`). -/
def GrowEndOk : Prop :=
  ∀ (n D k : ℕ) (R : Run n D k), Sync R → ∀ s,
    StageInv (snap R (start s)) (2 ^ s) →
    Unified (snap R (start s)) (snap R (slotT s 0)) (2 ^ s) →
    (∀ i, (snap R (slotT s 0)).role i = .lead → Stopped (snap R (slotT s (growSlots s))) i) →
    Grown (snap R (slotT s 0)) (snap R (slotT s (growSlots s))) (2 ^ s)

/-- **Obligation 7** (phase L; L5 (i), (iii)).  Hypotheses: phase G ended as stated, and every labelled
component has at least `N` robots (`grown_size`). -/
def LinkOk : Prop :=
  ∀ (n D k : ℕ) (R : Run n D k), Sync R → ∀ s,
    Grown (snap R (slotT s 0)) (snap R (slotT s (growSlots s))) (2 ^ s) →
    (∀ i, (snap R (slotT s (growSlots s))).role i ≠ .neu →
      2 ^ s ≤ ((snap R (slotT s (growSlots s))).team i).card) →
    Linked (snap R (slotT s (growSlots s))) (snap R (start (s + 1))) (2 ^ s)

/-- **Obligation 8** (registers): in every round the register of every robot, neutral ones included,
has at most `C log₂ (L + D) + C` bits, where `L ≥ k` bounds the labels. -/
def RegOk (C : ℕ) : Prop :=
  ∀ (n D k L : ℕ) (R : Run n D k), (∀ i, R.lab i < L) → k ≤ L → Sync R → ∀ t i,
    Nat.size (R.lt t i).reg ≤ C * Nat.log2 (L + D) + C

/-- The field form of `RegOk`: every register is the encoding of its fields, and every field is at
most `6000 (L + D) + 1000`, where `L ≥ k` bounds the labels. -/
def FieldsOk : Prop :=
  ∀ (n D k L : ℕ) (R : Run n D k), (∀ i, R.lab i < L) → k ≤ L → Sync R → ∀ t i,
    (R.lt t i).reg = encode (view (R.lt t i)) ∧
    ∀ x ∈ fields (view (R.lt t i)), x ≤ 6000 * (L + D) + 1000

/-- Bounded fields give a bounded register. -/
theorem regOk_of_fieldsOk (h : FieldsOk) : RegOk 1792 := by
  intro n D k L R hl hkL hs t i
  obtain ⟨h1, h2⟩ := h n D k L R hl hkL hs t i
  have h3 := size_encode_le _ _ h2
  rw [← h1] at h3
  have hB : Nat.size (6000 * (L + D) + 1000) ≤ Nat.log2 (L + D) + 14 := by
    rw [Nat.size_le]
    have h4 := @Nat.lt_log2_self (L + D)
    have h5 : 2 ^ (Nat.log2 (L + D) + 14) = 8192 * 2 ^ (Nat.log2 (L + D) + 1) := by
      rw [show Nat.log2 (L + D) + 14 = (Nat.log2 (L + D) + 1) + 13 by ring, pow_add]; ring
    omega
  omega

/-! ## L5 (i): kept links have no cycle -/

/-- **The label argument.**  Let `τ` send the label of a tree to the label of the tree behind its
door.  If the trees on a cycle all keep their links, there is a contradiction: the largest label of
the cycle has a smaller target and a smaller predecessor, so its tree drops its link. -/
theorem kept_links_acyclic (τ : ℕ → ℕ) (x m : ℕ) (hm : 0 < m) (hc : τ^[m] x = x)
    (hne : ∀ a, τ (τ^[a] x) ≠ τ^[a] x)
    (hkeep : ∀ a, ¬ (τ (τ^[a] x) < τ^[a] x ∧
      ∃ b, τ (τ^[b] x) = τ^[a] x ∧ τ^[b] x < τ^[a] x)) : False := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.range m) (fun a => τ^[a] x)
    ⟨0, Finset.mem_range.2 hm⟩
  have hi' := Finset.mem_range.1 hi
  have hmax' : ∀ b, b < m → τ^[b] x ≤ τ^[i] x := fun b hb => hmax b (Finset.mem_range.2 hb)
  have hs : ∀ a, τ (τ^[a] x) = τ^[a + 1] x := fun a => (Function.iterate_succ_apply' τ a x).symm
  apply hkeep i
  constructor
  · refine lt_of_le_of_ne ?_ (hne i)
    rw [hs]
    by_cases h : i + 1 < m
    · exact hmax' _ h
    · have h' : i + 1 = m := by omega
      rw [h', hc]
      exact hmax' 0 hm
  · obtain ⟨b, hb, hbi⟩ : ∃ b < m, τ (τ^[b] x) = τ^[i] x := by
      rcases Nat.eq_zero_or_pos i with h | h
      · refine ⟨m - 1, by omega, ?_⟩
        rw [hs, Nat.sub_add_cancel hm, h]
        exact hc
      · refine ⟨i - 1, by omega, ?_⟩
        rw [hs, Nat.sub_add_cancel h]
    exact ⟨b, hbi, lt_of_le_of_ne (hmax' b hb) fun h => hne b (hbi.trans h.symm)⟩

/-! ## L4: growth ends in time -/

theorem role_ne_of_eq {S : Snap n D k} {i : Fin k} {b : Reg} (h : S.reg i = b) :
    S.role i = b.role := congrArg Reg.role h

/-- A leader at the end of phase U is at the beginning of an iteration. -/
theorem iterAt_zero {S₀ S : Snap n D k} {N : ℕ} (h : Unified S₀ S N) {i : Fin k}
    (hi : S.role i = .lead) : IterAt S N 0 i (S.reg i).t := by
  have hne : S.role i ≠ .neu := by rw [hi]; decide
  have hA : ActiveAt S N i := by
    rcases h.comp i hne with ⟨-, h1⟩ | ⟨ld, h1, h2⟩
    · exact absurd hi (h1 i (Snap.Same.refl i))
    · rw [h2.only i h1.symm hi]; exact h2
  obtain ⟨hs, ht⟩ := h.count i hi
  refine ⟨hi, rfl, ?_, ?_, ?_, Or.inl ⟨?_, rfl⟩⟩
  · rw [ht]
    obtain ⟨r, h1, h2, -, -⟩ := hA.root
    exact Finset.card_pos.2 ⟨r, Finset.mem_filter.2 ⟨S.mem_team.2 h1, h2⟩⟩
  · rw [hs, ht]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, ?_⟩)
    intro he
    have h1 : i ∈ S.settled i := by rw [he]; exact S.mem_team.2 (Snap.Same.refl i)
    have h2 := (Finset.mem_filter.1 h1).2
    rw [hi] at h2
    exact absurd h2 (by decide)
  · rw [hs]; exact hA.small
  · rcases h.regs i with h1 | ⟨_, _, h1, -⟩ | ⟨_, h1⟩ | ⟨_, _, _, _, h1⟩
    · have := role_ne_of_eq h1; rw [hi] at this; exact absurd this (by simp [neuReg])
    · have := role_ne_of_eq h1; rw [hi] at this; exact absurd this (by simp [stlReg])
    · have := role_ne_of_eq h1; rw [hi] at this; exact absurd this (by simp [freeReg])
    · have := congrArg Reg.mode h1; simpa [leadReg] using this

/-- **L4.**  An iteration from `m` nodes costs at most `111 ⌈m/4⌉` slots and adds `⌈m/4⌉` nodes, or it
is the last one and costs at most `51 N`; so every leader stops within `273 N` slots. -/
theorem grow_stopped (hC : CoverOk) (hE : ExpandOk) (hV : UncoverOk) {R : Run n D k} (hs : Sync R)
    {s : ℕ} (hI : StageInv (snap R (start s)) (2 ^ s))
    (hU : Unified (snap R (start s)) (snap R (slotT s 0)) (2 ^ s)) (i : Fin k)
    (hi : (snap R (slotT s 0)).role i = .lead) :
    Stopped (snap R (slotT s (growSlots s))) i := by
  have main : ∀ d m j, 2 * 2 ^ s - m ≤ d → IterAt (snap R (slotT s j)) (2 ^ s) j i m →
      j + 111 * (2 * 2 ^ s - m) + 51 * 2 ^ s ≤ growSlots s →
      Stopped (snap R (slotT s (growSlots s))) i := by
    intro d
    induction d with
    | zero =>
      intro m j hd h _
      have h1 := h.lt
      have h2 := h.small
      omega
    | succ d ih =>
      intro m j hd h hj
      have h0 := h.pos
      have h1 := h.lt
      have h2 := h.small
      obtain ⟨j1, hj1, hx⟩ := hC n D k R hs s hI hU j i m h (by omega)
      rcases hE n D k R hs s hI hU j1 i m hx (by unfold expandCost; omega) with h3 | h3
      · exact fun h4 => absurd h4 h3
      · obtain ⟨j2, hj2, m', e, hu, hm', hq⟩ := h3
        unfold expandCost at hj2
        obtain ⟨h5, h6⟩ := hV n D k R hs s hI hU j2 i m' e hu (by omega)
        by_cases he : e = .quota
        · obtain ⟨j3, hj3, h7⟩ := h5 he
          have h8 := hq he
          have h9 := h7.lt
          have h10 := h7.small
          exact ih m' j3 (by omega) h7 (by omega)
        · exact h6 he
  have h0 := iterAt_zero hU hi
  have := h0.lt
  have := h0.small
  exact main _ _ 0 le_rfl h0 (by unfold growSlots; omega)

/-! ## L6: the size of components -/

/-- After phase U every labelled component has at least `N` robots, also one without an unsettled
robot (a small component of that kind was made neutral). -/
theorem unified_size {S₀ S : Snap n D k} {N : ℕ} (hI : StageInv S₀ N) (hU : Unified S₀ S N)
    (i : Fin k) (hi : S.role i ≠ .neu) : N ≤ (S.team i).card := by
  rcases hU.comp i hi with ⟨h, -⟩ | ⟨ld, hl, hA⟩
  · omega
  · have h1 := hI.size ld (hU.lead0 ld hA.lead)
    have h2 := (hU.same i ld hi).1 hl
    refine h1.trans (Finset.card_le_card fun j hj => ?_)
    exact S.mem_team.2 ((hU.same i j hi).2 (h2.trans (S₀.mem_team.1 hj)))

/-- After phase G too. -/
theorem grown_size {S₀ S : Snap n D k} {N : ℕ} (h0 : ∀ i, S₀.role i ≠ .neu → N ≤ (S₀.team i).card)
    (hG : Grown S₀ S N) (i : Fin k) (hi : S.role i ≠ .neu) : N ≤ (S.team i).card := by
  obtain ⟨j, hj, hs⟩ := hG.old i hi
  refine (h0 j hj).trans (Finset.card_le_card fun l hl => ?_)
  exact S.mem_team.2 (hs.trans (hG.mono _ _ (S₀.mem_team.1 hl)))

/-- **L5 (ii) and L6**: after phase L a component with an unsettled robot has at least `2N` robots.
If its tree met another one, it is joined to a second component: along its own link if it keeps it,
and else along the link of a tree with a smaller label, which is kept. -/
theorem stage_size {S₀ S₁ S : Snap n D k} {N : ℕ}
    (hN : ∀ i, S₁.role i ≠ .neu → N ≤ (S₁.team i).card) (hG : Grown S₀ S₁ N)
    (hL : Linked S₁ S N) (i : Fin k) (hi : S.role i = .free) : 2 * N ≤ (S.team i).card := by
  have hsub : ∀ a, S.Same i a → S₁.team a ⊆ S.team i := fun a ha l hl =>
    S.mem_team.2 (ha.trans (hL.mono _ _ (S₁.mem_team.1 hl)))
  have hi1 := hL.free0 i hi
  rcases hG.stopped i hi1 with h | ⟨ld, v, p, y, h1, hM⟩
  · exact h.trans (Finset.card_le_card (hsub i (Snap.Same.refl i)))
  · obtain ⟨z, hz, hz1, hz2⟩ : ∃ z, S₁.role z ≠ .neu ∧ ¬ S₁.Same i z ∧ S.Same i z := by
      by_cases hd : Drops S₁ N ld y
      · obtain ⟨-, w, v', p', z, hW, hz, hlt⟩ := hd
        have hk : ¬ Drops S₁ N w z := by
          intro h
          have h3 := h.1
          rw [hM.active.lab z hz] at h3
          omega
        refine ⟨w, by rw [hW.active.lead]; decide, fun h => hW.foreign ?_, ?_⟩
        · exact h.symm.trans (h1.trans hz)
        · exact (hL.mono _ _ (h1.trans hz)).trans (hL.keep w v' p' z hW hk).symm
      · refine ⟨y, by rw [hM.other]; decide, fun h => hM.foreign (h1.symm.trans h), ?_⟩
        exact (hL.mono _ _ h1).trans (hL.keep ld v p y hM hd)
    have hne : S₁.role i ≠ .neu := by rcases hi1 with h | h <;> rw [h] <;> decide
    have hdis : Disjoint (S₁.team i) (S₁.team z) := by
      rw [Finset.disjoint_left]
      intro l h2 h3
      exact hz1 ((S₁.mem_team.1 h2).trans (S₁.mem_team.1 h3).symm)
    have h4 := Finset.card_le_card
      (Finset.union_subset (hsub i (Snap.Same.refl i)) (hsub z hz2))
    rw [Finset.card_union_of_disjoint hdis] at h4
    have h5 := hN i hne
    have h6 := hN z hz
    omega

/-- **The stage step** `I(N) → I(2N)`, from obligations 2 to 7. -/
theorem stage_step (hU : UnifyOk) (hC : CoverOk) (hE : ExpandOk) (hV : UncoverOk) (hG : GrowEndOk)
    (hL : LinkOk) {R : Run n D k} (hs : Sync R) (s : ℕ)
    (hI : StageInv (snap R (start s)) (2 ^ s)) :
    StageInv (snap R (start (s + 1))) (2 ^ (s + 1)) := by
  have h1 := hU n D k R hs s hI
  have h2 := hG n D k R hs s hI h1 (grow_stopped hC hE hV hs hI h1)
  have h3 := grown_size (unified_size hI h1) h2
  have h4 := hL n D k R hs s h2 h3
  have h5 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
  rw [h5]
  exact ⟨h4.forest, h4.regs, fun i hi => stage_size h3 h2 h4 i hi⟩

/-! ## The end state is stable -/

theorem core_neutral (deg : ℕ) (rv : ℕ → ℕ) (o : Reg) (co : List Reg) (hf : o.fresh = false)
    (ho : o.role = .neu) (hco : ∀ b ∈ co, b.role = .neu) : core deg rv o co = (o, none) := by
  have h : co.find? (fun b => b.role == .lead && b.cmd == .take) = none := by
    rw [List.find?_eq_none]
    intro b hb
    simp [hco b hb]
  simp [core, neutralStep, hf, ho, h]

/-- If all robots are neutral, a round changes nothing. -/
theorem neutral_round {R : Run n D k} (hs : Sync R) (t : ℕ)
    (h : ∀ i, (view (R.lt t i)).fresh = false ∧ (view (R.lt t i)).role = .neu) (i : Fin k) :
    R.pos (t + 1) i = R.pos t i ∧ view (R.lt (t + 1) i) = view (R.lt t i) := by
  obtain ⟨hp, hl⟩ := R.hact t i (by rw [hs]; trivial)
  have hc := core_neutral (R.G.degree (R.pos t i)) (revN (R.G.rev (R.pos t i))) (view (R.lt t i))
    (views (coLights (R.pos t) (R.lt t) i)) (h i).1 (h i).2 (by
      intro b hb
      obtain ⟨m, hm, rfl⟩ := mem_views hb
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hm
      exact (h a).2)
  have hr : slRule D (R.G.degree (R.pos t i)) (R.G.rev (R.pos t i)) (R.lt t i)
      (coLights (R.pos t) (R.lt t) i) = (store (R.lt t i) (view (R.lt t i)), .stay) := by
    simp only [slRule, hc]
    rfl
  rw [hr] at hp hl
  refine ⟨hp, ?_⟩
  have hid := view_id (R.lt t i)
  clear hr hc h
  generalize view (R.lt t i) = a at hl hid ⊢
  dsimp only at hl
  rw [hl]
  exact view_store (R.lt t i) a hid

theorem neutral_forever {R : Run n D k} (hs : Sync R) (t : ℕ)
    (h : ∀ i, (view (R.lt t i)).fresh = false ∧ (view (R.lt t i)).role = .neu) (d : ℕ) :
    ∀ i, R.pos (t + d) i = R.pos t i ∧ view (R.lt (t + d) i) = view (R.lt t i) := by
  induction d with
  | zero => exact fun i => ⟨rfl, rfl⟩
  | succ d ih =>
    intro i
    have h1 := neutral_round hs (t + d) (fun j => by rw [(ih j).2]; exact h j) i
    exact ⟨h1.1.trans (ih i).1, h1.2.trans (ih i).2⟩

/-! ## L7: the assembly -/

/-- **Dispersion from the obligations, for all labels**: the robots of a synchronous run are on
distinct nodes and stay there from some round `≤ 6752 k + 6752` on.  No bound on the labels. -/
theorem disperse_of_obligations (h0 : StartOk) (hU : UnifyOk) (hC : CoverOk)
    (hE : ExpandOk) (hV : UncoverOk) (hG : GrowEndOk) (hL : LinkOk)
    (n D k : ℕ) (R : Run n D k) (hs : Sync R) :
    ∃ r ≤ 6752 * k + 6752, (∀ i j, i ≠ j → R.pos r i ≠ R.pos r j) ∧
      ∀ t, r ≤ t → ∀ i, R.pos t i = R.pos r i := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    exact ⟨0, Nat.zero_le _, fun i => i.elim0, fun _ _ i => i.elim0⟩
  · have inv : ∀ s, StageInv (snap R (start s)) (2 ^ s) := by
      intro s
      induction s with
      | zero => exact h0 n D k R hs
      | succ s ih => exact stage_step hU hC hE hV hG hL hs s ih
    obtain ⟨s, hs1, hs2⟩ : ∃ s, k < 2 ^ s ∧ 2 ^ s ≤ 2 * k := by
      refine ⟨Nat.log2 k + 1, Nat.lt_log2_self, ?_⟩
      have := Nat.log2_self_le (Nat.pos_iff_ne_zero.1 hk)
      rw [pow_succ]
      omega
    have hUs := hU n D k R hs s (inv s)
    have hneu : ∀ i, (snap R (slotT s 0)).role i = .neu := by
      intro i
      by_contra hi
      have h1 := unified_size (inv s) hUs i hi
      have h2 := Finset.card_le_univ ((snap R (slotT s 0)).team i)
      rw [Fintype.card_fin] at h2
      omega
    have hst : ∀ i, (view (R.lt (slotT s 0) i)).fresh = false ∧
        (view (R.lt (slotT s 0) i)).role = .neu := by
      intro i
      refine ⟨?_, hneu i⟩
      rcases hUs.regs i with h1 | ⟨_, _, h1, -⟩ | ⟨_, h1⟩ | ⟨_, _, _, _, h1⟩ <;>
        exact congrArg Reg.fresh h1
    refine ⟨slotT s 0, ?_, ?_, ?_⟩
    · have h1 := start_eq s
      have h2 : s < 2 ^ s := Nat.lt_two_pow_self
      have h3 := Nat.zero_le k
      have h4 := Nat.zero_le 6752
      simp only [slotT, G0]
      omega
    · intro i j hij
      exact hUs.forest.apart i j hij (Or.inr (hneu i)) (Or.inr (hneu j))
    · intro t ht i
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
      exact (neutral_forever hs _ hst d i).1

/-- **The certificate from the obligations**, for the concrete rule `slRule`: with constant
`max C 6752`, i.e. registers of at most `(max C 6752) * Nat.log2 (k + D) + max C 6752` bits and
dispersion within `(max C 6752) * k + max C 6752` rounds. -/
theorem cert_of_obligations {C : ℕ} (hR : RegOk C) (h0 : StartOk) (hU : UnifyOk) (hC : CoverOk)
    (hE : ExpandOk) (hV : UncoverOk) (hG : GrowEndOk) (hL : LinkOk) :
    SyncLinearCert 1 slRule slInit (max C 6752) := by
  intro n D k R hs
  constructor
  · intro t i
    refine (hR n D k k R.toWRun R.hlabk le_rfl hs t i).trans ?_
    have := Nat.mul_le_mul_right (Nat.log2 (k + D)) (le_max_left C 6752)
    have := le_max_left C 6752
    omega
  · obtain ⟨r, hr, h⟩ := disperse_of_obligations h0 hU hC hE hV hG hL n D k R.toWRun hs
    refine ⟨r, hr.trans ?_, h⟩
    have := Nat.mul_le_mul_right k (le_max_right C 6752)
    have := le_max_right C 6752
    omega

/-- **The statement of hub task 1181** (`LinearTimeRun.exists_syncLinearCert`), CONDITIONAL on the
eight obligations. -/
theorem exists_syncLinearCert_of_obligations (hR : ∃ C, RegOk C) (h0 : StartOk) (hU : UnifyOk)
    (hC : CoverOk) (hE : ExpandOk) (hV : UncoverOk) (hG : GrowEndOk) (hL : LinkOk) :
    ∃ (ds : ℕ) (_ : 1 ≤ ds) (rule : ARule ds) (init : ∀ D, AMem ds D) (C : ℕ),
      SyncLinearCert ds rule init C := by
  obtain ⟨C, hR⟩ := hR
  exact ⟨1, le_rfl, slRule, slInit, _, cert_of_obligations hR h0 hU hC hE hV hG hL⟩

end MobilityMatters.Survey.Dispersion.SyncLinearDesign
