module

public import MobilityMatters.Survey.Dispersion.Models.TreeRooted
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts

@[expose] public section

/-!
# Rooted trees, `k = n`: the program of Rooted-Tree-LogN and its memory (subtask of hub task 514)

# Rooted trees, `k = n`: the program of Rooted-Tree-LogN and its memory (subtask of hub task 514)

[Augustine2018Tradeoffs] (arXiv full version) Thm 6 p. 12, Algorithm Rooted-Tree-LogN (Alg. 5-7,
pp. 11-13; proof pp. 13-14), written as one index-free program of the graph-agent engine
(`GraphUniformProgram`), `logNProgram`, for `model_tree_rooted`.  All variables of a robot are kept
in its register (`Rec`, coded by nested `Nat.pair`); the state, the data and the port register
(`mem.entry`, always `none`) are trivial.  Every stored value is capped at `3 K + 3`, `K` the team
size counted in the first round, so the register is bounded by construction.

**The rule** (`step`), synchronous rounds; stage `s = 1, 2, …` has the rounds `ρ = 0, …, 2 s + 1`.

* Round 0 (`st = 0`): all robots are at the root; each counts the team (`K`); the smallest label
  settles at the root (`dep = 0`, `need = deg`), the others wait at the root (`st = 1`).
* `need` of a settled robot at the node `v` of depth `j` is the number of nodes of depth `s` in the
  subtree of `v`; a settled robot with `need = 0` never moves or changes again (frozen).
* **Down phase** (`ρ = 0, …, s`): a group of exactly `need v` unsettled robots is at `v` (depth `j`)
  in round `ρ = j` (at the root: all waiting robots).  The settled children of `v` with `need > 0`
  came up to `v` for that round (they move up in round `j - 1` of the stage, depth-1 children in
  the last round of the previous stage) and show their port at `v` (`pap`) and their `need`; the
  group robots, ranked by label, take the ports so that each child `c` receives `need c` of them
  (children ordered by `pap`, `groupPort`); at the frontier (`j = s - 1`) one robot per port other
  than the parent port.  The children go back down with them.  A robot reaching an empty node of
  depth `s` in round `ρ = s` settles there (`pp` = arrival port, `pap` = the port it left by).
* **Up phase** (convergecast): the settled robot of depth `j` computes its new `need` in round
  `ρ = 2 s - j` from the children that came up (or `deg - 1` when it settles, `j = s`), moves up
  if it is positive, and comes back in the next round; the root computes it in round `2 s`.

Deviations from the source's text (any program meeting the bounds proves the row): the counter of
fully dispersed ports (p. 11; Alg. 5 l. 6 writes an array, a conference remnant noted by audit
#217) is replaced by the count `need` (a subtree is fully dispersed when its `need` is `0`); the
unassigned robots wait at the root; a stage has `2 s + 2` rounds.  The run disperses by round
`d² + 3 d + 1`, `d` the height (subtask `Abstract.lean`); a scratch simulation on 26 random port
trees (`n ≤ 55`, labels permuted) dispersed and froze by that round in every case.

**This file's obligations** (memory): `logN_regBounded` and `logN_bits_le` (`O(log k)` bits,
without the identifier charge of `composeTCounted`).

| source | Lean name | status |
|---|---|---|
| [Augustine2018Tradeoffs] p. 13-14, memory `O(log n)` per robot | `logN_bits_le`, `logN_regBounded` | PROVED |

How the bound arises (structural, no correctness of the run needed): along every run, a robot
that follows `step` holds a record with `K ≤ max 1 team + 1` (`K` is `card O + 1`, and the
collapsed view shows at most `max 1 team` lights), `st ≤ 3` and every other field `≤ 3 K + 3`
(`RecInv`, `recInv_step`, `recInv_run`; the frozen branch keeps the record, every write goes
through `cap K`).  Seven nested `Nat.pair` of values below `2 ^ L`, `L = log₂ (max 1 team) + 5`,
give a code below `2 ^ (128 L)` (`enc_lt`, `size_le_of_recInv`), so the register has at most
`128 (log₂ team + 5)` bits.  The state and the data are trivial and the port register is always
`none` (`entry_run`; no faults, so every robot follows `step`), hence one used memory value and
`0` control bits under the knowledge `none`: `bits ≤ 640 log₂ team + 640`.  The bound reads the
team `k` (here `k = n`); it contains no identifier charge.
-/

namespace MobilityMatters.Survey.Dispersion.TreeRootedLogN

open MobilityMatters.Formalization
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models

/-- The variables of a robot, kept in its register. `st`: `0` fresh (before the first round),
`1` waiting at the root, `2` settled, `3` travelling. `K`: the team size, counted in the first
round. `s`, `ρ`: the stage and the round within the stage. `dep`: the depth of the robot's node
(settled). `pp`: the port of the robot's node towards its parent (settled; for a travelling robot,
the port it will arrive by). `pap`: the port of the parent towards the robot's node (settled; for
a travelling robot, the port it left by). `need`: the number of nodes at depth `s` in the subtree
of the robot's node (settled). -/
structure Rec where
  st : ℕ
  K : ℕ
  s : ℕ
  ρ : ℕ
  dep : ℕ
  pp : ℕ
  pap : ℕ
  need : ℕ
  deriving DecidableEq, Repr

/-- The code of a record in the register (nested `Nat.pair`). -/
def Rec.enc (r : Rec) : ℕ :=
  Nat.pair r.st (Nat.pair r.K (Nat.pair r.s (Nat.pair r.ρ
    (Nat.pair r.dep (Nat.pair r.pp (Nat.pair r.pap r.need))))))

/-- The record of a register (`Rec.dec (Rec.enc r) = r`; the register `0` is the fresh record). -/
def Rec.dec (n : ℕ) : Rec :=
  let a := n.unpair
  let b := a.2.unpair
  let c := b.2.unpair
  let d := c.2.unpair
  let e := d.2.unpair
  let f := e.2.unpair
  let g := f.2.unpair
  ⟨a.1, b.1, c.1, d.1, e.1, f.1, g.1, g.2⟩

/-- Every stored value is capped at `3 K + 3` (never reached on the instances with `k = n`;
it bounds the register by construction). -/
def cap (K x : ℕ) : ℕ := min x (3 * K + 3)

/-- The value of a label (labels are `some ℓ` under unique identifiers). -/
def lab (o : Option ℕ) : ℕ := o.getD 0

/-- The counters of the next round: stage `s` has the rounds `ρ = 0, …, 2 s + 1`. -/
def advance (R : Rec) : Rec :=
  if R.ρ = 2 * R.s + 1 then { R with s := cap R.K (R.s + 1), ρ := 0 }
  else { R with ρ := cap R.K (R.ρ + 1) }

/-- **The port a group robot of rank `i` takes** at a node of depth `ρ` in stage `s`, from the
records `O` of the co-located robots: at the frontier (`ρ + 1 = s`) the `i`-th port of the node
other than the host's parent port; otherwise the port `pap` of the child `c` (a settled robot of
depth `ρ + 1` that came up) with `S c ≤ i < S c + need c`, `S c` the needs of the children of
smaller port. `none`: stay. -/
def groupPort (deg s ρ i : ℕ) (O : Multiset (ℕ × Rec)) : Option ℕ :=
  if ρ + 1 = s then
    let hpp := ((O.filter (fun o => o.2.st = 2 ∧ o.2.dep = ρ)).map (fun o => o.2.pp)).sum
    let q := if 1 ≤ ρ ∧ hpp ≤ i then i + 1 else i
    if q < deg then some q else none
  else
    let ch := O.filter (fun o => o.2.st = 2 ∧ o.2.dep = ρ + 1)
    let tg := ch.filter (fun c =>
      ((ch.filter (fun c' => c'.2.pap < c.2.pap)).map (fun c' => c'.2.need)).sum ≤ i ∧
        i < ((ch.filter (fun c' => c'.2.pap < c.2.pap)).map (fun c' => c'.2.need)).sum + c.2.need)
    if Multiset.card tg = 0 then none else some ((tg.map (fun c => c.2.pap)).sum)

/-- **One round of a robot** (Rooted-Tree-LogN, [Augustine2018Tradeoffs] Alg. 5-7, with the
counter of p. 11): from the degree `deg` of its node, the arrival ports `arr`, its label `me`,
its record `R` and the labels and records `O` of the co-located robots, its new record and the
port it leaves by (`none`: it stays). -/
def step (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ) (R : Rec) (O : Multiset (ℕ × Rec)) :
    Rec × Option ℕ :=
  if R.st = 0 then
    -- the first round: count the team; the smallest label settles at the root
    if ∀ o ∈ O, me < o.1 then
      (⟨2, Multiset.card O + 1, 1, 0, 0, 0, 0, cap (Multiset.card O + 1) deg⟩, none)
    else (⟨1, Multiset.card O + 1, 1, 0, 0, 0, 0, 0⟩, none)
  else if R.st = 2 ∧ R.need = 0 then (R, none)
  else
    let R1 := advance R
    if R.st = 2 then
      let j := R.dep
      if 2 ≤ j ∧ R.ρ + 2 = j then (R1, some R.pp)
      else if 1 ≤ j ∧ R.ρ + 1 = j then (R1, some R.pap)
      else if R.ρ + j = 2 * R.s then
        let nd := cap R.K (((O.filter (fun o => o.2.st = 2 ∧ o.2.dep = j + 1)).map
          (fun o => o.2.need)).sum)
        ({ R1 with need := nd }, if 1 ≤ j ∧ 0 < nd then some R.pp else none)
      else if 1 ≤ j ∧ R.ρ + j = 2 * R.s + 1 then (R1, some R.pap)
      else if j = 1 ∧ R.ρ = 2 * R.s + 1 then (R1, some R.pp)
      else (R1, none)
    else if R.st = 3 ∧ R.ρ = R.s then
      let nd := cap R.K (deg - 1)
      ({ R1 with st := 2, dep := R.s, need := nd }, if 0 < nd then some R.pp else none)
    else if (R.st = 3 ∧ R.ρ < R.s) ∨ (R.st = 1 ∧ R.ρ = 0) then
      let i := Multiset.card (O.filter (fun o => (o.2.st = 1 ∨ o.2.st = 3) ∧ o.1 < me))
      match groupPort deg R.s R.ρ i O with
      | some q => ({ R1 with st := 3, pp := cap R.K (arr q), pap := cap R.K q }, some q)
      | none => ({ R1 with st := 1 }, none)
    else (R1, none)

/-- **The program**: one state, one data value, an empty port register; the record in the
register. -/
def logNProgram : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, (0 : ℕ)⟩
  compute := fun D s v =>
    let out := step v.degree (fun q => if h : q < D then (v.arrival ⟨q, h⟩).val else 0)
      (lab v.own.label) (Rec.dec v.own.reg)
      (v.others.map (fun m => (lab m.label, Rec.dec m.reg)))
    (s, ⟨⟨none, 0⟩, v.own.label, out.1.enc⟩,
      match out.2 with
      | some q => if h : q < D then .leave ⟨q, h⟩ else .stay
      | none => .stay)
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The uniform algorithm of `model_tree_rooted` (communication local: no silence guard). -/
def logNAlg : (partsOf axes_tree_rooted familyGoal).UniformAlgo :=
  ⟨logNProgram, fun hc => absurd hc (by decide)⟩

/-- The register code is decoded back. -/
theorem Rec.dec_enc (r : Rec) : Rec.dec r.enc = r := by
  cases r; simp [Rec.dec, Rec.enc, Nat.unpair_pair]

/-- The register `0` (the initial light) is the fresh record. -/
theorem Rec.dec_zero : Rec.dec 0 = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  simp [Rec.dec, Nat.unpair_zero]


/-! ### The register invariant (helpers of `logN_regBounded`, `logN_bits_le`) -/

/-- The invariant of a register record, for a team of at most `A` co-located others: `K ≤ A + 1`,
`st ≤ 3`, and every other field at most `3 K + 3`. -/
def RecInv (A : ℕ) (r : Rec) : Prop :=
  r.K ≤ A + 1 ∧ r.st ≤ 3 ∧ r.s ≤ 3 * r.K + 3 ∧ r.ρ ≤ 3 * r.K + 3 ∧ r.dep ≤ 3 * r.K + 3 ∧
    r.pp ≤ 3 * r.K + 3 ∧ r.pap ≤ 3 * r.K + 3 ∧ r.need ≤ 3 * r.K + 3

/-- Every capped value `cap K x` is at most `3 K + 3`; used in `advance_counters` and `recInv_step`. -/
theorem cap_le (K x : ℕ) : cap K x ≤ 3 * K + 3 := min_le_right _ _

/-- The fresh record (the register `0`, see `Rec.dec_zero`) satisfies `RecInv A` for every `A`; the base case of `recInv_run`. -/
theorem recInv_zero (A : ℕ) : RecInv A ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  simp [RecInv]

/-- `advance` changes only the counters `s` and `ρ`: the fields `st`, `K`, `dep`, `pp`, `pap` and `need` are unchanged. Used in `recInv_advance` and `recInv_step`. -/
theorem advance_fields (R : Rec) : (advance R).st = R.st ∧ (advance R).K = R.K ∧
    (advance R).dep = R.dep ∧ (advance R).pp = R.pp ∧ (advance R).pap = R.pap ∧
    (advance R).need = R.need := by
  unfold advance; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- If the counters `s` and `ρ` of `R` are at most `3 K + 3`, so are those of `advance R` (the new value goes through `cap`). Used in `recInv_advance`. -/
theorem advance_counters (R : Rec) (hs : R.s ≤ 3 * R.K + 3) (_hρ : R.ρ ≤ 3 * R.K + 3) :
    (advance R).s ≤ 3 * R.K + 3 ∧ (advance R).ρ ≤ 3 * R.K + 3 := by
  unfold advance
  split_ifs
  · exact ⟨cap_le _ _, by simp⟩
  · exact ⟨hs, cap_le _ _⟩

/-- `advance` preserves `RecInv A`, by `advance_fields` and `advance_counters`. Used in `recInv_step`. -/
theorem recInv_advance {A : ℕ} {R : Rec} (h : RecInv A R) : RecInv A (advance R) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := advance_fields R
  obtain ⟨c1, c2⟩ := advance_counters R h3 h4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [a1, a2, a3, a4, a5, a6] <;> assumption

/-- **`step` keeps the invariant** whenever at most `A` robots are co-located. -/
theorem recInv_step {A : ℕ} (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ) {R : Rec} {O : Multiset (ℕ × Rec)}
    (hO : Multiset.card O ≤ A) (hR : RecInv A R) : RecInv A (step deg arr me R O).1 := by
  have hA := recInv_advance hR
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hR
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := advance_fields R
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hA
  simp only [a1, a2, a3, a4, a5, a6] at b1 b2 b3 b4 b5 b6 b7 b8
  dsimp only [step]
  split_ifs
  any_goals split
  all_goals first
    | exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    | exact ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩
    | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;>
        (try simp only [a1, a2, a3, a4, a5, a6]) <;>
        first | omega | exact cap_le _ _)

/-- The register code is a bijection: every register is the code of its record. -/
theorem Rec.enc_dec (n : ℕ) : (Rec.dec n).enc = n := by
  simp [Rec.dec, Rec.enc, Nat.pair_unpair]

/-- `filterMap` does not increase the cardinality of a multiset. Used in `dec_reg_active` to bound the number of co-located records. -/
theorem card_filterMap_le' {α β : Type*} (f : α → Option β) (s : Multiset α) :
    Multiset.card (s.filterMap f) ≤ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    cases h : f a
    · rw [Multiset.filterMap_cons_none _ _ h]; simp; omega
    · rw [Multiset.filterMap_cons_some _ _ _ h]; simp; omega

/-- The register a robot writes in a round: the code of the record of `step`. -/
theorem compute_reg (k D : ℕ) (s : Fin (logNProgram.runProgram k).states)
    (v : AgentSnap (Fin (logNProgram.runProgram k).agents) ((logNProgram.runProgram k).Mem D)
      (Fin D) ℕ ℕ) :
    (((logNProgram.runProgram k).compute D s v).2.1.reg : ℕ) =
      (step (collapseView v).degree
        (fun q => if h : q < D then ((collapseView v).arrival ⟨q, h⟩).val else 0)
        (lab (collapseView v).own.label) (Rec.dec ((collapseView v).own.reg : ℕ))
        ((collapseView v).others.map (fun m => (lab m.label, Rec.dec (m.reg : ℕ))))).1.enc := by
  dsimp only [GraphUniformProgram.runProgram, logNProgram]

/-- **One active round** of a robot that follows the program: its new record is `step` of its
record, with at most `max 1 team` co-located records. -/
theorem dec_reg_active {w : GraphAgentInstance}
    {e : Common.RelaxedExecution (graphAgentSystem w (logNProgram.runProgram w.team))
      ((logNProgram.runProgram w.team).toAlgorithm w)} {t : ℕ}
    {i : Fin (logNProgram.runProgram w.team).agents} (hf : e.FollowsStep t i)
    (hi : i ∈ e.sched t) :
    ∃ (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ) (O : Multiset (ℕ × Rec)),
      Multiset.card O ≤ max 1 w.team ∧
      Rec.dec ((e.conf (t + 1) i).1.2.reg : ℕ) =
        (step deg arr me (Rec.dec ((e.conf t i).1.2.reg : ℕ)) O).1 := by
  rw [hf]
  simp only [Common.step, hi, ite_true]
  let v := (graphAgentSystem w (logNProgram.runProgram w.team)).look (e.adv t)
    (fun j => (e.conf t j).1) i
  refine ⟨(collapseView v).degree,
    (fun q => if h : q < w.D then ((collapseView v).arrival ⟨q, h⟩).val else 0),
    lab (collapseView v).own.label,
    (collapseView v).others.map (fun m => (lab m.label, Rec.dec m.reg)), ?_, ?_⟩
  · rw [Multiset.card_map]
    show Multiset.card ((Finset.univ.val.map v.others).filterMap id) ≤ _
    refine (card_filterMap_le' _ _).trans ?_
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
    exact le_refl _
  · have hown : (collapseView v).own = (e.conf t i).1.2 := rfl
    calc Rec.dec ((((logNProgram.runProgram w.team).toAlgorithm w).compute (e.conf t i).2 v).2.1.reg
          : ℕ)
        = Rec.dec (((logNProgram.runProgram w.team).compute w.D (e.conf t i).2 v).2.1.reg : ℕ) := by
          dsimp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed]
      _ = _ := by
          refine (congrArg Rec.dec (compute_reg w.team w.D (e.conf t i).2 v)).trans ?_
          rw [Rec.dec_enc, hown]

/-- **The invariant along a run**: a robot that followed the program up to round `t` holds a
register whose record satisfies `RecInv (max 1 team)`. -/
theorem recInv_run {w : GraphAgentInstance}
    {e : Common.RelaxedExecution (graphAgentSystem w (logNProgram.runProgram w.team))
      ((logNProgram.runProgram w.team).toAlgorithm w)}
    {h : (logNProgram.runProgram w.team).agents = w.team}
    (h0 : e.conf 0 = (partsOf axes_tree_rooted familyGoal).initialConf w
      (logNProgram.runProgram w.team) h)
    (i : Fin (logNProgram.runProgram w.team).agents) :
    ∀ t, (∀ s < t, e.FollowsStep s i) →
      RecInv (max 1 w.team) (Rec.dec ((e.conf t i).1.2.reg : ℕ)) := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [h0]
    show RecInv _ (Rec.dec 0)
    rw [Rec.dec_zero]
    exact recInv_zero _
  | succ t ih =>
    intro hf
    have hR := ih (fun s hs => hf s (by omega))
    by_cases hi : i ∈ e.sched t
    · obtain ⟨deg, arr, me, O, hO, heq⟩ := dec_reg_active (hf t (by omega)) hi
      rw [heq]
      exact recInv_step deg arr me hO hR
    · rw [Common.RelaxedExecution.inactive_unchanged (hf t (by omega)) hi]
      exact hR

/-- The port register of a robot that followed the program is always empty. -/
theorem entry_run {w : GraphAgentInstance}
    {e : Common.RelaxedExecution (graphAgentSystem w (logNProgram.runProgram w.team))
      ((logNProgram.runProgram w.team).toAlgorithm w)}
    {h : (logNProgram.runProgram w.team).agents = w.team}
    (h0 : e.conf 0 = (partsOf axes_tree_rooted familyGoal).initialConf w
      (logNProgram.runProgram w.team) h)
    (i : Fin (logNProgram.runProgram w.team).agents) :
    ∀ t, (∀ s < t, e.FollowsStep s i) → (e.conf t i).1.2.mem.entry = none := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [h0]
    rfl
  | succ t ih =>
    intro hf
    by_cases hi : i ∈ e.sched t
    · rw [hf t (by omega)]
      simp only [Common.step, hi, ite_true]
      rfl
    · rw [Common.RelaxedExecution.inactive_unchanged (hf t (by omega)) hi]
      exact ih (fun s hs => hf s (by omega))

/-- If `a` and `b` are both below `2 ^ L`, then `Nat.pair a b < 2 ^ (2 * L)`. Used in `enc_lt`. -/
theorem pair_lt_two_pow {a b L : ℕ} (ha : a < 2 ^ L) (hb : b < 2 ^ L) :
    Nat.pair a b < 2 ^ (2 * L) := by
  refine (Nat.pair_lt_max_add_one_sq a b).trans_le ?_
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (by omega) 2

/-- A bound `a < 2 ^ L` weakens to `a < 2 ^ M` when `L ≤ M`. Used in `enc_lt`. -/
theorem lt_two_pow_mono {a L M : ℕ} (ha : a < 2 ^ L) (h : L ≤ M) : a < 2 ^ M :=
  ha.trans_le (Nat.pow_le_pow_right (by norm_num) h)

/-- **A record with all fields below `2 ^ L` has a code below `2 ^ (128 L)`.** -/
theorem enc_lt {r : Rec} {L : ℕ} (h1 : r.st < 2 ^ L) (h2 : r.K < 2 ^ L) (h3 : r.s < 2 ^ L)
    (h4 : r.ρ < 2 ^ L) (h5 : r.dep < 2 ^ L) (h6 : r.pp < 2 ^ L) (h7 : r.pap < 2 ^ L)
    (h8 : r.need < 2 ^ L) : r.enc < 2 ^ (128 * L) := by
  unfold Rec.enc
  have x1 := pair_lt_two_pow h7 h8
  have x2 := pair_lt_two_pow (lt_two_pow_mono h6 (by omega : L ≤ 2 * L)) x1
  have x3 := pair_lt_two_pow (lt_two_pow_mono h5 (by omega : L ≤ 2 * (2 * L))) x2
  have x4 := pair_lt_two_pow (lt_two_pow_mono h4 (by omega : L ≤ 2 * (2 * (2 * L)))) x3
  have x5 := pair_lt_two_pow (lt_two_pow_mono h3 (by omega : L ≤ 2 * (2 * (2 * (2 * L))))) x4
  have x6 := pair_lt_two_pow
    (lt_two_pow_mono h2 (by omega : L ≤ 2 * (2 * (2 * (2 * (2 * L)))))) x5
  have x7 := pair_lt_two_pow
    (lt_two_pow_mono h1 (by omega : L ≤ 2 * (2 * (2 * (2 * (2 * (2 * L))))))) x6
  exact lt_two_pow_mono x7 (by omega)

/-- `Nat.log2 (max 1 k) = Nat.log2 k`. -/
theorem log2_max_one (k : ℕ) : Nat.log2 (max 1 k) = Nat.log2 k := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp [Nat.log2_eq_log_two]
  · rw [max_eq_right hk]

/-- **A register satisfying the invariant has at most `128 (log₂ A + 5)` bits.** -/
theorem size_le_of_recInv {A n : ℕ} (hA : 1 ≤ A) (h : RecInv A (Rec.dec n)) :
    Nat.size n ≤ 128 * (Nat.log2 A + 5) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  set l := Nat.log2 A
  have hl : A < 2 ^ (l + 1) := by
    rw [show l = Nat.log 2 A from Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by norm_num) A
  have hp : 2 ^ (l + 5) = 16 * 2 ^ (l + 1) := by
    rw [show l + 5 = (l + 1) + 4 by omega, pow_add]; norm_num [mul_comm]
  have hB : 3 * A + 6 < 2 ^ (l + 5) := by omega
  rw [Nat.size_le, ← Rec.enc_dec n]
  exact enc_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)

/-- Every register in `usedRegs` has at most `128 (log₂ team + 5)` bits. -/
theorem usedReg_size_le (w : GraphAgentInstance) {r : (logNProgram.runProgram w.team).Reg}
    (hr : r ∈ (partsOf axes_tree_rooted familyGoal).usedRegs axes_tree_rooted w
      (logNProgram.runProgram w.team)) :
    (logNProgram.runProgram w.team).regBits r ≤ 128 * (Nat.log2 w.team + 5) := by
  obtain ⟨h, e, t, i, -, h0, -, hf, -, rfl⟩ := hr
  have hinv := recInv_run h0 i t hf
  show Nat.size ((e.conf t i).1.2.reg : ℕ) ≤ _
  rw [← log2_max_one]
  exact size_le_of_recInv (Nat.le_max_left _ _) hinv

/-- **The registers are bounded** on every admitted instance (all stored values are capped at
`3 K + 3`, and `K`, counted in the first round, is at most the team). -/
theorem logN_regBounded (w : GraphAgentInstance) :
    (partsOf axes_tree_rooted familyGoal).RegBoundedOn axes_tree_rooted w
      (logNProgram.runProgram w.team) := by
  refine ⟨128 * (Nat.log2 w.team + 5), ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  exact usedReg_size_le w hr

/-- **The memory is `O(log k)` bits** (without the identifier charge of `composeTCounted`),
on every instance. -/
theorem logN_bits_le : ∃ C : ℕ, ∀ w : GraphAgentInstance,
    (composeU axes_tree_rooted familyGoal false (partsOf axes_tree_rooted familyGoal)).bits
      logNAlg w ≤ C * Nat.log2 w.team + C := by
  refine ⟨640, fun w => ?_⟩
  change (partsOf axes_tree_rooted familyGoal).instanceBits axes_tree_rooted w
    (logNProgram.runProgram w.team) ≤ _
  unfold Parts.instanceBits
  have hreg : (partsOf axes_tree_rooted familyGoal).registerBits axes_tree_rooted w
      (logNProgram.runProgram w.team) ≤ 128 * (Nat.log2 w.team + 5) := by
    unfold Parts.registerBits
    apply csSup_le'
    rintro _ ⟨r, hr, rfl⟩
    exact usedReg_size_le w hr
  have hcard : ((partsOf axes_tree_rooted familyGoal).usedMemory axes_tree_rooted w
      (logNProgram.runProgram w.team)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    have key : ∀ x ∈ (partsOf axes_tree_rooted familyGoal).usedMemory axes_tree_rooted w
        (logNProgram.runProgram w.team), x.2.2 = none := by
      intro x hx
      simp only [Parts.usedMemory, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨h, e, t, i, -, h0, hok, -, hx⟩ := hx
      have hnf : Common.NoFaults e := execOk_noFaults (axes := axes_tree_rooted) rfl hok
      rw [← hx]
      exact entry_run h0 i t (fun s _ => hnf s i)
    intro a ha b hb
    have h1 : a.1.val < 1 := a.1.isLt
    have h2 : b.1.val < 1 := b.1.isLt
    have h3 : a.2.1.val < 1 := a.2.1.isLt
    have h4 : b.2.1.val < 1 := b.2.1.isLt
    exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega))
      ((key a ha).trans (key b hb).symm))
  have hctl : (partsOf axes_tree_rooted familyGoal).knowledge.control
      (programBits (logNProgram.runProgram w.team))
      ((partsOf axes_tree_rooted familyGoal).usedMemory axes_tree_rooted w
        (logNProgram.runProgram w.team)).card = 0 := by
    show Nat.clog 2 _ = 0
    exact Nat.le_zero.mp ((Nat.clog_mono_right 2 hcard).trans (by simp))
  rw [hctl]
  omega

end MobilityMatters.Survey.Dispersion.TreeRootedLogN
