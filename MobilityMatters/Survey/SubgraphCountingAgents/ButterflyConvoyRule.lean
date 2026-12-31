module

public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyDiscovery
public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Combinatorics.Colex

@[expose] public section

/-!
# The convoy rule and the Euler tour of the side tree (hub task #2427 split)

The protocol behind `ButterflyConvoy.exists_bcounting` ([Chand2025Butterfly] §4 Phase 2, replaced by
an Euler-tour convoy). One rule `convoyRule : TRule 1`; the register holds a state `CS` (`enc`/`dec`,
nested `Nat.pair`); a fresh light (no entry port) holds the input code
`codeF = Nat.pair (sideCode (par i) (side i)) (nbrCode (neighbourLabels ..))`.

* Rounds `0..4` (stages `0..4`): odd-side agents visit their parent (round `0`) and return
  (round `1`); the even parents record the arrival ports `back` of the co-located visitors as the
  mask `∑ 2^c`; then even non-root agents do the same (rounds `2, 3`); round `4` resets the
  counters. At round `5` every agent is home with `startS` (mask = `∑ c ∈ childPorts, 2^c`); the
  root agent (`par = none`) is the walker (role `2`), the others residents (role `0`).
* Gather (stage `5`): the walker alternates a think round (it reads the mask and parent port of
  the provider, the resident at home, or its own at the root, and stores the pending move
  `pendCode (tourMove ..)`) and a move round (walker and members follow the pending move). A
  resident records `first := cnt + 1` at the walker's first think at its node and joins (role `1`)
  when the walker leaves its node upward. Think of step `s` is round `5 + 2s`, at `tourX s`.
  At the stop (`s = 2(n-1)`) all lights are at the root: every agent stores
  `bval` = `bflyPairs` and enters stage `6`; round `7 + 4(n-1)` is `midS`.
* Return (stage `6`): the same tour again from the root (think of step `s` at round
  `7 + 4(n-1) + 2s`); a member whose `first = cnt + 1` is dropped (role `0`, frozen) at its home;
  the provider is the dropped resident or the member being dropped. At the stop the walker enters
  stage `7` (frozen). Round `9 + 8(n-1)`: everyone home, `convoyOut = some res`.

| source | Lean name | status |
|---|---|---|
| the protocol | `convoyRule`, `convoyOut`, `CS`, `enc`, `dec`, `stOf`, `mkC` | DEFINED |
| the Euler tour of the side tree | `childPorts`, `parN`, `tourMv`, `tourNext`, `tourX`, `firstVisit` | DEFINED |
| handoff states | `startS`, `midS` | DEFINED |
| codec facts | `stOf_mkC`, `decMove_pendCode`, `maskSet_sum` | PROVED |
| Euler tour: `2(n-1)` steps, each node left upward once and never revisited | `euler_tour` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.ButterflyConvoyRule

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.ButterflyPhases

/-- The state of an agent: stage, input code, child-port mask, return port, role
(`0` resident, `1` convoy member, `2` walker), first-visit step plus one, walker step counter,
walker pending move, walker child threshold, result. -/
structure CS where
  stage : ℕ
  code : ℕ
  mask : ℕ
  back : ℕ
  role : ℕ
  first : ℕ
  cnt : ℕ
  pend : ℕ
  lo : ℕ
  res : ℕ

/-- The register of a state. -/
def enc (s : CS) : ℕ :=
  Nat.pair s.stage (Nat.pair s.code (Nat.pair s.mask (Nat.pair s.back (Nat.pair s.role
    (Nat.pair s.first (Nat.pair s.cnt (Nat.pair s.pend (Nat.pair s.lo s.res))))))))

/-- The state of a register. -/
def dec (x : ℕ) : CS :=
  let p1 := Nat.unpair x
  let p2 := Nat.unpair p1.2
  let p3 := Nat.unpair p2.2
  let p4 := Nat.unpair p3.2
  let p5 := Nat.unpair p4.2
  let p6 := Nat.unpair p5.2
  let p7 := Nat.unpair p6.2
  let p8 := Nat.unpair p7.2
  let p9 := Nat.unpair p8.2
  ⟨p1.1, p2.1, p3.1, p4.1, p5.1, p6.1, p7.1, p8.1, p9.1, p9.2⟩

/-- The state read off a light; a fresh light (no entry port) holds the input code. -/
def stOf {D : ℕ} (l : TMem 1 D) : CS :=
  match l.mem.entry with
  | none => ⟨0, l.reg, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | some _ => dec l.reg

/-- A started light. -/
def mkC {D : ℕ} (hD : 0 < D) (label : Option ℕ) (s : CS) : TMem 1 D :=
  ⟨⟨some ⟨0, hD⟩, 0⟩, label, enc s⟩

/-- A port number as a port. -/
def pt {D : ℕ} (hD : 0 < D) (c : ℕ) : Fin D := ⟨c % D, Nat.mod_lt _ hD⟩

/-- The side bit of an input code. -/
def sideOfCode (code : ℕ) : Bool := ButterflyDiscovery.sideOf (Nat.unpair code).1

/-- The parent port of an input code. -/
def parOfCode (code : ℕ) : Option ℕ :=
  match (Nat.unpair (Nat.unpair code).1).1 with
  | 0 => none
  | p + 1 => some p

/-- The neighbour labels of an input code. -/
def nbrOfCode (code : ℕ) : Finset ℕ := ButterflyDiscovery.decodeSet (Nat.unpair code).2

/-- The input code of agent `i`. -/
def codeF (w : GraphAgentInstance) {k : ℕ} (home : Fin k → Fin w.n) (lab : Fin k → ℕ)
    (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool) (i : Fin k) : ℕ :=
  Nat.pair (sideCode (par i) (side i)) (nbrCode (neighbourLabels w home lab i))

/-- A move of the Euler tour. -/
inductive TMove where
  | down (c : ℕ)
  | up (q : ℕ)
  | stop

/-- The least child port at least `lo`. -/
def nextChild (cs : Finset ℕ) (lo : ℕ) : Option ℕ :=
  if h : (cs.filter fun c => lo ≤ c).Nonempty then some ((cs.filter fun c => lo ≤ c).min' h)
  else none

/-- The tour move at a node with child ports `cs`, parent port `pp` and threshold `lo`. -/
def tourMove (cs : Finset ℕ) (pp : Option ℕ) (lo : ℕ) : TMove :=
  match nextChild cs lo with
  | some c => .down c
  | none =>
    match pp with
    | some q => .up q
    | none => .stop

/-- The ports whose bits are set. -/
def maskSet (m : ℕ) : Finset ℕ := m.bitIndices.toFinset

/-- The code of a pending move (`0` is no pending move). -/
def pendCode : TMove → ℕ
  | .stop => 1
  | .down c => 2 * c + 2
  | .up q => 2 * q + 3

/-- The move of a pending code. -/
def decMove (p : ℕ) : TMove :=
  if p % 2 = 1 then (if p = 1 then .stop else .up ((p - 3) / 2)) else .down ((p - 2) / 2)

/-- The butterfly pairs computed from the co-located lights. -/
def bval {D : ℕ} (code : ℕ) (others : Multiset (TMem 1 D)) : ℕ :=
  (others.map fun m => ((nbrOfCode code ∩ nbrOfCode (stOf m).code).card).choose 2).sum

/-- The child-port mask read from visiting children of side `sd`. -/
def visitMask {D : ℕ} (sd : Bool) (others : Multiset (TMem 1 D)) : ℕ :=
  (others.map fun m => if sideOfCode (stOf m).code = sd then 2 ^ (stOf m).back else 0).sum

/-- The co-located walker's pending move and counter, plus one (`0`: no walker). -/
def walkInfo {D : ℕ} (others : Multiset (TMem 1 D)) : ℕ :=
  (others.map fun m =>
    if (stOf m).role = 2 then Nat.pair (stOf m).pend (stOf m).cnt + 1 else 0).sup

/-- The light that provides the node's mask and parent port to the walker. -/
def isProv (stg cnt : ℕ) (s : CS) : Bool :=
  if stg = 5 then decide (s.stage = 5 ∧ s.role = 0)
  else decide (s.stage = 6 ∧ (s.role = 0 ∨ (s.role = 1 ∧ s.first = cnt + 1)))

/-- The provider's mask and parent code, plus one (`0`: no provider). -/
def provInfo {D : ℕ} (stg cnt : ℕ) (others : Multiset (TMem 1 D)) : ℕ :=
  (others.map fun m => if isProv stg cnt (stOf m) then
    Nat.pair (stOf m).mask (Nat.unpair (Nat.unpair (stOf m).code).1).1 + 1 else 0).sup

/-- One step of the walker, a member or a resident in stages 5 (gather) and 6 (return). -/
def tourStep (D : ℕ) (hD : 0 < D) (rev : Fin D → Fin D) (label : Option ℕ)
    (others : Multiset (TMem 1 D)) (s : CS) :
    TMem 1 D × MobilityMatters.Graphs.AgentsRound.AgentAct (Fin D) :=
  if s.role = 2 then
    if s.pend = 0 then
      let pv := provInfo s.stage s.cnt others
      let mask := if pv = 0 then s.mask else (Nat.unpair (pv - 1)).1
      let ppc := if pv = 0 then (Nat.unpair (Nat.unpair s.code).1).1 else (Nat.unpair (pv - 1)).2
      (mkC hD label { s with pend := pendCode (tourMove (maskSet mask)
        (if ppc = 0 then none else some (ppc - 1)) s.lo) }, .stay)
    else
      match decMove s.pend with
      | .stop =>
        if s.stage = 5 then
          (mkC hD label { s with stage := 6, cnt := 0, pend := 0, lo := 0, res := bval s.code others }, .stay)
        else (mkC hD label { s with stage := 7, pend := 0 }, .stay)
      | .down c => (mkC hD label { s with pend := 0, cnt := s.cnt + 1, lo := 0 }, .leave (pt hD c))
      | .up q => (mkC hD label { s with pend := 0, cnt := s.cnt + 1, lo := (rev (pt hD q)).val + 1 }, .leave (pt hD q))
  else
    let wi := walkInfo others
    if wi = 0 then (mkC hD label s, .stay)
    else
      let wp := (Nat.unpair (wi - 1)).1
      let wc := (Nat.unpair (wi - 1)).2
      if s.role = 1 then
        if wp = 0 then
          (if s.stage = 6 ∧ s.first = wc + 1 then (mkC hD label { s with role := 0 }, .stay)
            else (mkC hD label s, .stay))
        else
          match decMove wp with
          | .stop =>
            if s.stage = 5 then (mkC hD label { s with stage := 6, res := bval s.code others }, .stay)
            else (mkC hD label s, .stay)
          | .down c => (mkC hD label s, .leave (pt hD c))
          | .up q => (mkC hD label s, .leave (pt hD q))
      else
        if wp = 0 then (mkC hD label (if s.first = 0 then { s with first := wc + 1 } else s), .stay)
        else
          match decMove wp with
          | .up q => (mkC hD label { s with role := 1 }, .leave (pt hD q))
          | _ => (mkC hD label s, .stay)

/-- One step of an unfrozen agent. Stages `0..4`: children visit their parents by side parity
(odd sides in rounds `0, 1`, even sides in rounds `2, 3`), parents record the child ports. -/
def convoyStep (D : ℕ) (hD : 0 < D) (rev : Fin D → Fin D) (label : Option ℕ)
    (others : Multiset (TMem 1 D)) (s : CS) :
    TMem 1 D × MobilityMatters.Graphs.AgentsRound.AgentAct (Fin D) :=
  if s.stage = 0 then
    let s1 : CS := { s with stage := 1, role := if parOfCode s.code = none then 2 else 0 }
    match sideOfCode s.code, parOfCode s.code with
    | true, some q => (mkC hD label { s1 with back := (rev (pt hD q)).val }, .leave (pt hD q))
    | _, _ => (mkC hD label s1, .stay)
  else if s.stage = 1 then
    if sideOfCode s.code then
      match parOfCode s.code with
      | some _ => (mkC hD label { s with stage := 2 }, .leave (pt hD s.back))
      | none => (mkC hD label { s with stage := 2 }, .stay)
    else (mkC hD label { s with stage := 2, mask := visitMask true others }, .stay)
  else if s.stage = 2 then
    match sideOfCode s.code, parOfCode s.code with
    | false, some q => (mkC hD label { s with stage := 3, back := (rev (pt hD q)).val },
        .leave (pt hD q))
    | _, _ => (mkC hD label { s with stage := 3 }, .stay)
  else if s.stage = 3 then
    if !sideOfCode s.code then
      match parOfCode s.code with
      | some _ => (mkC hD label { s with stage := 4 }, .leave (pt hD s.back))
      | none => (mkC hD label { s with stage := 4 }, .stay)
    else (mkC hD label { s with stage := 4, mask := visitMask false others }, .stay)
  else if s.stage = 4 then
    (mkC hD label { s with stage := 5, back := 0, first := 0, cnt := 0, pend := 0, lo := 0, res := 0 }, .stay)
  else tourStep D hD rev label others s

/-- **The convoy rule.** Stage `7` (the walker done) and dropped residents (stage `6`, role `0`)
are frozen. -/
def convoyRule : TRule 1 := fun D _deg rev l others =>
  if hD : 0 < D then
    if 7 ≤ (stOf l).stage ∨ ((stOf l).stage = 6 ∧ (stOf l).role = 0) then (l, .stay)
    else convoyStep D hD rev l.label others (stOf l)
  else (l, .stay)

/-- The output: the stored result from stage `6` on. -/
def convoyOut (D : ℕ) (l : TMem 1 D) : Option ℕ :=
  if 6 ≤ (stOf l).stage then some (stOf l).res else none

/-! ## The Euler tour of the side tree -/

/-- The child ports of node `v`: for each agent `j` whose parent port leads to `v`, the port of
`v` back to the home of `j`. -/
def childPorts (w : GraphAgentInstance) {k : ℕ} (home : Fin k → Fin w.n)
    (par : Fin k → Option (Fin w.D)) (v : Fin w.n) : Finset ℕ :=
  Finset.univ.biUnion fun j =>
    match par j with
    | some q => if w.G.nbr (home j) q = v then {(w.G.rev (home j) q).val} else ∅
    | none => ∅

/-- The parent port of the agent at home `v`. -/
def parN (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n)
    (par : Fin k → Option (Fin w.D)) (v : Fin w.n) : Option ℕ :=
  (par (e.symm v)).map Fin.val

/-- The tour move at the tour state `x` (node, threshold). -/
def tourMv (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n)
    (par : Fin k → Option (Fin w.D)) (x : Fin w.n × ℕ) : TMove :=
  tourMove (childPorts w e par x.1) (parN w e par x.1) x.2

/-- The next tour state: down to a child (threshold `0`), up to the parent (threshold one past
the port back), or stay at the end. -/
def tourNext (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n)
    (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (x : Fin w.n × ℕ) : Fin w.n × ℕ :=
  match tourMv w e par x with
  | .down c => (w.G.nbr x.1 (pt hD c), 0)
  | .up q => (w.G.nbr x.1 (pt hD q), (w.G.rev x.1 (pt hD q)).val + 1)
  | .stop => x

/-- The tour state after `s` steps from the root `rt`. -/
def tourX (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n)
    (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (s : ℕ) : Fin w.n × ℕ :=
  (tourNext w e par hD)^[s] (e rt, 0)

open Classical in
/-- The first step at which the tour is at `v`. -/
noncomputable def firstVisit (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n)
    (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (v : Fin w.n) : ℕ :=
  if h : ∃ s, (tourX w e par hD rt s).1 = v then Nat.find h else 0

/-! ## The handoff states -/

/-- The state of agent `i` when the gather starts (round `5`): at home, with its child-port
mask; the root agent is the walker. -/
def startS (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n)
    (par : Fin k → Option (Fin w.D)) (code : Fin k → ℕ) (i : Fin k) : CS :=
  ⟨5, code i, ∑ c ∈ childPorts w e par (e i), 2 ^ c, 0, if par i = none then 2 else 0,
    0, 0, 0, 0, 0⟩

/-- The state of agent `i` when the return starts (round `7 + 4(n-1)`): at the root, with its
first-visit step and its result. -/
noncomputable def midS (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n)
    (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (code lab : Fin k → ℕ)
    (i : Fin k) : CS :=
  ⟨6, code i, ∑ c ∈ childPorts w e par (e i), 2 ^ c, 0, if par i = none then 2 else 1,
    if par i = none then 0 else firstVisit w e par hD rt (e i) + 1, 0, 0, 0,
    bflyPairs w e lab i⟩

/-! ## Facts -/

/-- Reading a started light recovers its state: `stOf (mkC hD label s) = s`. Here `hD : 0 < D` supplies the degree bound used by `mkC`, `label` is the light's label, and `s : CS` is the state encoded by `mkC`. -/
theorem stOf_mkC {D : ℕ} (hD : 0 < D) (label : Option ℕ) (s : CS) :
    stOf (mkC hD label s) = s := by
  simp [stOf, mkC, enc, dec, Nat.unpair_pair]

/-- `pendCode` and `decMove` are inverse on moves: for every `m : TMove`, `decMove (pendCode m) = m`. Thus a pending move stored by `pendCode` is recovered exactly by `decMove`. -/
theorem decMove_pendCode (m : TMove) : decMove (pendCode m) = m := by
  cases m with
  | stop => rfl
  | down c => simp [decMove, pendCode]
  | up q => simp [decMove, pendCode]

/-- The set of ports encoded by the mask `∑ c ∈ S, 2 ^ c` is `S` itself: `maskSet (∑ c ∈ S, 2 ^ c) = S`, for any `S : Finset ℕ`. -/
theorem maskSet_sum (S : Finset ℕ) : maskSet (∑ c ∈ S, 2 ^ c) = S := by
  exact Finset.toFinset_bitIndices_sum_two_pow S

/-! ## The Euler tour: helper facts -/


/-- If `nextChild cs lo = some c`, then `c ∈ cs`, `lo ≤ c`, and `c` is the least such child port: every `c' ∈ cs` with `lo ≤ c'` satisfies `c ≤ c'`. -/
theorem nextChild_some {cs : Finset ℕ} {lo c : ℕ} (h : nextChild cs lo = some c) :
    c ∈ cs ∧ lo ≤ c ∧ ∀ c' ∈ cs, lo ≤ c' → c ≤ c' := by
  unfold nextChild at h
  by_cases hne : (cs.filter fun c => lo ≤ c).Nonempty
  · simp only [hne, ↓reduceDIte] at h
    obtain rfl := Option.some_inj.mp h
    have hm := Finset.min'_mem _ hne
    rw [Finset.mem_filter] at hm
    exact ⟨hm.1, hm.2, fun c' hc' hl => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hc', hl⟩)⟩
  · simp only [hne, ↓reduceDIte] at h; exact absurd h (by simp)

/-- If `nextChild cs lo = none`, then `cs` has no child port at or above `lo`: every `c ∈ cs` satisfies `c < lo`. -/
theorem nextChild_none {cs : Finset ℕ} {lo : ℕ} (h : nextChild cs lo = none) :
    ∀ c ∈ cs, c < lo := by
  intro c hc
  unfold nextChild at h
  by_cases hne : (cs.filter fun c => lo ≤ c).Nonempty
  · simp only [hne, ↓reduceDIte] at h; exact absurd h (by simp)
  · by_contra hlt
    exact hne ⟨c, Finset.mem_filter.mpr ⟨hc, by omega⟩⟩

/-- If `c ∈ cs` and `lo ≤ c`, then raising the threshold from `lo` to `c + 1` strictly shrinks the filtered child set: the card of `{x ∈ cs | c + 1 ≤ x}` is less than that of `{x ∈ cs | lo ≤ x}`. -/
theorem card_filter_succ_lt {cs : Finset ℕ} {lo c : ℕ} (hc : c ∈ cs) (hlo : lo ≤ c) :
    (cs.filter fun x => c + 1 ≤ x).card < (cs.filter fun x => lo ≤ x).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨c, Finset.mem_filter.mpr ⟨hc, hlo⟩, fun h => ?_⟩
    have := (Finset.mem_filter.mp h).2
    omega
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, by omega⟩

/-- `pt hD` is the inverse of `Fin.val` on `Fin w.D`: for `p : Fin w.D`, `pt hD p.val = p`, using `hD : 0 < w.D`. -/
theorem pt_val (w : GraphAgentInstance) (hD : 0 < w.D) (p : Fin w.D) : pt hD p.val = p := Fin.ext (Nat.mod_eq_of_lt p.isLt)

/-- If `nextChild (childPorts w e par v) lo = some c`, then the tour move at `(v, lo)` is `.down c`: the tour goes down the child port `c` of `v`. -/
theorem mv_down (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) {v : Fin w.n} {lo c : ℕ} (h : nextChild (childPorts w e par v) lo = some c) :
    tourMv w e par (v, lo) = .down c := by
  simp only [tourMv, tourMove, h]

/-- If `nextChild (childPorts w e par v) lo = some c`, then one tour step from `(v, lo)` is `(w.G.nbr v (pt hD c), 0)`: down to the child at port `c`, with threshold reset to `0`. -/
theorem next_down (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D))
    (hD : 0 < w.D) {v : Fin w.n} {lo c : ℕ} (h : nextChild (childPorts w e par v) lo = some c) :
    tourNext w e par hD (v, lo) = (w.G.nbr v (pt hD c), 0) := by
  unfold tourNext; rw [mv_down w e par h]

/-- If `nextChild (childPorts w e par v) lo = none` and `parN w e par v = some q`, then the tour move at `(v, lo)` is `.up q`: with no child port left at or above `lo`, the tour goes up to the parent through port `q`. -/
theorem mv_up (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) {v : Fin w.n} {lo q : ℕ} (h : nextChild (childPorts w e par v) lo = none)
    (hq : parN w e par v = some q) : tourMv w e par (v, lo) = .up q := by
  simp only [tourMv, tourMove, h, hq]

/-- If `nextChild (childPorts w e par v) lo = none` and `parN w e par v = some q`, then one tour step from `(v, lo)` is `(w.G.nbr v (pt hD q), (w.G.rev v (pt hD q)).val + 1)`: up to the parent through port `q`, with threshold one past the port back. -/
theorem next_up (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D))
    (hD : 0 < w.D) {v : Fin w.n} {lo q : ℕ} (h : nextChild (childPorts w e par v) lo = none)
    (hq : parN w e par v = some q) :
    tourNext w e par hD (v, lo) = (w.G.nbr v (pt hD q), (w.G.rev v (pt hD q)).val + 1) := by
  unfold tourNext; rw [mv_up w e par h hq]

/-- If `nextChild (childPorts w e par v) lo = none` and `parN w e par v = none`, then the tour move at `(v, lo)` is `.stop`: no child port remains at or above `lo` and `v` has no parent, so the tour ends. -/
theorem mv_stop (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) {v : Fin w.n} {lo : ℕ} (h : nextChild (childPorts w e par v) lo = none)
    (hq : parN w e par v = none) : tourMv w e par (v, lo) = .stop := by
  simp only [tourMv, tourMove, h, hq]

theorem next_stop (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D))
    (hD : 0 < w.D) {v : Fin w.n} {lo : ℕ} (h : nextChild (childPorts w e par v) lo = none)
    (hq : parN w e par v = none) : tourNext w e par hD (v, lo) = (v, lo) := by
  unfold tourNext; rw [mv_stop w e par h hq]

theorem mv_ne_up_of_root (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (p : Fin w.n × ℕ) (hq : parN w e par p.1 = none) (q : ℕ) :
    tourMv w e par p ≠ .up q := by
  unfold tourMv tourMove
  cases nextChild (childPorts w e par p.1) p.2 with
  | some c => simp
  | none => simp [hq]

theorem parN_e (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (j : Fin k) : parN w e par (e j) = (par j).map Fin.val := by
  simp [parN]

/-- The parent node (the root is its own parent). -/
def pnode (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D))
    (hD : 0 < w.D) (x : Fin w.n) : Fin w.n :=
  match parN w e par x with
  | some q => w.G.nbr x (pt hD q)
  | none => x

/-- One stretch of the tour from `(v, lo)`: it visits the subtrees of the children of `v` at
ports `≥ lo` and returns to `v` with no child port left. -/
structure RunP (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D))
    (hD : 0 < w.D) (v : Fin w.n) (lo L : ℕ) (U : Finset (Fin w.n)) (lo' : ℕ) : Prop where
  fin : (tourNext w e par hD)^[L] (v, lo) = (v, lo')
  stopAt : nextChild (childPorts w e par v) lo' = none
  card : L + 2 = 2 * U.card
  vmem : v ∈ U
  mem : ∀ t ≤ L, ((tourNext w e par hD)^[t] (v, lo)).1 ∈ U
  nstop : ∀ t < L, tourMv w e par ((tourNext w e par hD)^[t] (v, lo)) ≠ .stop
  noRev : ∀ t' t q, t' < t → t ≤ L →
    ((tourNext w e par hD)^[t'] (v, lo)).1 = ((tourNext w e par hD)^[t] (v, lo)).1 →
    tourMv w e par ((tourNext w e par hD)^[t'] (v, lo)) ≠ .up q
  leaves : ∀ x ∈ U, x ≠ v → ∃ t < L, ((tourNext w e par hD)^[t] (v, lo)).1 = x ∧
    ∃ q, tourMv w e par ((tourNext w e par hD)^[t] (v, lo)) = .up q
  anc : ∀ x ∈ U, x = v ∨ ∃ c ∈ childPorts w e par v, lo ≤ c ∧
    ∃ m, (pnode w e par hD)^[m] x = w.G.nbr v (pt hD c)
  clo : ∀ x ∈ U, x ≠ v → ∀ c ∈ childPorts w e par x, w.G.nbr x (pt hD c) ∈ U
  vch : ∀ c ∈ childPorts w e par v, lo ≤ c → w.G.nbr v (pt hD c) ∈ U

theorem run_base (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D))
    (hD : 0 < w.D) {v : Fin w.n} {lo : ℕ} (h : nextChild (childPorts w e par v) lo = none) :
    RunP w e par hD v lo 0 {v} lo where
  fin := rfl
  stopAt := h
  card := by simp
  vmem := Finset.mem_singleton_self v
  mem := fun t ht => by
    obtain rfl : t = 0 := by omega
    exact Finset.mem_singleton_self v
  nstop := fun t ht => absurd ht (Nat.not_lt_zero _)
  noRev := fun t' t q h1 h2 => by omega
  leaves := fun x hx hxv => absurd (Finset.mem_singleton.mp hx) hxv
  anc := fun x hx => .inl (Finset.mem_singleton.mp hx)
  clo := fun x hx hxv => absurd (Finset.mem_singleton.mp hx) hxv
  vch := fun c hc hlo => absurd (nextChild_none h c hc) (by omega)


theorem child_facts {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {par : Fin k → Option (Fin w.D)}
    (hD : 0 < w.D) {depth : Fin k → ℕ}
    (hdep : ∀ i, (par i = none ↔ depth i = 0) ∧ ∀ q, par i = some q →
      q.val < w.G.degree (e i) ∧ ∃ j, e j = w.G.nbr (e i) q ∧ depth i = depth j + 1) {v : Fin w.n} {c : ℕ} (hc : c ∈ childPorts w e par v) :
    ∃ j q, par j = some q ∧ w.G.nbr v (pt hD c) = e j ∧ w.G.nbr (e j) q = v ∧
      (w.G.rev (e j) q).val = c ∧ depth j = depth (e.symm v) + 1 := by
  simp only [childPorts, Finset.mem_biUnion, Finset.mem_univ, true_and] at hc
  obtain ⟨j, hj⟩ := hc
  rcases hpj : par j with _ | q
  · simp [hpj] at hj
  · simp only [hpj] at hj
    split_ifs at hj with hnv
    · rw [Finset.mem_singleton] at hj
      subst hj
      obtain ⟨hqv, j', hj', hdj⟩ := (hdep j).2 q hpj
      refine ⟨j, q, hpj, ?_, hnv, rfl, ?_⟩
      · rw [pt_val w hD, ← hnv]; exact w.G.rev_spec _ _ hqv
      · rw [hdj, ← hnv, ← hj', Equiv.symm_apply_apply]
    · simp at hj

theorem up_from_child {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {par : Fin k → Option (Fin w.D)}
    (hD : 0 < w.D) {depth : Fin k → ℕ}
    (hdep : ∀ i, (par i = none ↔ depth i = 0) ∧ ∀ q, par i = some q →
      q.val < w.G.degree (e i) ∧ ∃ j, e j = w.G.nbr (e i) q ∧ depth i = depth j + 1) {v : Fin w.n} {c l : ℕ} (hc : c ∈ childPorts w e par v)
    (hn : nextChild (childPorts w e par (w.G.nbr v (pt hD c))) l = none) :
    ∃ q, tourMv w e par (w.G.nbr v (pt hD c), l) = .up q ∧
      tourNext w e par hD (w.G.nbr v (pt hD c), l) = (v, c + 1) := by
  obtain ⟨j, q, hpj, hu, hnv, hrev, -⟩ := child_facts hD hdep hc
  rw [hu] at hn ⊢
  have hp : parN w e par (e j) = some q.val := by rw [parN_e, hpj]; rfl
  refine ⟨q.val, mv_up w e par hn hp, ?_⟩
  rw [next_up w e par hD hn hp, pt_val w hD, hnv, hrev]

theorem pnode_child {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {par : Fin k → Option (Fin w.D)}
    (hD : 0 < w.D) {depth : Fin k → ℕ}
    (hdep : ∀ i, (par i = none ↔ depth i = 0) ∧ ∀ q, par i = some q →
      q.val < w.G.degree (e i) ∧ ∃ j, e j = w.G.nbr (e i) q ∧ depth i = depth j + 1) {v : Fin w.n} {c : ℕ} (hc : c ∈ childPorts w e par v) :
    pnode w e par hD (w.G.nbr v (pt hD c)) = v := by
  obtain ⟨j, q, hpj, hu, hnv, -, -⟩ := child_facts hD hdep hc
  have hp : parN w e par (e j) = some q.val := by rw [parN_e, hpj]; rfl
  rw [hu]; unfold pnode; rw [hp]; simp only [pt_val w hD, hnv]

theorem dep_child {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {par : Fin k → Option (Fin w.D)}
    (hD : 0 < w.D) {depth : Fin k → ℕ}
    (hdep : ∀ i, (par i = none ↔ depth i = 0) ∧ ∀ q, par i = some q →
      q.val < w.G.degree (e i) ∧ ∃ j, e j = w.G.nbr (e i) q ∧ depth i = depth j + 1) {v : Fin w.n} {c : ℕ} (hc : c ∈ childPorts w e par v) :
    depth (e.symm (w.G.nbr v (pt hD c))) = depth (e.symm v) + 1 := by
  obtain ⟨j, q, -, hu, -, -, hd⟩ := child_facts hD hdep hc
  rw [hu, Equiv.symm_apply_apply, hd]

theorem child_inj {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {par : Fin k → Option (Fin w.D)}
    (hD : 0 < w.D) {depth : Fin k → ℕ}
    (hdep : ∀ i, (par i = none ↔ depth i = 0) ∧ ∀ q, par i = some q →
      q.val < w.G.degree (e i) ∧ ∃ j, e j = w.G.nbr (e i) q ∧ depth i = depth j + 1) {v : Fin w.n} {c c' : ℕ} (hc : c ∈ childPorts w e par v)
    (hc' : c' ∈ childPorts w e par v)
    (h : w.G.nbr v (pt hD c) = w.G.nbr v (pt hD c')) : c = c' := by
  obtain ⟨j, q, hpj, hu, -, hrev, -⟩ := child_facts hD hdep hc
  obtain ⟨j', q', hpj', hu', -, hrev', -⟩ := child_facts hD hdep hc'
  have hjj : j = j' := e.injective (hu.symm.trans (h.trans hu'))
  subst hjj
  rw [hpj] at hpj'
  obtain rfl := Option.some_inj.mp hpj'
  rw [← hrev, ← hrev']

theorem dep_pnode {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {par : Fin k → Option (Fin w.D)}
    (hD : 0 < w.D) {depth : Fin k → ℕ}
    (hdep : ∀ i, (par i = none ↔ depth i = 0) ∧ ∀ q, par i = some q →
      q.val < w.G.degree (e i) ∧ ∃ j, e j = w.G.nbr (e i) q ∧ depth i = depth j + 1) (x : Fin w.n) :
    depth (e.symm (pnode w e par hD x)) = depth (e.symm x) - 1 := by
  unfold pnode
  rcases hp : par (e.symm x) with _ | q0
  · have h0 : parN w e par x = none := by simp [parN, hp]
    rw [h0]; simp only
    rw [(hdep _).1.mp hp]
  · have h0 : parN w e par x = some q0.val := by simp [parN, hp]
    rw [h0]; simp only
    obtain ⟨-, j', hj', hd⟩ := (hdep _).2 q0 hp
    rw [Equiv.apply_symm_apply] at hj'
    rw [pt_val w hD, ← hj', Equiv.symm_apply_apply, hd]; omega

theorem dep_iter {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {par : Fin k → Option (Fin w.D)}
    (hD : 0 < w.D) {depth : Fin k → ℕ}
    (hdep : ∀ i, (par i = none ↔ depth i = 0) ∧ ∀ q, par i = some q →
      q.val < w.G.degree (e i) ∧ ∃ j, e j = w.G.nbr (e i) q ∧ depth i = depth j + 1) (m : ℕ) (x : Fin w.n) :
    depth (e.symm ((pnode w e par hD)^[m] x)) = depth (e.symm x) - m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', dep_pnode hD hdep, ih]; omega

theorem parent_child {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {par : Fin k → Option (Fin w.D)}
    (hD : 0 < w.D) {depth : Fin k → ℕ}
    (hdep : ∀ i, (par i = none ↔ depth i = 0) ∧ ∀ q, par i = some q →
      q.val < w.G.degree (e i) ∧ ∃ j, e j = w.G.nbr (e i) q ∧ depth i = depth j + 1) {x : Fin w.n} {q : ℕ} (hq : parN w e par x = some q) :
    ∃ c ∈ childPorts w e par (pnode w e par hD x),
      w.G.nbr (pnode w e par hD x) (pt hD c) = x := by
  rcases hp : par (e.symm x) with _ | q0
  · simp [parN, hp] at hq
  · have h0 : parN w e par x = some q0.val := by simp [parN, hp]
    have hpn : pnode w e par hD x = w.G.nbr x q0 := by
      unfold pnode; rw [h0]; simp only [pt_val w hD]
    obtain ⟨hqv, -⟩ := (hdep _).2 q0 hp
    rw [Equiv.apply_symm_apply] at hqv
    refine ⟨(w.G.rev x q0).val, ?_, ?_⟩
    · simp only [childPorts, Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨e.symm x, ?_⟩
      simp only [hp, Equiv.apply_symm_apply, hpn, ite_true, Finset.mem_singleton]
    · rw [hpn, pt_val w hD]; exact w.G.rev_spec _ _ hqv

theorem run_step {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {par : Fin k → Option (Fin w.D)}
    (hD : 0 < w.D) {depth : Fin k → ℕ}
    (hdep : ∀ i, (par i = none ↔ depth i = 0) ∧ ∀ q, par i = some q →
      q.val < w.G.degree (e i) ∧ ∃ j, e j = w.G.nbr (e i) q ∧ depth i = depth j + 1) {v : Fin w.n} {lo c : ℕ}
    (hc : nextChild (childPorts w e par v) lo = some c)
    {L1 : ℕ} {U1 : Finset (Fin w.n)} {lo1 : ℕ}
    (R1 : RunP w e par hD (w.G.nbr v (pt hD c)) 0 L1 U1 lo1)
    {L2 : ℕ} {U2 : Finset (Fin w.n)} {lo2 : ℕ}
    (R2 : RunP w e par hD v (c + 1) L2 U2 lo2) :
    RunP w e par hD v lo (L1 + L2 + 2) (U1 ∪ U2) lo2 := by
  obtain ⟨hcm, hlo, hmin⟩ := nextChild_some hc
  have hT0 : tourNext w e par hD (v, lo) = (w.G.nbr v (pt hD c), 0) := next_down w e par hD hc
  have hmv0 : tourMv w e par (v, lo) = .down c := mv_down w e par hc
  obtain ⟨qu, hmvu, hTu⟩ := up_from_child hD hdep hcm R1.stopAt
  have hA : ∀ t, (tourNext w e par hD)^[t + 1] (v, lo) =
      (tourNext w e par hD)^[t] (w.G.nbr v (pt hD c), 0) := by
    intro t; rw [Function.iterate_succ_apply, hT0]
  have hA1 : (tourNext w e par hD)^[L1 + 1] (v, lo) = (w.G.nbr v (pt hD c), lo1) := by
    rw [hA, R1.fin]
  have hB : ∀ t, (tourNext w e par hD)^[t + (L1 + 2)] (v, lo) =
      (tourNext w e par hD)^[t] (v, c + 1) := by
    intro t
    rw [Function.iterate_add_apply, show L1 + 2 = (L1 + 1) + 1 from rfl,
      Function.iterate_succ_apply', hA1, hTu]
  -- membership in `U1` climbs to the child
  have hU1 : ∀ x ∈ U1, ∃ m, (pnode w e par hD)^[m] x = w.G.nbr v (pt hD c) := by
    intro x hx
    rcases R1.anc x hx with rfl | ⟨c', hc', -, m, hm⟩
    · exact ⟨0, rfl⟩
    · refine ⟨m + 1, ?_⟩
      rw [Function.iterate_succ_apply', hm, pnode_child hD hdep hc']
  have hdisj : ∀ x ∈ U1, x ∉ U2 := by
    intro x hx1 hx2
    obtain ⟨m, hm⟩ := hU1 x hx1
    have hd1 := dep_iter hD hdep m x
    rw [hm, dep_child hD hdep hcm] at hd1
    rcases R2.anc x hx2 with rfl | ⟨c', hc', hlo', m', hm'⟩
    · omega
    · have hd2 := dep_iter hD hdep m' x
      rw [hm', dep_child hD hdep hc'] at hd2
      have hmm : m = m' := by omega
      subst hmm
      have := child_inj hD hdep hcm hc' (hm.symm.trans hm')
      omega
  -- the three stretches of the run
  have split3 : ∀ t, t = 0 ∨ (∃ s, t = s + 1 ∧ s ≤ L1) ∨ ∃ s, t = s + (L1 + 2) := by
    intro t
    rcases t with _ | s
    · exact .inl rfl
    · by_cases hs : s ≤ L1
      · exact .inr (.inl ⟨s, rfl, hs⟩)
      · exact .inr (.inr ⟨s - (L1 + 1), by omega⟩)
  refine
    { fin := ?_, stopAt := R2.stopAt, card := ?_, vmem := Finset.mem_union_right _ R2.vmem,
      mem := ?_, nstop := ?_, noRev := ?_, leaves := ?_, anc := ?_, clo := ?_, vch := ?_ }
  · rw [show L1 + L2 + 2 = L2 + (L1 + 2) by omega, hB, R2.fin]
  · rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr hdisj)]
    have := R1.card; have := R2.card; omega
  · intro t ht
    rcases split3 t with rfl | ⟨s, rfl, hs⟩ | ⟨s, rfl⟩
    · exact Finset.mem_union_right _ R2.vmem
    · rw [hA]; exact Finset.mem_union_left _ (R1.mem s hs)
    · rw [hB]; exact Finset.mem_union_right _ (R2.mem s (by omega))
  · intro t ht
    rcases split3 t with rfl | ⟨s, rfl, hs⟩ | ⟨s, rfl⟩
    · simp [hmv0]
    · rcases Nat.lt_or_ge s L1 with hs' | hs'
      · rw [hA]; exact R1.nstop s hs'
      · obtain rfl : s = L1 := by omega
        rw [hA1, hmvu]; simp
    · rw [hB]; exact R2.nstop s (by omega)
  · intro t' t q htt ht heq
    rcases split3 t' with rfl | ⟨s', rfl, hs'⟩ | ⟨s', rfl⟩
    · simp [hmv0]
    · rcases split3 t with rfl | ⟨s, rfl, hs⟩ | ⟨s, rfl⟩
      · omega
      · rw [hA, hA] at heq; rw [hA]; exact R1.noRev s' s q (by omega) hs heq
      · exfalso
        rw [hA, hB] at heq
        have h1 := R1.mem s' hs'
        have h2 := R2.mem s (by omega)
        rw [heq] at h1
        exact hdisj _ h1 h2
    · rcases split3 t with rfl | ⟨s, rfl, hs⟩ | ⟨s, rfl⟩
      · omega
      · omega
      · rw [hB, hB] at heq; rw [hB]; exact R2.noRev s' s q (by omega) (by omega) heq
  · intro x hx hxv
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · by_cases hxu : x = w.G.nbr v (pt hD c)
      · exact ⟨L1 + 1, by omega, by rw [hA1, hxu], qu, by rw [hA1]; exact hmvu⟩
      · obtain ⟨s, hs, hsx, q, hq⟩ := R1.leaves x hx1 hxu
        exact ⟨s + 1, by omega, by rw [hA]; exact hsx, q, by rw [hA]; exact hq⟩
    · obtain ⟨s, hs, hsx, q, hq⟩ := R2.leaves x hx2 hxv
      exact ⟨s + (L1 + 2), by omega, by rw [hB]; exact hsx, q, by rw [hB]; exact hq⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · exact .inr ⟨c, hcm, hlo, hU1 x hx1⟩
    · rcases R2.anc x hx2 with h | ⟨c', hc', hl', hm⟩
      · exact .inl h
      · exact .inr ⟨c', hc', by omega, hm⟩
  · intro x hx hxv c' hc'
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · by_cases hxu : x = w.G.nbr v (pt hD c)
      · subst hxu; exact Finset.mem_union_left _ (R1.vch c' hc' (Nat.zero_le _))
      · exact Finset.mem_union_left _ (R1.clo x hx1 hxu c' hc')
    · exact Finset.mem_union_right _ (R2.clo x hx2 hxv c' hc')
  · intro c' hc' hlo'
    by_cases hcc : c' = c
    · subst hcc; exact Finset.mem_union_left _ R1.vmem
    · have := hmin c' hc' hlo'
      exact Finset.mem_union_right _ (R2.vch c' hc' (by omega))

theorem run_exists {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {par : Fin k → Option (Fin w.D)}
    (hD : 0 < w.D) {depth : Fin k → ℕ}
    (hdep : ∀ i, (par i = none ↔ depth i = 0) ∧ ∀ q, par i = some q →
      q.val < w.G.degree (e i) ∧ ∃ j, e j = w.G.nbr (e i) q ∧ depth i = depth j + 1) (B : ℕ) (hB : ∀ i, depth i < B) :
    ∀ m (v : Fin w.n), B - depth (e.symm v) ≤ m → ∀ lo,
      ∃ L U lo', RunP w e par hD v lo L U lo' := by
  intro m
  induction m with
  | zero =>
    intro v hv
    have := hB (e.symm v); omega
  | succ m ih =>
    intro v hv
    have key : ∀ N lo, ((childPorts w e par v).filter fun c => lo ≤ c).card ≤ N →
        ∃ L U lo', RunP w e par hD v lo L U lo' := by
      intro N
      induction N with
      | zero =>
        intro lo hN
        cases hnc : nextChild (childPorts w e par v) lo with
        | none => exact ⟨0, {v}, lo, run_base w e par hD hnc⟩
        | some c =>
          obtain ⟨hcm, hlo, -⟩ := nextChild_some hnc
          have := card_filter_succ_lt hcm hlo
          omega
      | succ N ihN =>
        intro lo hN
        cases hnc : nextChild (childPorts w e par v) lo with
        | none => exact ⟨0, {v}, lo, run_base w e par hD hnc⟩
        | some c =>
          obtain ⟨hcm, hlo, -⟩ := nextChild_some hnc
          have hlt := card_filter_succ_lt hcm hlo
          obtain ⟨L1, U1, lo1, R1⟩ := ih (w.G.nbr v (pt hD c))
            (by rw [dep_child hD hdep hcm]; omega) 0
          obtain ⟨L2, U2, lo2, R2⟩ := ihN (c + 1) (by omega)
          exact ⟨_, _, _, run_step hD hdep hnc R1 R2⟩
    exact fun lo => key _ lo le_rfl


/-- **The Euler tour.** From the root with threshold `0`, the tour stops at the root after
exactly `2(n-1)` steps and not before; a node left upward is never revisited; every non-root
node is left upward once before the stop. -/
theorem euler_tour (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n)
    (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool) (hD : 0 < w.D)
    (htree : SideTree w e par side) (rt : Fin k) (hrt : par rt = none) :
    (tourX w e par hD rt (2 * (w.n - 1))).1 = e rt ∧
    tourMv w e par (tourX w e par hD rt (2 * (w.n - 1))) = .stop ∧
    (∀ s < 2 * (w.n - 1), tourMv w e par (tourX w e par hD rt s) ≠ .stop) ∧
    (∀ s s' q, s' < s → (tourX w e par hD rt s').1 = (tourX w e par hD rt s).1 →
      tourMv w e par (tourX w e par hD rt s') ≠ .up q) ∧
    (∀ i, i ≠ rt → ∃ s < 2 * (w.n - 1), (tourX w e par hD rt s).1 = e i ∧
      ∃ q, tourMv w e par (tourX w e par hD rt s) = .up q) := by
  obtain ⟨⟨depth, hd⟩, huniq⟩ := htree
  have hdep : ∀ i, (par i = none ↔ depth i = 0) ∧ ∀ q, par i = some q →
      q.val < w.G.degree (e i) ∧ ∃ j, e j = w.G.nbr (e i) q ∧ depth i = depth j + 1 :=
    fun i => ⟨(hd i).2.1, (hd i).2.2⟩
  have hroot : parN w e par (e rt) = none := by rw [parN_e, hrt]; rfl
  have hroot' : ∀ x, parN w e par x = none → x = e rt := by
    intro x hx
    have hp : par (e.symm x) = none := by simpa [parN] using hx
    rw [← huniq.unique hp hrt, Equiv.apply_symm_apply]
  set B := Finset.univ.sup depth + 1 with hBdef
  have hB : ∀ i, depth i < B := fun i =>
    Nat.lt_succ_of_le (Finset.le_sup (f := depth) (Finset.mem_univ i))
  obtain ⟨L, U, lo', R⟩ := run_exists hD hdep B hB _ (e rt) le_rfl 0
  -- every node is in `U`
  have hall : ∀ d x, depth (e.symm x) = d → x ∈ U := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro x hx
      rcases hpx : parN w e par x with _ | q
      · rw [hroot' x hpx]; exact R.vmem
      · obtain ⟨c, hc, hcx⟩ := parent_child hD hdep hpx
        have hdp := dep_pnode hD hdep x
        have hd0 : depth (e.symm x) ≠ 0 := by
          intro h0
          have := (hdep _).1.mpr h0
          simp [parN, this] at hpx
        have hpm : pnode w e par hD x ∈ U := ih _ (by omega) _ rfl
        rw [← hcx]
        by_cases hpr : pnode w e par hD x = e rt
        · rw [hpr] at hc ⊢; exact R.vch c hc (Nat.zero_le _)
        · exact R.clo _ hpm hpr c hc
  have hU : U = Finset.univ := Finset.eq_univ_of_forall fun x => hall _ x rfl
  have hcard := R.card
  rw [hU, Finset.card_univ, Fintype.card_fin] at hcard
  have hL : 2 * (w.n - 1) = L := by omega
  have hfix : ∀ s, L ≤ s → tourX w e par hD rt s = (e rt, lo') := by
    intro s hs
    unfold tourX
    rw [show s = (s - L) + L by omega, Function.iterate_add_apply, R.fin]
    exact Function.iterate_fixed (next_stop w e par hD R.stopAt hroot) _
  rw [hL]
  refine ⟨by rw [hfix L le_rfl], by rw [hfix L le_rfl]; exact mv_stop w e par R.stopAt hroot,
    fun s hs => R.nstop s hs, ?_, ?_⟩
  · intro s s' q hss heq
    by_cases hsL : s ≤ L
    · exact R.noRev s' s q hss hsL heq
    · rw [hfix s (by omega)] at heq
      exact mv_ne_up_of_root w e par _ (by rw [heq]; exact hroot) q
  · intro i hi
    have hne : e i ≠ e rt := fun h => hi (e.injective h)
    obtain ⟨t, ht, hx, q, hq⟩ := R.leaves (e i) (hU ▸ Finset.mem_univ _) hne
    exact ⟨t, ht, hx, q, hq⟩

end MobilityMatters.Survey.SubgraphCountingAgents.ButterflyConvoyRule
