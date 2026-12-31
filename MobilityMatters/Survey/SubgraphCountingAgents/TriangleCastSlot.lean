module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleVerifyParts

@[expose] public section

/-!
# Executable verify slots and their two-round transitions

| Source | Lean name | Status |
|---|---|---|
| [Chand2026Triangle] §IV | `cast_initial_light` | PROVED |
| [Chand2026Triangle] §IV | `cast_out_light` | PROVED |
| [Chand2026Triangle] §IV | `cast_gather_slot` | PROVED |
| [Chand2026Triangle] §IV | `cast_root_step` | PROVED |
| [Chand2026Triangle] §IV | `cast_broadcast_slot` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleCastSlot

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochParts
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleVerifyParts

open MobilityMatters.Graphs.AgentsRound

/-- The mutable fields of the verify phase. Its build data are kept separately. -/
structure CastState where
  acc : Bool
  count : ℕ
  ok : Bool

/-- Number of rounds of the verify phase for scale `j`: `4 * 2 ^ j + 1`, i.e. `2 ^ j` gather slots and `2 ^ j` broadcast slots of two rounds each, plus one root decision round. -/
def castLen (j : ℕ) : ℕ := 4 * 2 ^ j + 1

/-- Register code of a verify-phase light: packs the build code `tree`, the round counter `t`, and the fields `count`, `ok`, `acc` of `s` by nested `Nat.pair`. -/
def castReg (tree t : ℕ) (s : CastState) : ℕ :=
  Nat.pair tree (Nat.pair t (Nat.pair s.count (Nat.pair s.ok.toNat s.acc.toNat)))

/-- The light a robot shows during the verify phase: the phase light carrying `castReg` of the build code of `dat`, the counter `t` and state `s`, with the given label and with memory holding the entry port `entry` and no further data. -/
def castLight {D : ℕ} (dat : EpData D) (t : ℕ) (s : CastState)
    (label : Option ℕ) (entry : Option (Fin D)) : TMem 1 D :=
  { phaseLight D (castReg (epCode dat) t s) label with mem := ⟨entry, 0⟩ }

/-- Decodes the `CastState` (acc, count, ok) stored in a register built by `castReg`; see `castSlotDecodeState`. -/
def castStateOf (reg : ℕ) : CastState :=
  let fields := Nat.unpair (Nat.unpair (Nat.unpair reg).2).2
  let bits := Nat.unpair fields.2
  ⟨bits.2 != 0, fields.1, bits.1 != 0⟩

/-- Decodes a build code into its `(depth, parent port code)` pair; `none` when the code is `0`, i.e. the robot holds no tree data. -/
def castDepthPort (tree : ℕ) : Option (ℕ × ℕ) :=
  if tree = 0 then none else some (Nat.unpair (Nat.unpair (tree - 1)).2)

/-- Decodes a port code: `0` means no port (`none`); a code `c + 1` with `c < D` is port `c`; anything else gives `none`. -/
def castPort (D : ℕ) (code : ℕ) : Option (Fin D) :=
  if code = 0 then none else if h : code - 1 < D then some ⟨code - 1, h⟩ else none

/-- Reads the output of a verify-phase light `l` of degree bound `D`: decodes its state with `castStateOf l.reg` and its parent port from the build code with `castDepthPort` and `castPort D`. Returns `some (p, s.count)` when the decoded state `s` has `s.ok = true`, where `p` is the decoded parent port; returns `none` when `s.ok` is false. -/
def castOut (D : ℕ) (l : TMem 1 D) : Option (Option (Fin D) × ℕ) :=
  let s := castStateOf l.reg
  let p := (castDepthPort (Nat.unpair l.reg).1).bind (fun x => castPort D x.2)
  if s.ok then some (p, s.count) else none

/-- The kind of one round of the verify phase at a given `depth`. `send d` and `gather d` are the two rounds of a gather slot for depth `d`, `decideRoot` is the single root decision round, `receive d` is the second round of a broadcast slot for depth `d` (whose first round is a `send d`), and `stop` marks rounds at or after `castLen j`. -/
inductive CastRound where
  | send (depth : ℕ)
  | gather (depth : ℕ)
  | decideRoot
  | receive (depth : ℕ)
  | stop

/-- The `CastRound` for scale `j` at round `t`, with `N = 2 ^ j`. For `t < 2 * N`, even `t` gives `send (N - t / 2)` and odd `t` gives `gather (N - t / 2)`, so gather slots run from depth `N` down to depth `1`. At `t = 2 * N` the round is `decideRoot`. For `2 * N < t < castLen j`, with `u = t - (2 * N + 1)`, even `u` gives `send (u / 2 + 1)` and odd `u` gives `receive (u / 2 + 1)`, so broadcast slots run from depth `1` up to depth `N`. For `t ≥ castLen j` the round is `stop`. -/
def castRound (j t : ℕ) : CastRound :=
  let N := 2 ^ j
  if t < 2 * N then
    if t % 2 = 0 then .send (N - t / 2) else .gather (N - t / 2)
  else if t = 2 * N then .decideRoot
  else if t < castLen j then
    let u := t - (2 * N + 1)
    if u % 2 = 0 then .send (u / 2 + 1) else .receive (u / 2 + 1)
  else .stop

/-- The local rule for scale `j`, as a function of the degree bound `D`, the degree (unused), the reverse-port function `rev`, the robot's own light `l` and the multiset `co` of co-located lights. It decodes the tick and state from `l.reg` with `castStateOf` and the `(depth, parent port)` pair with `castDepthPort`, then dispatches on `castRound j tick`. In a `send d` round a robot whose decoded depth is `d` leaves through its parent port `p` and records `rev p` as its entry port; other robots stay. In a `gather d` round a robot with an entry port leaves through it; a robot with no entry port whose depth plus one is `d` sets `count` to `co.card` and clears `acc` if any co-located light has `acc = false`, and otherwise stays. In `decideRoot` a robot of depth `0` sets `ok` to its `acc`. In a `receive` round a robot with an entry port leaves through it and sets `ok` according as some co-located light has no entry port and `ok = true`; other robots stay. In `stop` the light and action are unchanged. -/
def castRule (j : ℕ) : TRule 1 :=
  fun D _ rev l co =>
    let code := Nat.unpair l.reg
    let tick := (Nat.unpair code.2).1
    let s := castStateOf l.reg
    let dp := castDepthPort code.1
    let next := fun (a : CastState) (e : Option (Fin D)) =>
      { phaseLight D (castReg code.1 (tick + 1) a) l.label with mem := ⟨e, 0⟩ }
    match castRound j tick with
    | .send d =>
      match dp with
      | some (depth, port) =>
        match castPort D port with
        | some p => if depth = d then (next s (some (rev p)), .leave p)
                    else (next s none, .stay)
        | none => (next s none, .stay)
      | none => (next s none, .stay)
    | .gather d =>
      match l.mem.entry with
      | some q => (next s none, .leave q)
      | none =>
        if dp.map (fun p => p.1 + 1) = some d then
          let bad := co.filter (fun a => (castStateOf a.reg).acc = false)
          (next {s with acc := s.acc && decide (bad.card = 0), count := co.card} none, .stay)
        else (next s none, .stay)
    | .decideRoot =>
      (next (if dp.map Prod.fst = some 0 then {s with ok := s.acc} else s) none, .stay)
    | .receive _ =>
      match l.mem.entry with
      | some q =>
        let good := co.filter (fun a => a.mem.entry = none ∧ (castStateOf a.reg).ok = true)
        (next {s with ok := decide (0 < good.card)} none, .leave q)
      | none => (next s none, .stay)
    | .stop => (l, .stay)

/-- The depth stored in the build data `dat`, as an `Option ℕ`: `dat.map (fun x => x.2.1)`, so it is `none` when `dat` is `none` and the depth component of the triple otherwise. -/
def castDepth {D : ℕ} (dat : EpData D) : Option ℕ := dat.map (fun x => x.2.1)

/-- The parent port stored in the build data `dat`, as an `Option (Fin D)`: `dat.bind (fun x => x.2.2)`, so it is `none` when `dat` is `none` or when the stored parent port is `none`. -/
def castPar {D : ℕ} (dat : EpData D) : Option (Fin D) := dat.bind (fun x => x.2.2)

/-- The set of children of `i` in the tree described by `dat` over the instance `w` with home positions `home`: all `a` such that `castPar (dat a)` is `some q` for a port `q` whose neighbour of `home a` is `home i`, i.e. `w.G.nbr (home a) q = home i`. -/
def castChildren (w : GraphAgentInstance) {k : ℕ} (home : Fin k → Fin w.n)
    (dat : Fin k → EpData w.D) (i : Fin k) : Finset (Fin k) :=
  Finset.univ.filter fun a => ∃ q, castPar (dat a) = some q ∧ w.G.nbr (home a) q = home i

/-- The gather update for robot `i` at depth parameter `d`: when `castDepth (dat i)` mapped by successor is `some d`, that is `i` is a parent of depth `d - 1` in this slot, it keeps `s i` except that `acc` is also required to hold `(s a).acc = true` for every `a ∈ castChildren w home dat i` and `count` becomes the cardinality of `castChildren w home dat i`; otherwise it returns `s i` unchanged. -/
def castUp (w : GraphAgentInstance) {k : ℕ} (home : Fin k → Fin w.n)
    (dat : Fin k → EpData w.D) (d : ℕ) (s : Fin k → CastState) (i : Fin k) : CastState :=
  if (castDepth (dat i)).map (· + 1) = some d then
    {s i with acc := (s i).acc && decide (∀ a ∈ castChildren w home dat i, (s a).acc = true)
              count := (castChildren w home dat i).card}
  else s i

/-- The root decision update for robot `i`: when `castDepth (dat i) = some 0`, it returns `s i` with `ok` replaced by `(s i).acc`; otherwise it returns `s i` unchanged. -/
def castRoot {k D : ℕ} (dat : Fin k → EpData D) (s : Fin k → CastState) (i : Fin k) :
    CastState :=
  if castDepth (dat i) = some 0 then {s i with ok := (s i).acc} else s i

/-- The broadcast update for robot `i` at depth `d`: when `castDepth (dat i) = some d` and `castPar (dat i)` is `some q`, it returns `s i` with `ok` replaced by the decision that some `a` satisfies `home a = w.G.nbr (home i) q` and `(s a).ok = true`, i.e. the parent reached through `q` reports `ok`; when the depth does not match or there is no parent port, it returns `s i` unchanged. -/
def castDown (w : GraphAgentInstance) {k : ℕ} (home : Fin k → Fin w.n)
    (dat : Fin k → EpData w.D) (d : ℕ) (s : Fin k → CastState) (i : Fin k) : CastState :=
  if castDepth (dat i) = some d then
    match castPar (dat i) with
    | some q =>
      {s i with ok := decide (∃ a, home a = w.G.nbr (home i) q ∧ (s a).ok = true)}
    | none => s i
  else s i

/-- States that the run `R` under `castRule j` is in the expected verify-phase frame at round `t`: for every robot `i`, its light `R.lt t i` is `castLight (dat i) t (s i) (some (R.lab i)) (e i)`, where `dat i` is its build data, `s i` its `CastState`, `R.lab i` its label and `e i` its entry port. -/
def CastFrame {w : GraphAgentInstance} {k j : ℕ} (R : PhaseRun (castRule j) w k)
    (dat : Fin k → EpData w.D) (t : ℕ) (s : Fin k → CastState) (e : Fin k → Option (Fin w.D)) :
    Prop :=
  ∀ i, R.lt t i = castLight (dat i) t (s i) (some (R.lab i)) (e i)

/-- Splits one `Nat.unpair` of a register built by `castReg tree t s`: the result is `(tree, Nat.pair t (Nat.pair s.count (Nat.pair s.ok.toNat s.acc.toNat)))`, exposing the build code `tree` and leaving the counter `t` and the fields `count`, `ok` and `acc` of `s` packed in the second component. -/
private theorem castSlotRegSplit (tree t : ℕ) (s : CastState) :
    Nat.unpair (castReg tree t s) =
      (tree, Nat.pair t (Nat.pair s.count (Nat.pair s.ok.toNat s.acc.toNat))) := by
  simp [castReg, Nat.unpair_pair]

/-- Decoding the register `castReg tree t s` with `castStateOf` recovers the state `s`: the build code `tree` and counter `t` are discarded, and the `acc`, `count` and `ok` fields packed by `castReg` are returned unchanged. -/
private theorem castSlotDecodeState (tree t : ℕ) (s : CastState) :
    castStateOf (castReg tree t s) = s := by
  rcases s with ⟨acc, count, ok⟩
  cases acc <;> cases ok <;>
    simp only [castStateOf, castReg, Nat.unpair_pair] <;> rfl

/-- Encodes an optional parent port as a natural number: `none` becomes `0`, and `some q` becomes `q.val + 1`. This is the numbering inverted by `castPort D` in `castSlotDecodePort`. -/
def castSlotPortNum {D : ℕ} : Option (Fin D) → ℕ
  | none => 0
  | some q => q.val + 1

/-- Decoding the number `castSlotPortNum p` with `castPort D` recovers `p`: `none` is encoded as `0` and decoded back to `none`, and `some q` is encoded as `q.val + 1`, which is below `D + 1` by `q.isLt` and decodes to `q`. -/
private theorem castSlotDecodePort {D : ℕ} (p : Option (Fin D)) :
    castPort D (castSlotPortNum p) = p := by
  cases p with
  | none => rfl
  | some q => simp [castSlotPortNum, castPort, q.isLt]

/-- The build code of no data, `epCode (none : EpData D)`, is `0`, so decoding it with `castDepthPort` gives `none`: no depth or parent-port pair is present. -/
private theorem castSlotNoData {D : ℕ} :
    castDepthPort (epCode (none : EpData D)) = none := rfl

/-- Decoding the build code of the build data `some (L, d, p)` with `castDepthPort` gives `some (d, castSlotPortNum p)`: the depth `d` is recovered, the leader label `L` is discarded, and the parent port `p` is returned in the `castSlotPortNum` numbering. -/
private theorem castSlotTreeFields {D : ℕ} (L d : ℕ) (p : Option (Fin D)) :
    castDepthPort (epCode (some (L, d, p))) = some (d, castSlotPortNum p) := by
  cases p <;> simp [castDepthPort, epCode, castSlotPortNum, Nat.unpair_pair]

/-- Decoding the parent-port component of `castDepthPort (epCode dat)` with `castPort D` recovers `castPar dat`: for `dat = none` both sides are `none`, and for `dat = some (L, d, p)` the result follows from `castSlotTreeFields` and `castSlotDecodePort`. -/
private theorem castSlotDecodePar {D : ℕ} (dat : EpData D) :
    (castDepthPort (epCode dat)).bind (fun x => castPort D x.2) = castPar dat := by
  rcases dat with _ | ⟨L, d, p⟩
  · rfl
  · rw [castSlotTreeFields]
    exact castSlotDecodePort p

/-- Taking the first component of `castDepthPort (epCode dat)` recovers `castDepth dat`: for `dat = none` both sides are `none`, and for `dat = some (L, d, p)` the first component is `d` by `castSlotTreeFields`. -/
private theorem castSlotDecodeDepth {D : ℕ} (dat : EpData D) :
    (castDepthPort (epCode dat)).map Prod.fst = castDepth dat := by
  rcases dat with _ | ⟨L, d, p⟩
  · rfl
  · rw [castSlotTreeFields]
    rfl

/-- Adding one to the first component of `castDepthPort (epCode dat)` agrees with adding one to `castDepth dat`: for `dat = none` both sides are `none`, and for `dat = some (L, d, p)` this follows from `castSlotTreeFields`. -/
private theorem castSlotDecodeSuccDepth {D : ℕ} (dat : EpData D) :
    (castDepthPort (epCode dat)).map (fun p => p.1 + 1) =
      (castDepth dat).map (· + 1) := by
  rcases dat with _ | ⟨L, d, p⟩
  · rfl
  · rw [castSlotTreeFields]
    rfl

/-- At round `0` with state `⟨f, 0, false⟩`, label `some lab` and no entry port, the verify-phase light `castLight dat 0 ⟨f, 0, false⟩ (some lab) none` is exactly the check-phase light `phaseLight D (chkCode dat f) (some lab)`: the initial verify register is the check code, with count `0` and `ok = false`. -/
theorem cast_initial_light {D : ℕ} (dat : EpData D) (f : Bool) (lab : ℕ) :
    castLight dat 0 ⟨f, 0, false⟩ (some lab) none =
      phaseLight D (chkCode dat f) (some lab) := by
  cases f <;> rfl

/-- Reading a verify-phase light with `castOut D` gives its output from the decoded state: when `s.ok` is true it returns `some (castPar dat, s.count)`, the parent port of `dat` together with the stored count, and when `s.ok` is false it returns `none`, regardless of `t`, `lab` and `e`. -/
theorem cast_out_light {D : ℕ} (dat : EpData D) (t : ℕ)
    (s : CastState) (lab : Option ℕ) (e : Option (Fin D)) :
    castOut D (castLight dat t s lab e) =
      (if s.ok then some (castPar dat, s.count) else none) := by
  simp only [castOut, castLight, phaseLight, castSlotRegSplit, castSlotDecodeState,
    castSlotDecodePar]

/-- The port to visit in a cast slot for depth `d`: if `castDepth dat = some d` then the parent port `castPar dat` (possibly `none` at a root), otherwise `none`, meaning this robot is not at depth `d` in this slot. -/
def castSlotVisit {D : ℕ} (dat : EpData D) (d : ℕ) : Option (Fin D) :=
  if castDepth dat = some d then castPar dat else none

/-- `castSlotVisit dat d = some q` holds exactly when both `castDepth dat = some d` and `castPar dat = some q`: a definite visit requires the robot to be at depth `d` and to have a parent port, which is then `q`. -/
private theorem castSlotVisitSome {D d : ℕ} {dat : EpData D} {q : Fin D} :
    castSlotVisit dat d = some q ↔ castDepth dat = some d ∧ castPar dat = some q := by
  by_cases h : castDepth dat = some d <;> simp [castSlotVisit, h]

private theorem castSlotEarlierIdle {D d : ℕ} {dat : EpData D}
    (h : (castDepth dat).map (· + 1) = some d) : castSlotVisit dat d = none := by
  have hn : castDepth dat ≠ some d := by
    intro he
    rw [he] at h
    simp at h
  simp [castSlotVisit, hn]

private theorem castSlotParentFacts {w : GraphAgentInstance} {k : ℕ}
    {home : Fin k → Fin w.n} {lab : Fin k → ℕ} {dat : Fin k → EpData w.D}
    (hinv : EpInv w home lab dat) {i : Fin k} {q : Fin w.D}
    (hq : castPar (dat i) = some q) :
    q.val < w.G.degree (home i) ∧
      ∃ a, home a = w.G.nbr (home i) q ∧
        (castDepth (dat a)).map (· + 1) = castDepth (dat i) := by
  rcases hi : dat i with _ | ⟨L, dep, p⟩
  · simp [castPar, hi] at hq
  · have hp : p = some q := by simpa [castPar, hi] using hq
    obtain ⟨hr, -, hpar⟩ := hinv i L dep p hi
    obtain ⟨hv, a, ha, p', ha'⟩ := hpar q hp
    have hdep : dep ≠ 0 := by
      intro hz
      rw [hr.mpr hz] at hp
      cases hp
    have hs : dep - 1 + 1 = dep := by omega
    exact ⟨hv, a, ha, by simp [castDepth, ha', hs]⟩

private theorem castSlotPositivePort {w : GraphAgentInstance} {k d : ℕ}
    {home : Fin k → Fin w.n} {lab : Fin k → ℕ} {dat : Fin k → EpData w.D}
    (hinv : EpInv w home lab dat) (hd : 0 < d) {i : Fin k}
    (hi : castDepth (dat i) = some d) : ∃ q, castPar (dat i) = some q := by
  rcases hdat : dat i with _ | ⟨L, dep, p⟩
  · simp [castDepth, hdat] at hi
  · have he : dep = d := by simpa [castDepth, hdat] using hi
    cases p with
    | none =>
      have hz := (hinv i L dep none hdat).1.mp rfl
      omega
    | some q => exact ⟨q, by simp [castPar]⟩

def castSlotEntry (w : GraphAgentInstance) {k : ℕ} (home : Fin k → Fin w.n)
    (dat : Fin k → EpData w.D) (d : ℕ) (i : Fin k) : Option (Fin w.D) :=
  (castSlotVisit (dat i) d).map (w.G.rev (home i))

def castSlotPosition (w : GraphAgentInstance) {k : ℕ} (home : Fin k → Fin w.n)
    (dat : Fin k → EpData w.D) (d : ℕ) (i : Fin k) : Fin w.n :=
  match castSlotVisit (dat i) d with
  | none => home i
  | some q => w.G.nbr (home i) q

private theorem castSlotSendRule {D deg j t d : ℕ} {rev : Fin D → Fin D}
    {dat : EpData D} {s : CastState} {lab : Option ℕ} {e : Option (Fin D)}
    {co : Multiset (TMem 1 D)} (h : castRound j t = .send d) :
    castRule j D deg rev (castLight dat t s lab e) co =
      (castLight dat (t + 1) s lab ((castSlotVisit dat d).map rev),
        match castSlotVisit dat d with
        | none => .stay
        | some q => .leave q) := by
  rcases dat with _ | ⟨L, dep, p⟩
  · simp [castRule, castLight, phaseLight, castSlotRegSplit, Nat.unpair_pair,
      castSlotDecodeState, castSlotNoData, castSlotVisit, castDepth, h]
  · cases p <;> by_cases he : dep = d <;>
      simp [castRule, castLight, phaseLight, castSlotRegSplit, Nat.unpair_pair,
        castSlotDecodeState, castSlotTreeFields, castSlotDecodePort, castSlotVisit,
        castDepth, castPar, h, he]

private theorem castSlotSend {w : GraphAgentInstance} {k j t d : ℕ}
    (R : PhaseRun (castRule j) w k) (dat : Fin k → EpData w.D) (s : Fin k → CastState)
    (hh : R.pos t = R.pos 0) (hs : CastFrame R dat t s (fun _ => none))
    (h : castRound j t = .send d) :
    R.pos (t + 1) = castSlotPosition w (R.pos 0) dat d ∧
      CastFrame R dat (t + 1) s (castSlotEntry w (R.pos 0) dat d) := by
  have hnext (i : Fin k) :
      R.pos (t + 1) i = castSlotPosition w (R.pos 0) dat d i ∧
        R.lt (t + 1) i = castLight (dat i) (t + 1) (s i) (some (R.lab i))
          (castSlotEntry w (R.pos 0) dat d i) := by
    have hi := R.hstep t i
    rw [hs i, castSlotSendRule h, hh] at hi
    refine ⟨hi.1.trans ?_, hi.2⟩
    cases hv : castSlotVisit (dat i) d <;> simp [hv, castSlotPosition, tStepTo]
  exact ⟨funext fun i => (hnext i).1, fun i => (hnext i).2⟩

private theorem castSlotFinish {w : GraphAgentInstance} {k j t d : ℕ}
    (R : PhaseRun (castRule j) w k) (dat : Fin k → EpData w.D) (s sf : Fin k → CastState)
    (hinv : EpInv w (R.pos 0) R.lab dat)
    (hp : R.pos (t + 1) = castSlotPosition w (R.pos 0) dat d)
    (hl : CastFrame R dat (t + 1) s (castSlotEntry w (R.pos 0) dat d))
    (hrule : ∀ i, castRule j w.D (w.G.degree (R.pos (t + 1) i)) (w.G.rev (R.pos (t + 1) i))
        (castLight (dat i) (t + 1) (s i) (some (R.lab i)) (castSlotEntry w (R.pos 0) dat d i))
        (tCoLights (R.pos (t + 1)) (R.lt (t + 1)) i) =
      (castLight (dat i) (t + 2) (sf i) (some (R.lab i)) none,
        match castSlotEntry w (R.pos 0) dat d i with
        | none => .stay
        | some q => .leave q)) :
    R.pos (t + 2) = R.pos 0 ∧ CastFrame R dat (t + 2) sf (fun _ => none) := by
  have hnext (i : Fin k) :
      R.pos (t + 2) i = R.pos 0 i ∧
        R.lt (t + 2) i = castLight (dat i) (t + 2) (sf i) (some (R.lab i)) none := by
    have hi := R.hstep (t + 1) i
    rw [hl i, hrule i] at hi
    refine ⟨hi.1.trans ?_, hi.2⟩
    rw [hp]
    cases hv : castSlotVisit (dat i) d with
    | none => simp [castSlotPosition, castSlotEntry, hv, tStepTo]
    | some q =>
      have hq := (castSlotParentFacts hinv (castSlotVisitSome.mp hv).2).1
      simpa [castSlotPosition, castSlotEntry, hv, tStepTo] using
        w.G.rev_spec (R.pos 0 i) q hq
  exact ⟨funext fun i => (hnext i).1, fun i => (hnext i).2⟩

private theorem castSlotChildSet {w : GraphAgentInstance} {k d : ℕ}
    {home : Fin k → Fin w.n} {lab : Fin k → ℕ} {dat : Fin k → EpData w.D}
    (hinv : EpInv w home lab dat) (hinj : Function.Injective home) {i : Fin k}
    (hi : (castDepth (dat i)).map (· + 1) = some d) :
    (Finset.univ.filter fun a => a ≠ i ∧
      castSlotPosition w home dat d a = castSlotPosition w home dat d i) =
        castChildren w home dat i := by
  have hidle := castSlotEarlierIdle hi
  ext a
  simp only [castChildren, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, hpos⟩
    cases hv : castSlotVisit (dat a) d with
    | none =>
      have he : home a = home i := by simpa [castSlotPosition, hv, hidle] using hpos
      exact (hne (hinj he)).elim
    | some q =>
      exact ⟨q, (castSlotVisitSome.mp hv).2,
        by simpa [castSlotPosition, hv, hidle] using hpos⟩
  · rintro ⟨q, hq, hpos⟩
    obtain ⟨-, b, hb, hdep⟩ := castSlotParentFacts hinv hq
    have hbi : b = i := hinj (hb.trans hpos)
    rw [hbi, hi] at hdep
    have hv := castSlotVisitSome.mpr ⟨hdep.symm, hq⟩
    have hne : a ≠ i := by
      intro he
      subst a
      rw [hidle] at hv
      cases hv
    exact ⟨hne, by simp [castSlotPosition, hv, hidle, hpos]⟩

private theorem castSlotFilterPositive {α : Type*} (m : Multiset α) (p : α → Prop)
    [DecidablePred p] :
    0 < (m.filter p).card ↔ ∃ a ∈ m, p a := by
  simp only [Multiset.card_pos_iff_exists_mem, Multiset.mem_filter]

private theorem castSlotGatherTest {w : GraphAgentInstance} {k j t d : ℕ}
    {R : PhaseRun (castRule j) w k} {dat : Fin k → EpData w.D} {s : Fin k → CastState}
    (hl : CastFrame R dat (t + 1) s (castSlotEntry w (R.pos 0) dat d)) {i : Fin k}
    (hc : tCoLights (R.pos (t + 1)) (R.lt (t + 1)) i =
      (castChildren w (R.pos 0) dat i).val.map (R.lt (t + 1))) :
    ((tCoLights (R.pos (t + 1)) (R.lt (t + 1)) i).filter
      (fun a => (castStateOf a.reg).acc = false)).card = 0 ↔
        ∀ a ∈ castChildren w (R.pos 0) dat i, (s a).acc = true := by
  have hbad := castSlotFilterPositive (tCoLights (R.pos (t + 1)) (R.lt (t + 1)) i)
    (fun a => (castStateOf a.reg).acc = false)
  constructor
  · intro hz a ha
    cases hs : (s a).acc with
    | true => rfl
    | false =>
      have hm : R.lt (t + 1) a ∈ tCoLights (R.pos (t + 1)) (R.lt (t + 1)) i := by
        rw [hc, Multiset.mem_map]
        exact ⟨a, ha, rfl⟩
      have hpos := hbad.mpr ⟨_, hm, by
        simp [hl a, castLight, phaseLight, castSlotDecodeState, hs]⟩
      omega
  · intro hall
    by_contra hn
    have hpos : 0 < ((tCoLights (R.pos (t + 1)) (R.lt (t + 1)) i).filter
        (fun a => (castStateOf a.reg).acc = false)).card := by omega
    obtain ⟨l, hm, hfalse⟩ := hbad.mp hpos
    rw [hc, Multiset.mem_map] at hm
    obtain ⟨a, ha, rfl⟩ := hm
    simp [hl a, castLight, phaseLight, castSlotDecodeState, hall a ha] at hfalse

private theorem castSlotGatherRule {D deg j t d : ℕ} {rev : Fin D → Fin D}
    {dat : EpData D} {s : CastState} {lab : Option ℕ} {e : Option (Fin D)}
    {co : Multiset (TMem 1 D)} (h : castRound j t = .gather d) :
    castRule j D deg rev (castLight dat t s lab e) co =
      (castLight dat (t + 1)
        (match e with
        | some _ => s
        | none =>
          if (castDepth dat).map (· + 1) = some d then
            {s with acc := s.acc &&
                decide ((co.filter (fun a => (castStateOf a.reg).acc = false)).card = 0)
                    count := co.card}
          else s) lab none,
        match e with
        | none => .stay
        | some q => .leave q) := by
  cases e with
  | none =>
    by_cases he : (castDepth dat).map (· + 1) = some d <;>
      simp [castRule, castLight, phaseLight, castSlotRegSplit, Nat.unpair_pair,
        castSlotDecodeState, castSlotDecodeSuccDepth, h, he]
  | some q =>
    simp [castRule, castLight, phaseLight, castSlotRegSplit, Nat.unpair_pair,
      castSlotDecodeState, h]

theorem cast_gather_slot {w : GraphAgentInstance} {k j t d : ℕ}
    (R : PhaseRun (castRule j) w k) (dat : Fin k → EpData w.D) (s : Fin k → CastState)
    (hbij : Function.Bijective (R.pos 0)) (hinv : EpInv w (R.pos 0) R.lab dat)
    (hh : R.pos t = R.pos 0) (hs : CastFrame R dat t s (fun _ => none))
    (hd : 0 < d) (hstart : castRound j t = .send d)
    (hfinish : castRound j (t + 1) = .gather d) :
    (∃ e, CastFrame R dat (t + 1) s e) ∧
      R.pos (t + 2) = R.pos 0 ∧
      CastFrame R dat (t + 2) (castUp w (R.pos 0) dat d s) (fun _ => none) := by
  obtain ⟨level, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  obtain ⟨hp, hl⟩ := castSlotSend R dat s hh hs hstart
  refine ⟨⟨_, hl⟩, castSlotFinish R dat s _ hinv hp hl ?_⟩
  intro i
  rw [castSlotGatherRule hfinish]
  cases hv : castSlotVisit (dat i) level.succ with
  | some q =>
    have he : castSlotEntry w (R.pos 0) dat level.succ i = some (w.G.rev (R.pos 0 i) q) := by
      simp [castSlotEntry, hv]
    have hdepth := (castSlotVisitSome.mp hv).1
    have hn : (castDepth (dat i)).map (· + 1) ≠ some level.succ := by
      intro h
      simp [hdepth] at h
    simp [he, castUp, hn]
  | none =>
    have he : castSlotEntry w (R.pos 0) dat level.succ i = none := by simp [castSlotEntry, hv]
    by_cases hi : (castDepth (dat i)).map (· + 1) = some level.succ
    · have hc : tCoLights (R.pos (t + 1)) (R.lt (t + 1)) i =
          (castChildren w (R.pos 0) dat i).val.map (R.lt (t + 1)) := by
        unfold tCoLights
        rw [hp, castSlotChildSet hinv hbij.1 hi]
      have hcard : (tCoLights (R.pos (t + 1)) (R.lt (t + 1)) i).card =
          (castChildren w (R.pos 0) dat i).card := by
        rw [hc, Multiset.card_map, Finset.card_def]
      have htest := castSlotGatherTest hl hc
      simp only [he, castUp, hi, ite_true, hcard, Bool.decide_congr htest]
    · simp [he, castUp, hi]

private theorem castSlotRootRule {D deg j t : ℕ} {rev : Fin D → Fin D}
    {dat : EpData D} {s : CastState} {lab : Option ℕ} {e : Option (Fin D)}
    {co : Multiset (TMem 1 D)} (h : castRound j t = .decideRoot) :
    castRule j D deg rev (castLight dat t s lab e) co =
      (castLight dat (t + 1)
        (if castDepth dat = some 0 then {s with ok := s.acc} else s) lab none, .stay) := by
  simp [castRule, castLight, phaseLight, castSlotRegSplit, Nat.unpair_pair,
    castSlotDecodeState, castSlotDecodeDepth, h]

theorem cast_root_step {w : GraphAgentInstance} {k j : ℕ}
    (R : PhaseRun (castRule j) w k) (dat : Fin k → EpData w.D) (s : Fin k → CastState)
    (hh : R.pos (2 * 2 ^ j) = R.pos 0)
    (hs : CastFrame R dat (2 * 2 ^ j) s (fun _ => none)) :
    R.pos (2 * 2 ^ j + 1) = R.pos 0 ∧
      CastFrame R dat (2 * 2 ^ j + 1) (castRoot dat s) (fun _ => none) := by
  have hroot : castRound j (2 * 2 ^ j) = .decideRoot := by simp [castRound]
  have hnext (i : Fin k) :
      R.pos (2 * 2 ^ j + 1) i = R.pos 0 i ∧
        R.lt (2 * 2 ^ j + 1) i =
          castLight (dat i) (2 * 2 ^ j + 1) (castRoot dat s i) (some (R.lab i)) none := by
    have hi := R.hstep (2 * 2 ^ j) i
    rw [hs i, castSlotRootRule hroot] at hi
    exact ⟨hi.1.trans (congrFun hh i), hi.2⟩
  exact ⟨funext fun i => (hnext i).1, fun i => (hnext i).2⟩

private theorem castSlotCoMem {n k : ℕ} {α : Type*} {pos : Fin k → Fin n}
    {lt : Fin k → α} {i : Fin k} {l : α} :
    l ∈ tCoLights pos lt i ↔ ∃ a, a ≠ i ∧ pos a = pos i ∧ lt a = l := by
  unfold tCoLights
  rw [Multiset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    change a ∈ Finset.univ.filter (fun b => b ≠ i ∧ pos b = pos i) at ha
    have he : a ≠ i ∧ pos a = pos i := by simpa using ha
    exact ⟨a, he.1, he.2, rfl⟩
  · rintro ⟨a, hne, hp, rfl⟩
    refine ⟨a, ?_, rfl⟩
    change a ∈ Finset.univ.filter (fun b => b ≠ i ∧ pos b = pos i)
    simp [hne, hp]

private theorem castSlotReceiveTest {w : GraphAgentInstance} {k j t d : ℕ}
    {R : PhaseRun (castRule j) w k} {dat : Fin k → EpData w.D} {s : Fin k → CastState}
    (hbij : Function.Bijective (R.pos 0)) (hinv : EpInv w (R.pos 0) R.lab dat)
    (hp : R.pos (t + 1) = castSlotPosition w (R.pos 0) dat d)
    (hl : CastFrame R dat (t + 1) s (castSlotEntry w (R.pos 0) dat d))
    {i : Fin k} {q : Fin w.D} (hv : castSlotVisit (dat i) d = some q) :
    0 < ((tCoLights (R.pos (t + 1)) (R.lt (t + 1)) i).filter
      (fun a => a.mem.entry = none ∧ (castStateOf a.reg).ok = true)).card ↔
        ∃ a, R.pos 0 a = w.G.nbr (R.pos 0 i) q ∧ (s a).ok = true := by
  rw [castSlotFilterPositive]
  have hi : R.pos (t + 1) i = w.G.nbr (R.pos 0 i) q := by
    rw [hp]
    simp [castSlotPosition, hv]
  constructor
  · rintro ⟨l, hm, hentry, hok⟩
    obtain ⟨a, -, ha, rfl⟩ := castSlotCoMem.mp hm
    have haIdle : castSlotVisit (dat a) d = none := by
      cases h : castSlotVisit (dat a) d with
      | none => rfl
      | some p => simp [hl a, castLight, phaseLight, castSlotEntry, h] at hentry
    rw [hi, hp] at ha
    exact ⟨a, by simpa [castSlotPosition, haIdle] using ha,
      by simpa [hl a, castLight, phaseLight, castSlotDecodeState] using hok⟩
  · rintro ⟨a, ha, hok⟩
    obtain ⟨hdepth, hq⟩ := castSlotVisitSome.mp hv
    obtain ⟨-, b, hb, hdep⟩ := castSlotParentFacts hinv hq
    have hba : b = a := hbij.1 (hb.trans ha.symm)
    rw [hba, hdepth] at hdep
    have haIdle := castSlotEarlierIdle hdep
    have hne : a ≠ i := by
      intro he
      rw [he, hv] at haIdle
      cases haIdle
    have hco : R.pos (t + 1) a = R.pos (t + 1) i := by
      rw [hi, hp]
      simpa [castSlotPosition, haIdle] using ha
    refine ⟨R.lt (t + 1) a, castSlotCoMem.mpr ⟨a, hne, hco, rfl⟩, ?_, ?_⟩
    · simp [hl a, castLight, phaseLight, castSlotEntry, haIdle]
    · simp [hl a, castLight, phaseLight, castSlotDecodeState, hok]

private theorem castSlotReceiveRule {D deg j t d : ℕ} {rev : Fin D → Fin D}
    {dat : EpData D} {s : CastState} {lab : Option ℕ} {e : Option (Fin D)}
    {co : Multiset (TMem 1 D)} (h : castRound j t = .receive d) :
    castRule j D deg rev (castLight dat t s lab e) co =
      (castLight dat (t + 1)
        (match e with
        | none => s
        | some _ =>
          {s with ok := decide (0 < (co.filter
            (fun a => a.mem.entry = none ∧ (castStateOf a.reg).ok = true)).card)}) lab none,
        match e with
        | none => .stay
        | some q => .leave q) := by
  cases e <;> simp [castRule, castLight, phaseLight, castSlotRegSplit, Nat.unpair_pair,
    castSlotDecodeState, h]

theorem cast_broadcast_slot {w : GraphAgentInstance} {k j t d : ℕ}
    (R : PhaseRun (castRule j) w k) (dat : Fin k → EpData w.D) (s : Fin k → CastState)
    (hbij : Function.Bijective (R.pos 0)) (hinv : EpInv w (R.pos 0) R.lab dat)
    (hh : R.pos t = R.pos 0) (hs : CastFrame R dat t s (fun _ => none))
    (hd : 0 < d) (hstart : castRound j t = .send d)
    (hfinish : castRound j (t + 1) = .receive d) :
    (∃ e, CastFrame R dat (t + 1) s e) ∧
      R.pos (t + 2) = R.pos 0 ∧
      CastFrame R dat (t + 2) (castDown w (R.pos 0) dat d s) (fun _ => none) := by
  obtain ⟨hp, hl⟩ := castSlotSend R dat s hh hs hstart
  refine ⟨⟨_, hl⟩, castSlotFinish R dat s _ hinv hp hl ?_⟩
  intro i
  rw [castSlotReceiveRule hfinish]
  cases hv : castSlotVisit (dat i) d with
  | none =>
    have he : castSlotEntry w (R.pos 0) dat d i = none := by simp [castSlotEntry, hv]
    have hn : castDepth (dat i) ≠ some d := by
      intro h
      obtain ⟨q, hq⟩ := castSlotPositivePort hinv hd h
      have hv' := castSlotVisitSome.mpr ⟨h, hq⟩
      rw [hv] at hv'
      cases hv'
    simp [he, castDown, hn]
  | some q =>
    have he : castSlotEntry w (R.pos 0) dat d i = some (w.G.rev (R.pos 0 i) q) := by
      simp [castSlotEntry, hv]
    obtain ⟨hdepth, hq⟩ := castSlotVisitSome.mp hv
    have htest := castSlotReceiveTest hbij hinv hp hl hv
    by_cases ha : ∃ a, R.pos 0 a = w.G.nbr (R.pos 0 i) q ∧ (s a).ok = true
    · have hg := htest.mpr ha
      simp [he, castDown, hdepth, hq, hg, ha]
    · have hg : ¬ 0 < ((tCoLights (R.pos (t + 1)) (R.lt (t + 1)) i).filter
          (fun a => a.mem.entry = none ∧ (castStateOf a.reg).ok = true)).card :=
        fun hh' => ha (htest.mp hh')
      simp [he, castDown, hdepth, hq, hg, ha]

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleCastSlot
