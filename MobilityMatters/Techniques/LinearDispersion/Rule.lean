module

public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Nat.Size
public import MobilityMatters.Techniques.LinearDispersion.AsyncLinearTimeSpec

@[expose] public section

/-!
# Rooted asynchronous dispersion in `O(k)` epochs: the rule

A concrete index-free rule `rootedRule : ARule rootedDs` for rooted dispersion under fair SSYNC
with atomic Look-Compute-Move, after [Pattanayak2025OptimalAsync] Algorithm 5 (`RootedAsync`), with
its parts `DFS_P1Tree` (Alg. 2), `Can_Vacate` (Alg. 3), `Parallel_Probe` (Alg. 4) and `Retrace`
(Alg. 6).  Nothing about runs is proved here; the file defines the rule, its light encoding and
the inductive register bound.

## The algorithm (as defined here)

* **Start.** All `k` agents stand on the root with the light `rootedInit`.  At its first
  activation an agent counts the team (`kk = 1 + |others|`: nobody leaves before everybody has
  counted), the minimum label settles at the root, the others become *unsettled members* of
  the group.
* **The group** (unsettled agents and *helpers*, i.e. settled agents travelling with it) carries
  a replicated context: size `gsz`, owner label `head` of the current node, `mode`.  It advances
  through barrier stages `ARR → RDY → OUT → RET → DEC → (move | ARR)`; a member leaves a stage only
  when every member is present in that stage or the next one, so the activated agents of a round
  that read the same snapshot compute the same thing, and later ones see a stable input.
* **Parallel probe** (Alg. 4).  The ports of the head are scanned in the order
  `[0] ++ R0 ++ rest` (`probeOrder`; `R0`: ports whose far end is entered by its port 0), resumed
  from the owner's pointer `ptr`; member of rank `i` probes entry `ptr + i`.  A scout stops at a
  settled agent (rule R1) or follows at most two *port-1 steps* (`f`-steps: port `0`, or port `1`
  when port `0` is a loop) to an occupied node (R3a/R3c), then walks back.  At the head the
  answer is resolved against the helpers' anchor records `(fLab, aPort)` (R3a-i, R3c-ii(α)).
* **DFS** (Alg. 2, Alg. 5).  The first unvisited entry is taken forward and the minimum-label
  unsettled member settles there (it becomes settled in the very activation in which it moves);
  if the scan is exhausted the group backtracks along the owner's parent port.
* **Vacating** (Alg. 3).  At the *first* departure from a non-root node `x`, its owner joins the
  group as a helper iff `depth x + eh x ≤ 2`, where `depth x` is the length of the `f`-chain of
  `x` to an occupied node and `eh x` the height of the helpers anchored (transitively) at `x`,
  plus one when `x` may still acquire dependants (`opn`).  This keeps every helper within two
  `f`-steps of an occupied node, which is what the probe needs.
* **Retrace** (Alg. 6).  When the last unsettled agent settles, the helpers walk the DFS tree in
  reverse (`last` child pointer, `sib` previous-sibling pointer) and each drops off at its home.

## Deviations from the paper / the Rust reference (`ccm-algorithms/src/rooted_async`)

* No lead agent and no writes into other agents' lights: every member computes the group's
  decisions from the multiset at the node (decisions are deterministic functions of it); the
  owner of the head acknowledges a decision by flipping its `tick`.
* No `partiallyVisited` / reconfiguration (P1Tree): vacating is decided by the anchor depth rule
  above (`vacOK`), with `R0` ports probed first; this replaces rules (V1)-(V5).
* Self-loops: a scout recognises its own head by the owner's label; a scout at an empty node whose
  port 0 is entered by port 0 assumes a loop and continues by port 1 (sound: if it was not a loop
  both nodes are unvisited).
* No scatter step (Alg. 5 l. 21-24): one agent settles per forward move.

| source | Lean name | status |
|---|---|---|
| light layout (Table 2) | `Reg`, `View`, `encode`, `decode` | DEFINED |
| encoding round trip | `decode_encode` | PROVED |
| Alg. 4 probe order | `probeOrder` | DEFINED |
| Alg. 4 rules R1-R3c (walk) | `walk` | DEFINED |
| Alg. 4 resolution at the head | `resolve` | DEFINED |
| Alg. 3 `Can_Vacate` (replaced) | `vacOK`, `depthL`, `ehL` | DEFINED |
| Alg. 2/5 DFS decision | `decideDfs` | DEFINED |
| Alg. 6 `Retrace` decision | `decideRet` | DEFINED |
| Alg. 5 `RootedAsync` | `rootedRule`, `rootedInit`, `rootedDs` | DEFINED |
| register invariant | `RegOk`, `rootedInit_regOk`, `rootedRule_regOk` | PROVED |
| Thm 2 memory part (per light) | `RegOk.size_le` | PROVED |

Moved from `Survey/Dispersion/AsyncRootedLinear/Rule.lean` (hub task 445), names and namespace unchanged: dispersion and
leader election both use it.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec

/-! ## Balanced pair encoding of a list of `2 ^ d` naturals -/

/-- Encode a list of length `2 ^ d` as a balanced tree of `Nat.pair`. -/
def encT : ℕ → List ℕ → ℕ
  | 0, l => l.headD 0
  | d + 1, l => Nat.pair (encT d (l.take (2 ^ d))) (encT d (l.drop (2 ^ d)))

/-- Decode a balanced tree of `Nat.pair` of depth `d`. -/
def decT : ℕ → ℕ → List ℕ
  | 0, n => [n]
  | d + 1, n => decT d n.unpair.1 ++ decT d n.unpair.2

theorem decT_encT : ∀ (d : ℕ) (l : List ℕ), l.length = 2 ^ d → decT d (encT d l) = l
  | 0, l, h => by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by simpa using h)
    rfl
  | d + 1, l, h => by
    have h1 : (l.take (2 ^ d)).length = 2 ^ d := by
      rw [List.length_take, h, pow_succ]; omega
    have h2 : (l.drop (2 ^ d)).length = 2 ^ d := by
      rw [List.length_drop, h, pow_succ]; omega
    simp only [encT, decT, Nat.unpair_pair, decT_encT d _ h1, decT_encT d _ h2,
      List.take_append_drop]

theorem size_pair_le (a b : ℕ) :
    Nat.size (Nat.pair a b) ≤ 2 * max (Nat.size a) (Nat.size b) := by
  rw [Nat.size_le]
  have ha : a < 2 ^ max (Nat.size a) (Nat.size b) :=
    lt_of_lt_of_le (Nat.lt_size_self a) (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have hb : b < 2 ^ max (Nat.size a) (Nat.size b) :=
    lt_of_lt_of_le (Nat.lt_size_self b) (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  have hm : max a b + 1 ≤ 2 ^ max (Nat.size a) (Nat.size b) := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  calc Nat.pair a b < (max a b + 1) ^ 2 := Nat.pair_lt_max_add_one_sq a b
    _ ≤ (2 ^ max (Nat.size a) (Nat.size b)) ^ 2 := Nat.pow_le_pow_left hm 2
    _ = 2 ^ (2 * max (Nat.size a) (Nat.size b)) := by rw [← pow_mul, mul_comm]

theorem size_encT_le : ∀ (d : ℕ) (l : List ℕ) (s : ℕ), (∀ x ∈ l, Nat.size x ≤ s) →
    Nat.size (encT d l) ≤ 2 ^ d * s
  | 0, l, s, h => by
    cases l with
    | nil => simp [encT]
    | cons a l => simpa [encT] using h a (by simp)
  | d + 1, l, s, h => by
    simp only [encT]
    have h1 := size_encT_le d (l.take (2 ^ d)) s (fun x hx => h x (List.mem_of_mem_take hx))
    have h2 := size_encT_le d (l.drop (2 ^ d)) s (fun x hx => h x (List.mem_of_mem_drop hx))
    calc _ ≤ 2 * max _ _ := size_pair_le _ _
      _ ≤ 2 * (2 ^ d * s) := by gcongr; exact max_le h1 h2
      _ = 2 ^ (d + 1) * s := by ring

/-! ## The light -/

/-- **The register fields** (all naturals; flags are `0`/`1`, optional values are shifted by one
with `0` for none).

* team: `kk` the number of agents, counted at the start;
* home fields (a settled agent, or a helper away from home): `par` (parent owner label `+1`, `0`
  at the root), `pAt` (port at the parent leading here), `pPort` (port here leading to the
  parent), `ptr` (next entry of `probeOrder`), `last` (last child port `+1`), `sib` (previous
  sibling's port at the parent `+1`), `fLab` (owner of the `f`-neighbour: `0` unknown, `1`
  none, `ℓ+2`), `aPort` (port at the `f`-neighbour leading here), `dep` (departed once), `loop0`
  (port `0` is a loop), `opn` (may acquire dependants), `tick` (acknowledgement bit);
* group context (members): `stage` (`0` ARR, `1` RDY, `2` OUT, `3` RET, `4` DEC), `gsz`, `head`
  (owner label of the current node), `mode` (`0` DFS, `1` retrace down, `2` retrace up),
  `carry` (retrace: the child's `sib`);
* decision: `dkind` (`1` next batch, `2` forward, `3` back, `4` down, `5` up, `6` halt), `dport`,
  `dnew` (designated agent label `+1`), `dtgt` (owner tick to wait for), `dG`, `dhead`, `dmode`,
  `dcarry`;
* scout: `job` (entry `+1`), `jport`, `wph` (walk phase), `fs` (`f`-steps taken), `lc` (loop
  candidate), `slen`, `s1`..`s5` (arrival ports, the way back), `rk` (`1` found, `2` chain of one
  `f`-step, `3` of two, `4` unvisited), `rLab`, `rQA`, `rQM`. -/
structure Reg where
  kk : ℕ := 0
  par : ℕ := 0
  pAt : ℕ := 0
  pPort : ℕ := 0
  ptr : ℕ := 0
  last : ℕ := 0
  sib : ℕ := 0
  fLab : ℕ := 0
  aPort : ℕ := 0
  dep : ℕ := 0
  loop0 : ℕ := 0
  opn : ℕ := 0
  tick : ℕ := 0
  stage : ℕ := 0
  gsz : ℕ := 0
  head : ℕ := 0
  mode : ℕ := 0
  carry : ℕ := 0
  dkind : ℕ := 0
  dport : ℕ := 0
  dnew : ℕ := 0
  dtgt : ℕ := 0
  dG : ℕ := 0
  dhead : ℕ := 0
  dmode : ℕ := 0
  dcarry : ℕ := 0
  job : ℕ := 0
  jport : ℕ := 0
  wph : ℕ := 0
  fs : ℕ := 0
  lc : ℕ := 0
  slen : ℕ := 0
  s1 : ℕ := 0
  s2 : ℕ := 0
  s3 : ℕ := 0
  s4 : ℕ := 0
  s5 : ℕ := 0
  rk : ℕ := 0
  rLab : ℕ := 0
  rQA : ℕ := 0
  rQM : ℕ := 0
  deriving DecidableEq, Repr

namespace Reg

/-- The 41 fields, padded with zeros to 64 entries. -/
def toList (r : Reg) : List ℕ :=
  [r.kk, r.par, r.pAt, r.pPort, r.ptr, r.last, r.sib, r.fLab, r.aPort, r.dep, r.loop0, r.opn,
    r.tick, r.stage, r.gsz, r.head, r.mode, r.carry, r.dkind, r.dport, r.dnew, r.dtgt, r.dG,
    r.dhead, r.dmode, r.dcarry, r.job, r.jport, r.wph, r.fs, r.lc, r.slen, r.s1, r.s2, r.s3,
    r.s4, r.s5, r.rk, r.rLab, r.rQA, r.rQM] ++ List.replicate 23 0

/-- Read the fields back from a list. -/
def ofList (l : List ℕ) : Reg where
  kk := l.getD 0 0
  par := l.getD 1 0
  pAt := l.getD 2 0
  pPort := l.getD 3 0
  ptr := l.getD 4 0
  last := l.getD 5 0
  sib := l.getD 6 0
  fLab := l.getD 7 0
  aPort := l.getD 8 0
  dep := l.getD 9 0
  loop0 := l.getD 10 0
  opn := l.getD 11 0
  tick := l.getD 12 0
  stage := l.getD 13 0
  gsz := l.getD 14 0
  head := l.getD 15 0
  mode := l.getD 16 0
  carry := l.getD 17 0
  dkind := l.getD 18 0
  dport := l.getD 19 0
  dnew := l.getD 20 0
  dtgt := l.getD 21 0
  dG := l.getD 22 0
  dhead := l.getD 23 0
  dmode := l.getD 24 0
  dcarry := l.getD 25 0
  job := l.getD 26 0
  jport := l.getD 27 0
  wph := l.getD 28 0
  fs := l.getD 29 0
  lc := l.getD 30 0
  slen := l.getD 31 0
  s1 := l.getD 32 0
  s2 := l.getD 33 0
  s3 := l.getD 34 0
  s4 := l.getD 35 0
  s5 := l.getD 36 0
  rk := l.getD 37 0
  rLab := l.getD 38 0
  rQA := l.getD 39 0
  rQM := l.getD 40 0

theorem length_toList (r : Reg) : r.toList.length = 2 ^ 6 := by
  simp [toList]

theorem ofList_toList (r : Reg) : ofList r.toList = r := by
  cases r; rfl

/-- Every field capped at `B`. -/
def clamp (B : ℕ) (r : Reg) : Reg :=
  ofList (r.toList.map (fun x => min x B))

theorem toList_clamp_le (B : ℕ) (r : Reg) : ∀ x ∈ (clamp B r).toList, x ≤ B := by
  intro x hx
  have key : (clamp B r).toList = r.toList.map (fun x => min x B) := by
    cases r; simp [clamp, ofList, toList]
  rw [key] at hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  exact min_le_right _ _

theorem clamp_kk (B : ℕ) (r : Reg) : (clamp B r).kk = min r.kk B := by
  cases r; simp [clamp, ofList, toList]

end Reg

/-- The register of a light. -/
def encode (r : Reg) : ℕ := encT 6 r.toList

/-- The fields of a register. -/
def decode (n : ℕ) : Reg := Reg.ofList (decT 6 n)

theorem decode_encode (r : Reg) : decode (encode r) = r := by
  simp only [decode, encode, decT_encT 6 _ (Reg.length_toList r), Reg.ofList_toList]

/-- The roles: `0` fresh, `1` settled at home, `2` unsettled member, `3` helper (settled
elsewhere, travelling with the group). -/
def rootedDs : ℕ := 4

theorem one_le_rootedDs : 1 ≤ rootedDs := by decide

/-- The initial light (the label is set by the run). -/
def rootedInit : ∀ D, AMem rootedDs D := fun _ =>
  { mem := { entry := none, data := ⟨0, by decide⟩ }, label := none, reg := encode {} }

/-- A decoded light: label, role, fields. -/
structure View where
  lab : ℕ
  role : ℕ
  r : Reg

/-- What a step produces: the new role, the new fields, the port to leave by. -/
structure Out where
  role : ℕ
  reg : Reg
  move : Option ℕ

/-! ## Small helpers -/

def b2n (b : Bool) : ℕ := if b then 1 else 0

def isMem (v : View) : Bool := v.role == 2 || v.role == 3

/-- The list with later duplicates removed. -/
def uniq (l : List ℕ) : List ℕ :=
  l.foldl (fun acc a => if acc.contains a then acc else acc ++ [a]) []

/-- **The probe order** of a node of degree `deg` with owner fields `o`: port `0` (and port `1`
when port `0` is a loop), then the ports whose far end is entered by its port `0`, then the
rest; without the parent port. -/
def probeOrder (deg : ℕ) (revN : ℕ → ℕ) (o : Reg) : List ℕ :=
  let base := List.range deg
  let pre := if o.loop0 == 1 then [0, 1] else [0]
  (uniq (pre ++ base.filter (fun p => revN p == 0) ++ base)).filter
    (fun p => decide (p < deg) && !(decide (0 < o.par) && p == o.pPort))

def getS (r : Reg) : ℕ → ℕ
  | 1 => r.s1
  | 2 => r.s2
  | 3 => r.s3
  | 4 => r.s4
  | 5 => r.s5
  | _ => 0

def setS (r : Reg) (i q : ℕ) : Reg :=
  match i with
  | 1 => { r with s1 := q }
  | 2 => { r with s2 := q }
  | 3 => { r with s3 := q }
  | 4 => { r with s4 := q }
  | 5 => { r with s5 := q }
  | _ => r

/-- Push an arrival port on the way back. -/
def push (r : Reg) (q : ℕ) : Reg := { setS r (r.slen + 1) q with slen := r.slen + 1 }

/-- The last arrival port. -/
def top (r : Reg) : ℕ := getS r r.slen

def clearScout (r : Reg) : Reg :=
  { r with
      job := 0, jport := 0, wph := 0, fs := 0, lc := 0, slen := 0, s1 := 0, s2 := 0,
      s3 := 0, s4 := 0, s5 := 0, rk := 0, rLab := 0, rQA := 0, rQM := 0 }

def clearDec (r : Reg) : Reg :=
  { r with
      dkind := 0, dport := 0, dnew := 0, dtgt := 0, dG := 0, dhead := 0, dmode := 0,
      dcarry := 0 }

/-- Only the team size and the home fields of a register. -/
def homeOnly (r : Reg) : Reg :=
  { clearDec (clearScout r) with stage := 0, gsz := 0, head := 0, mode := 0, carry := 0 }

/-! ## The probe (Alg. 4) -/

/-- One activation of a scout on its walk (`wph`: `1` at the probed neighbour, `2` after a
port-`0` move, `3` after a port-`1` move, `4` walking back). -/
def walk (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) : Out :=
  let r := me.r
  let S := (os.filter (fun v => v.role == 1)).head?
  let ret (r : Reg) : Out :=
    let q := top r
    let r' := { r with slen := r.slen - 1 }
    if r'.slen == 0 then ⟨me.role, { r' with stage := 3, wph := 0 }, some q⟩
    else ⟨me.role, { r' with wph := 4 }, some q⟩
  let anchor (r : Reg) (a : ℕ) : Reg :=
    if r.fs == 1 then { r with rk := 2, rLab := a, rQA := top r }
    else { r with rk := 3, rLab := a, rQA := top r }
  let fstep (r : Reg) : Out :=
    if 1 ≤ deg then ⟨me.role, { push r (revN 0) with wph := 2, lc := b2n (revN 0 == 0) }, some 0⟩
    else ret { r with rk := 4 }
  let nextF (r : Reg) : Out :=
    if r.fs == 1 then fstep { r with rQM := top r, fs := 2 } else ret { r with rk := 4 }
  match r.wph with
  | 1 =>
    match S with
    | some s => ret { r with rk := 1, rLab := s.lab }
    | none => fstep { r with fs := 1 }
  | 2 =>
    match S with
    | some s => ret (anchor r s.lab)
    | none =>
      if r.lc == 1 then
        if 2 ≤ deg then ⟨me.role, { push r (revN 1) with wph := 3 }, some 1⟩
        else ret { r with rk := 4 }
      else nextF r
  | 3 =>
    match S with
    | some s => ret (anchor r s.lab)
    | none => nextF r
  | 4 => ret r
  | _ => ⟨me.role, r, none⟩

/-- The anchor record of a helper matching `(a, q)`: the helper whose home is entered from the
node of `a` by port `q`. -/
def findRec (helpers : List View) (a q : ℕ) : Option ℕ :=
  (helpers.find? (fun h => h.r.fLab == a + 2 && h.r.aPort == q)).map (·.lab)

/-- **Resolution at the head** (R1, R3a, R3c): the owner label of the probed neighbour, or
`none` when it is unvisited. -/
def resolve (ms : List View) (v : View) : Option ℕ :=
  let helpers := ms.filter (fun h => h.role == 3)
  match v.r.rk with
  | 1 => some v.r.rLab
  | 2 => findRec helpers v.r.rLab v.r.rQA
  | 3 => (findRec helpers v.r.rLab v.r.rQA).bind (fun c => findRec helpers c v.r.rQM)
  | _ => none

/-! ## Vacating (replaces Alg. 3) -/

/-- The number of helpers on the `f`-chain from the owner `ℓ` to an occupied node (`3`: too
long or a cycle). -/
def depthL (helpers : List View) : ℕ → ℕ → ℕ
  | 0, _ => 3
  | f + 1, ℓ =>
    match helpers.find? (fun h => h.lab == ℓ) with
    | none => 0
    | some h => if 2 ≤ h.r.fLab then min 3 (1 + depthL helpers f (h.r.fLab - 2)) else 3

/-- The height of the helpers anchored (transitively) at the owner `ℓ`, counting one more level
for every helper that may still acquire dependants (capped at `3`). -/
def ehL (helpers : List View) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 3
  | f + 1, ℓ, op =>
    (helpers.filter (fun h => h.r.fLab == ℓ + 2)).foldl
      (fun acc h => max acc (min 3 (1 + ehL helpers f h.lab h.r.opn))) op

/-- **The vacating rule**: the owner `ℓ` with `f`-neighbour record `fl` and openness `opn` may
leave iff it reaches an occupied node and `depth + height ≤ 2`. -/
def vacOK (helpers : List View) (ℓ fl : ℕ) (opn : Bool) : Bool :=
  decide (2 ≤ fl) && decide ((1 + depthL helpers 3 (fl - 2)) + ehL helpers 3 ℓ (b2n opn) ≤ 2)

/-! ## Decisions -/

/-- A decision of the group, with the owner's updated fields (`oreg`). -/
structure Dec where
  kind : ℕ := 0
  port : ℕ := 0
  new : ℕ := 0
  g' : ℕ := 0
  head' : ℕ := 0
  mode' : ℕ := 0
  carry' : ℕ := 0
  oreg : Reg := {}
  vac : Bool := false

/-- **The DFS decision** at the node owned by `o`, from the members `ms` (all `G` of them, with
their probe results). -/
def decideDfs (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) : Dec :=
  let order := probeOrder deg revN o.r
  let len := order.length
  let portAt (i : ℕ) : ℕ := order.getD i 0
  let helpers := ms.filter (fun h => h.role == 3)
  let probed : List (ℕ × Option ℕ) :=
    ms.filterMap (fun m => if 0 < m.r.job then some (m.r.job - 1, resolve ms m) else none)
  let hasPar : Bool := decide (0 < o.r.par)
  let tick' := 1 - o.r.tick
  let loopFound : Bool :=
    o.r.loop0 == 0 && probed.any (fun e => portAt e.1 == 0 && e.2 == some o.lab)
  if loopFound then
    let o1 : Reg := { o.r with loop0 := 1, ptr := 1, tick := tick' }
    let o2 : Reg := if hasPar && o.r.pPort == 1 then { o1 with
        fLab := o.r.par + 1,
        aPort := o.r.pAt } else o1
    { kind := 1, g' := G, head' := o.lab, oreg := o2 }
  else
    let cport := if o.r.loop0 == 1 then 1 else 0
    let learned : ℕ × ℕ :=
      if o.r.fLab == 0 then
        match probed.find? (fun e => portAt e.1 == cport) with
        | some (_, some ℓ) => (ℓ + 2, revN cport)
        | some (_, none) => (1, revN cport)
        | none => (o.r.fLab, o.r.aPort)
      else (o.r.fLab, o.r.aPort)
    let unv : List ℕ := (probed.filter (fun e => e.2.isNone)).map (·.1)
    let unsettled := ms.filter (fun m => m.role == 2)
    let newOwner := (unsettled.map (·.lab)).foldl min (unsettled.headD ⟨0, 0, {}⟩).lab
    match unv with
    | [] =>
      if len ≤ o.r.ptr + G then
        if hasPar then
          let vac := o.r.dep == 0 && vacOK helpers o.lab learned.1 false
          { kind := 3, port := o.r.pPort, g' := G + b2n vac, head' := o.r.par - 1,
            oreg := { o.r with
                dep := 1, fLab := learned.1, aPort := learned.2,
                opn := if vac then 0 else o.r.opn, tick := tick' }, vac := vac }
        else { kind := 6, g' := G, head' := o.lab, oreg := { o.r with tick := tick' } }
      else
        { kind := 1, g' := G, head' := o.lab, oreg := { o.r with
            ptr := o.r.ptr + G,
            fLab := learned.1, aPort := learned.2, tick := tick' } }
    | i0 :: is =>
      let i := is.foldl min i0
      let p := portAt i
      let fl : ℕ × ℕ := if p == cport && learned.1 == 1 then (newOwner + 2, revN p) else learned
      let opn : Bool := (List.range len).any (fun j => decide (i ≤ j) && revN (portAt j) == 0)
      let vac := o.r.dep == 0 && hasPar && vacOK helpers o.lab fl.1 opn
      { kind := 2, port := p, new := newOwner + 1, g' := G - 1 + b2n vac, head' := newOwner,
        mode' := if unsettled.length ≤ 1 then 1 else 0,
        oreg := { o.r with
            ptr := i + 1, last := p + 1, dep := 1, fLab := fl.1, aPort := fl.2,
            opn := if vac then b2n opn else o.r.opn, tick := tick' }, vac := vac }

/-- **The retrace decision** (Alg. 6) at the node owned by the settled agent `o`. -/
def decideRet (o : View) (ms : List View) (mode carry G : ℕ) : Dec :=
  let helpers := ms.filter (fun h => h.role == 3)
  let want := if mode == 1 then o.r.last else carry
  if 0 < want then
    let p := want - 1
    let d := helpers.find? (fun h => h.r.par == o.lab + 1 && h.r.pAt == p)
    { kind := 4, port := p, new := (d.map (·.lab + 1)).getD 0,
      g' := if d.isSome then G - 1 else G, mode' := 1 }
  else if o.r.par == 0 then { kind := 6, g' := G }
  else
    let d := helpers.find? (fun h => h.lab + 1 == o.r.par)
    { kind := 5, port := o.r.pPort, new := (d.map (·.lab + 1)).getD 0,
      g' := if d.isSome then G - 1 else G, mode' := 2, carry' := o.r.sib }

/-- Record a decision in a member's fields (stage DEC). -/
def withDec (r : Reg) (d : Dec) : Reg :=
  { r with
      stage := 4, dkind := d.kind, dport := d.port, dnew := d.new, dtgt := d.oreg.tick,
      dG := d.g', dhead := d.head', dmode := d.mode', dcarry := d.carry' }

/-- A member carrying out its recorded move: designated agents settle, the others arrive. -/
def execute (me : View) : Out :=
  let r := me.r
  if r.dkind == 1 then ⟨me.role, { clearScout r with stage := 0 }, none⟩
  else if r.dkind == 6 then ⟨me.role, r, none⟩
  else if me.lab + 1 == r.dnew then ⟨1, homeOnly r, some r.dport⟩
  else ⟨me.role, clearDec (clearScout { r with
      stage := 0, gsz := r.dG, head := r.dhead,
      mode := r.dmode, carry := r.dcarry }), some r.dport⟩

/-! ## The steps of each role -/

/-- A fresh agent: count the team; the minimum label settles at the root. -/
def stepInit (me : View) (os : List View) : Out :=
  let k := os.length + 1
  let mn := (os.map (·.lab)).foldl min me.lab
  if me.lab == mn then ⟨1, { kk := k }, none⟩
  else ⟨2, { kk := k, gsz := k - 1, head := mn }, none⟩

/-- A settled agent: acknowledge (and possibly vacate on) the decision of the group at its node. -/
def stepSettled (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) : Out :=
  let grp := os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)
  match grp.head? with
  | none => ⟨1, me.r, none⟩
  | some g0 =>
    let G := g0.r.gsz
    let decs := grp.filter (fun v => v.r.stage == 4)
    if decs.length == G && me.r.tick != g0.r.dtgt && g0.r.stage == 4 then
      let d := decideDfs deg revN me grp G
      if d.vac then ⟨3, withDec { clearScout d.oreg with
          gsz := G, head := me.lab, mode := 0 } d,
        none⟩
      else ⟨1, d.oreg, none⟩
    else ⟨1, me.r, none⟩

/-- A member of the group. -/
def stepMember (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) : Out :=
  let r := me.r
  let G := r.gsz
  let ms := (me :: os).filter isMem
  let inSt (S : List ℕ) : List View := ms.filter (fun v => S.contains v.r.stage)
  if r.stage == 2 then walk deg revN me os
  else if r.mode == 0 then
    let owner := (me :: os).find? (fun v => v.lab == r.head && (v.role == 1 || isMem v))
    match r.stage, owner with
      | 0, some o =>
        if (inSt [0, 1]).length == G then
          let order := probeOrder deg revN o.r
          let rank := ((ms.map (·.lab)).filter (fun l => decide (l < me.lab))).length
          let i := o.r.ptr + rank
          if i < order.length then
            ⟨me.role, { clearScout r with
                stage := 1, job := i + 1, jport := order.getD i 0 },
              none⟩
          else ⟨me.role, { clearScout r with stage := 1 }, none⟩
        else ⟨me.role, r, none⟩
      | 1, _ =>
        if (inSt [0]).isEmpty then
          if 0 < r.job then
            ⟨me.role, { push r (revN r.jport) with stage := 2, wph := 1 }, some r.jport⟩
          else ⟨me.role, { r with stage := 3, rk := 0 }, none⟩
        else ⟨me.role, r, none⟩
      | 3, some o =>
        if (inSt [3, 4]).length == G then
          let d := decideDfs deg revN o ms G
          let r1 := withDec r d
          if d.kind == 2 && me.lab + 1 == d.new then
            let p := d.port
            let fromPar := revN p == 0
            ⟨me.role, { r1 with
                par := o.lab + 1, pAt := p, pPort := revN p, ptr := 0, last := 0,
                sib := o.r.last, fLab := if fromPar then o.lab + 2 else 0,
                aPort := if fromPar then p else 0, dep := 0, loop0 := 0, opn := 0, tick := 0 },
              none⟩
          else ⟨me.role, r1, none⟩
        else ⟨me.role, r, none⟩
      | 4, some o =>
        if me.lab == r.head && me.role == 3 && (inSt [4]).length == G && r.tick != r.dtgt then
          -- the owner travels with the group: it acknowledges its own decision
          let d := decideDfs deg revN me ms G
          ⟨me.role, d.oreg, none⟩
        else if o.r.tick == r.dtgt then execute me
        else ⟨me.role, r, none⟩
      -- the owner has left the node: it travels with the group and has acknowledged
      | 4, none => execute me
      | _, _ => ⟨me.role, r, none⟩
  else
    let owners := (me :: os).filter (fun v => v.role == 1)
    let oLab := (owners.map (·.lab)).foldl min ((owners.headD me).lab)
    match owners.find? (fun v => v.lab == oLab) with
    | none => ⟨me.role, r, none⟩
    | some o =>
      match r.stage with
      | 0 =>
        if (inSt [0, 4]).length == G then
          ⟨me.role, withDec r (decideRet o ms r.mode r.carry G), none⟩
        else ⟨me.role, r, none⟩
      | 4 => if (inSt [0]).isEmpty then execute me else ⟨me.role, r, none⟩
      | _ => ⟨me.role, r, none⟩

/-- One activation, on decoded lights. -/
def step (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) : Out :=
  match me.role with
  | 0 => stepInit me os
  | 1 => stepSettled deg revN me os
  | 2 => stepMember deg revN me os
  | 3 => stepMember deg revN me os
  | _ => ⟨me.role, me.r, none⟩

/-! ## The rule -/

/-- The team size the agent writes: counted at its first activation, then kept. -/
def teamSize (me : View) (os : List View) : ℕ := if me.role == 0 then os.length + 1 else me.r.kk

/-- The written register: the team size, and every field capped at `kk + D + 8`. -/
def finish (D kk : ℕ) (r : Reg) : Reg := Reg.clamp (kk + D + 8) { r with kk := kk }

def viewOf {D : ℕ} (m : AMem rootedDs D) : View := ⟨m.label.getD 0, m.mem.data.val, decode m.reg⟩

/-- The canonical key of a light (label, role, register). -/
def toKey {D : ℕ} (m : AMem rootedDs D) : ℕ :=
  Nat.pair (Nat.pair (m.label.getD 0) m.mem.data.val) m.reg

def fromKey (n : ℕ) : View := ⟨n.unpair.1.unpair.1, n.unpair.1.unpair.2, decode n.unpair.2⟩

def roleFin (x : ℕ) : Fin rootedDs := if h : x < rootedDs then ⟨x, h⟩ else ⟨0, by decide⟩

def toAct (D : ℕ) : Option ℕ → AgentAct (Fin D)
  | some q => if h : q < D then .leave ⟨q, h⟩ else .stay
  | none => .stay

/-- **The rule** `RootedAsync`: decode the own light and the co-located lights (in the canonical
order of their keys), take one step, encode. -/
def rootedRule : ARule rootedDs := fun D deg rv own others =>
  let revN : ℕ → ℕ := fun q => if h : q < D then (rv ⟨q, h⟩).val else 0
  let me := viewOf own
  let os := ((others.map toKey).sort (· ≤ ·)).map fromKey
  let out := step deg revN me os
  ({ mem := { entry := none, data := roleFin out.role }, label := own.label,
     reg := encode (finish D (teamSize me os) out.reg) }, toAct D out.move)

/-! ## The register bound -/

/-- **The register invariant**: a canonical encoding, team size at most `k`, every field at most
`k + D + 8`. -/
def RegOk (k D : ℕ) {ds : ℕ} (m : AMem ds D) : Prop :=
  m.reg = encode (decode m.reg) ∧ (decode m.reg).kk ≤ k ∧
    ∀ x ∈ (decode m.reg).toList, x ≤ k + D + 8

theorem rootedInit_regOk (k D : ℕ) (lab : Option ℕ) :
    RegOk k D { rootedInit D with label := lab } := by
  refine ⟨by simp [rootedInit, decode_encode], by simp [rootedInit, decode_encode], ?_⟩
  intro x hx
  simp [rootedInit, decode_encode, Reg.toList] at hx
  omega

theorem rootedRule_regOk {k D deg : ℕ} {rv : Fin D → Fin D} {own : AMem rootedDs D}
    {others : Multiset (AMem rootedDs D)} (hown : RegOk k D own)
    (hcard : Multiset.card others + 1 ≤ k) :
    RegOk k D (rootedRule D deg rv own others).1 := by
  simp only [rootedRule, RegOk, decode_encode, true_and]
  have hlen : (((others.map toKey).sort (· ≤ ·)).map fromKey).length = Multiset.card others := by
    simp
  have hkk : teamSize (viewOf own) (((others.map toKey).sort (· ≤ ·)).map fromKey) ≤ k := by
    unfold teamSize
    split
    · omega
    · exact hown.2.1
  generalize teamSize (viewOf own) (((others.map toKey).sort (· ≤ ·)).map fromKey) = t at hkk
  generalize (step _ _ _ _).reg = r
  refine ⟨?_, ?_⟩
  · simp only [finish, Reg.clamp_kk]; omega
  · intro x hx
    have := Reg.toList_clamp_le _ _ x hx
    omega

theorem RegOk.size_le {k D ds : ℕ} {m : AMem ds D} (h : RegOk k D m) :
    Nat.size m.reg ≤ 320 * Nat.log2 (k + D) + 320 := by
  have hB : Nat.size (k + D + 8) ≤ Nat.log2 (k + D) + 5 := by
    rw [Nat.size_le]
    have h1 := @Nat.lt_log2_self (k + D)
    have h2 : 2 ^ (Nat.log2 (k + D) + 5) = 16 * 2 ^ (Nat.log2 (k + D) + 1) := by
      rw [show Nat.log2 (k + D) + 5 = (Nat.log2 (k + D) + 1) + 4 by ring, pow_add]; ring
    have h3 : 1 ≤ 2 ^ (Nat.log2 (k + D) + 1) := Nat.one_le_two_pow
    omega
  rw [h.1]
  have := size_encT_le 6 (decode m.reg).toList (Nat.log2 (k + D) + 5) (fun x hx =>
    le_trans (Nat.size_le_size (h.2.2 x hx)) hB)
  simp only [encode]
  omega

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule
