module

public import MobilityMatters.Assemble.UniformDeployment.KnowsKStates

@[expose] public section

/-!
# Theorem 5 of [Shibata2022Almost], gathered phase: the protocol (hub task #3435 split)

The protocol run by `k ≥ 4` agents that start on one node `x` with distinct ranks `< k`
([Shibata2022Almost] §4.1, Algorithms 4-6, case (b); our own variant of the paper's protocol,
the paper's Lemma 3 being a sketch). Synchronous 1-interval connected ring with chirality,
strong multiplicity (`View.agents`), tokens on the homes (`View.token`), blocked bit.

* **The minor** (rank `0`) shuttles: after a *meeting* (it sees all `k` agents on its node) it
  stays one round (mode `2`, listening), then sweeps counter-clockwise (mode `0`) until it is
  blocked, then clockwise (mode `1`) until the next meeting. In a sweep it counts its moves `D`
  and the token sightings `c` (the start node and every node it arrives at); the `(k+1)`-st
  sighting, at `D`, gives `n = D - f` (`f` = `D` at the first sighting).
* **The majors** (ranks `≥ 1`) move clockwise in lockstep (mode `0`), with the same token count
  from round `0`. They track the meetings (`ml`: all `k` on the node and no meeting in the
  previous round). If two consecutive meetings `m0 < m1` with `m1 - m0 > 2` are separated by
  rounds in all of which they were blocked, the minor made the forced trip (counter-clockwise to
  the far side of the missing edge, blocked once, back): `m1 - m0 = 2n`.
* **TellN**: informed majors (mode `1`) keep trying clockwise for `Ttell n` rounds; at a meeting
  `m` rank `1` tries clockwise and rank `2` counter-clockwise (at least one leaves, so the
  listening minor sees `2 ≤ agents < k`, never `1` or `k`); the ones that left come back until
  round `τ - 1`, `τ = m + n + 2`; in round `τ` rank `3` tries clockwise and ranks `1`, `2` on the
  node counter-clockwise: the count on the node drops first in round `τ + 1`, and the receiving
  minor (mode `3`) reads `n = (τ + 1) - m - 3`.
* An informed minor stops at round `DW n`; everybody stops after TellN.

States are `PSt` records encoded in `ℕ` by `PSt.enc` (iterated `Nat.pair`, `dec_enc`).
`IsRun` is a synchronous run from the gathered start (`runG` of `KnowsKT5Gathered` with this
protocol satisfies it by `rfl`).

| Source | Lean name | Status |
| --- | --- | --- |
| [Shibata2022Almost] §4.1, Algorithms 4-6 (own variant) | `pInit`, `pStep`, `pOut`, `pK` | DEFINED |
| encoding | `dec_enc` | PROVED |
| state count (`O(k log n)` bits at polynomially many rounds) | `protocol_count` (via the round invariant `run_inv`) | PROVED |
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GProtocol

open MobilityMatters.Assemble.UniformDeployment

/-- The memory of one agent of the gathered-phase protocol: the fields that `wStep`, `mStep`
and `tellStep` read and write. `rk` the rank (`0` is the minor, `≥ 1` a major), `t` the
current round, `mode` the phase (`0` sweep counter-clockwise, or uninformed major; `1` sweep
clockwise, or informed major; `2` listening, or the TellN pulse; `3` receiving, or a done
major; `4` a done minor), `D` the moves of the current sweep, `f` the value of `D` at the first
token sighting of the sweep (the sweep's start offset), `c` the token sightings of the sweep
(the start node and every node arrived at), `mlp` whether a major registered a meeting in the
previous round (the `ml` of `mStep`: all `k` agents on the node and no meeting the round before,
so it alternates while the agents stay together), `lm` the round of the last meeting, `hl` whether a meeting has been seen,
`ab` whether the agent was blocked in every round since the last meeting, `nv` the learned ring
size (`0` = not yet learned), `s` the round at which an informed major started its TellN wait,
`aw` whether a rank `1`/`2` major is away from the meeting node during TellN, and `pc` the
largest agent count seen on the node while receiving. `PSt.enc` codes such a record in `ℕ`,
the state type of a `KAlgorithm`. -/
structure PSt where
  rk : ℕ
  t : ℕ
  mode : ℕ
  D : ℕ
  f : ℕ
  c : ℕ
  mlp : Bool
  lm : ℕ
  hl : Bool
  ab : Bool
  nv : ℕ
  s : ℕ
  aw : Bool
  pc : ℕ
  deriving Repr

/-- The code of one boolean flag: `1` for `true`, `0` for `false`. `PSt.enc` uses it for the
four flags `mlp`, `hl`, `ab` and `aw`. -/
def bEnc (b : Bool) : ℕ := cond b 1 0

/-- The decoding of a flag of `PSt.enc`: `true` exactly for `1`. It is not injective on `ℕ`
(`bDec 0 = bDec 2 = false`); the round trip that holds is `bDec (bEnc b) = b`, which is what
`dec_enc` uses. -/
def bDec (n : ℕ) : Bool := decide (n = 1)

/-- The code of a protocol record: its fourteen fields paired by `Nat.pair`, the four flags
through `bEnc`. This is the state that the `KAlgorithm` `pK` carries, so the states counted by
`protocol_count` are these numbers. `PSt.dec` inverts the coding (`dec_enc`). -/
def PSt.enc (s : PSt) : ℕ :=
  Nat.pair s.rk (Nat.pair s.t (Nat.pair s.mode (Nat.pair s.D (Nat.pair s.f (Nat.pair s.c
    (Nat.pair (bEnc s.mlp) (Nat.pair s.lm (Nat.pair (bEnc s.hl) (Nat.pair (bEnc s.ab)
    (Nat.pair s.nv (Nat.pair s.s (Nat.pair (bEnc s.aw) s.pc))))))))))))

/-- The inverse of `PSt.enc`: thirteen `Nat.unpair`s, the four flags through `bDec`. -/
def PSt.dec (n : ℕ) : PSt :=
  let a1 := Nat.unpair n
  let a2 := Nat.unpair a1.2
  let a3 := Nat.unpair a2.2
  let a4 := Nat.unpair a3.2
  let a5 := Nat.unpair a4.2
  let a6 := Nat.unpair a5.2
  let a7 := Nat.unpair a6.2
  let a8 := Nat.unpair a7.2
  let a9 := Nat.unpair a8.2
  let a10 := Nat.unpair a9.2
  let a11 := Nat.unpair a10.2
  let a12 := Nat.unpair a11.2
  let a13 := Nat.unpair a12.2
  ⟨a1.1, a2.1, a3.1, a4.1, a5.1, a6.1, bDec a7.1, a8.1, bDec a9.1, bDec a10.1, a11.1, a12.1,
    bDec a13.1, a13.2⟩

/-- Decoding after encoding is the identity on records (`bDec (bEnc b) = b` on the four flags,
`Nat.unpair_pair` on the pairs). Used by `pStep_enc`. -/
theorem dec_enc (s : PSt) : PSt.dec s.enc = s := by
  cases s with
  | mk rk t mode D f c mlp lm hl ab nv s aw pc =>
    cases mlp <;> cases hl <;> cases ab <;> cases aw <;>
      simp [PSt.dec, PSt.enc, Nat.unpair_pair, bEnc, bDec]

/-- The informed majors try to catch the minor for `Ttell n` rounds. -/
def Ttell (n : ℕ) : ℕ := 10 * n + 10

/-- An informed minor keeps shuttling until round `DW n`. -/
def DW (n : ℕ) : ℕ := 16 * n ^ 2 + 40 * n + 20

/-- Start of a sweep on the current node. -/
def tokStart (tok : Bool) (s : PSt) : PSt :=
  { s with D := 0, c := (if tok then 1 else 0), f := 0 }

/-- A successful move of a sweep: count the token sightings; the `(k+1)`-st gives `n`. -/
def tokMove (k : ℕ) (tok : Bool) (s : PSt) : PSt :=
  { s with
    D := s.D + 1
    c := if tok then s.c + 1 else s.c
    f := if tok = true ∧ s.c = 0 then s.D + 1 else s.f
    nv := if s.nv = 0 ∧ tok = true ∧ s.c + 1 = k + 1 then s.D + 1 - s.f else s.nv }

/-- The minor (rank `0`). Modes: `0` sweep counter-clockwise, `1` sweep clockwise,
`2` listening after a meeting, `3` receiving, `4` done. -/
def wStep (k : ℕ) (s : PSt) (v : View) : PSt × Move :=
  let s1 := { s with t := s.t + 1 }
  if s.nv ≠ 0 ∧ DW s.nv ≤ s.t ∧ s.mode ≤ 2 then (s1, .stay) else
  match s.mode with
  | 0 =>
    if v.agents = k then ({ s1 with mode := 2 }, .stay)
    else if v.blocked then ({ tokStart v.token s1 with mode := 1 }, .cw)
    else (tokMove k v.token s1, .ccw)
  | 1 =>
    if v.agents = k then ({ s1 with mode := 2 }, .stay)
    else if v.blocked then (s1, .cw)
    else (tokMove k v.token s1, .cw)
  | 2 =>
    if 2 ≤ v.agents ∧ v.agents < k then
      ({ s1 with mode := 3, lm := s.t - 1, pc := v.agents }, .stay)
    else ({ tokStart v.token s1 with mode := 0 }, .ccw)
  | 3 =>
    if v.agents < s.pc then
      ({ s1 with mode := 4, nv := (if s.nv = 0 then s.t - s.lm - 3 else s.nv) }, .stay)
    else ({ s1 with pc := v.agents }, .stay)
  | _ => (s1, .stay)

/-- The TellN pulse at the meeting round `m`: rank `1` tries clockwise, rank `2`
counter-clockwise. -/
def tellStart (s : PSt) (m : ℕ) : PSt × Move :=
  ({ s with mode := 2, lm := m, aw := false },
    if s.rk = 1 then .cw else if s.rk = 2 then .ccw else .stay)

/-- The rest of TellN: ranks `1`, `2` come back until round `τ - 1`; in round
`τ = m + n + 2` rank `3` tries clockwise and every rank `1`, `2` on the node
counter-clockwise. -/
def tellStep (s : PSt) (v : View) : PSt × Move :=
  let t := s.t
  let τ := s.lm + s.nv + 2
  let s1 := { s with t := t + 1 }
  if s.rk = 1 ∨ s.rk = 2 then
    let aw : Bool := if t = s.lm + 1 then !v.blocked else (s.aw && v.blocked)
    let s2 := { s1 with aw := aw }
    if t < τ then (s2, if aw then (if s.rk = 1 then .ccw else .cw) else .stay)
    else if t = τ ∧ aw = false then ({ s2 with mode := 3 }, .ccw)
    else ({ s2 with mode := 3 }, .stay)
  else if s.rk = 3 ∧ t = τ then ({ s1 with mode := 3 }, .cw)
  else if t < τ then (s1, .stay)
  else ({ s1 with mode := 3 }, .stay)

/-- The majors (ranks `≥ 1`). Modes: `0` uninformed, `1` informed, `2` TellN, `3` done. -/
def mStep (k : ℕ) (s : PSt) (v : View) : PSt × Move :=
  let t := s.t
  let ml : Bool := decide (v.agents = k) && !s.mlp
  let s1 := { s with t := t + 1, mlp := ml }
  match s.mode with
  | 0 =>
    let s2 := if t = 0 then tokStart v.token s1
      else if v.blocked then s1 else tokMove k v.token s1
    let ab : Bool := s.ab && (decide (t = 0) || v.blocked)
    let nT := if ml = true ∧ s.hl = true ∧ ab = true ∧ 2 < t - s.lm then (t - s.lm) / 2 else 0
    let nv := if s2.nv ≠ 0 then s2.nv else nT
    let s3 := if ml then { s2 with lm := t, hl := true, ab := true, nv := nv }
      else { s2 with ab := ab, nv := nv }
    if nv = 0 then (s3, .cw)
    else if ml then tellStart s3 t
    else ({ s3 with mode := 1, s := t }, .cw)
  | 1 =>
    if ml then tellStart s1 t
    else if t < s.s + Ttell s.nv then (s1, .cw) else (s1, .stay)
  | 2 => tellStep s v
  | _ => (s1, .stay)

/-- One step of the protocol on a decoded record: rank `0` (the minor) steps by `wStep`, every
other rank (a major) by `mStep`. -/
def pStepS (k : ℕ) (s : PSt) (v : View) : PSt × Move :=
  if s.rk = 0 then wStep k s v else mStep k s v

/-- The initial record of an agent of rank `r` with initial memory `m`: round `0`; the minor
(`r = 0`) in mode `1`, so that the first `wStep` reads the gathered start on `x` as a meeting
(`v.agents = k`) and moves it to the listening mode `2`; a major (`r ≠ 0`) uninformed in mode
`0`; every other field `0` or `false`. The memory `m` is not read, the start being fixed by the
rank; its caller is `IsRun` (and `run_inv` for the base case). -/
def pInit (_k r _m : ℕ) : ℕ :=
  PSt.enc ⟨r, 0, if r = 0 then 1 else 0, 0, 0, 0, false, 0, false, false, 0, 0, false, 0⟩

/-- One step of the `KAlgorithm` `pK` on an encoded state: decode (`PSt.dec`), step by
`pStepS`, re-encode the new state (`PSt.enc`); the move passes through. `pStep_enc` states this
on the code of a record, and `run_inv` uses it to follow a run through the records. -/
def pStep (k s : ℕ) (v : View) : ℕ × Move :=
  let r := pStepS k (PSt.dec s) v
  (r.1.enc, r.2)

/-- The output of the protocol at a state: the learned ring size once `nv ≠ 0`, `none` before.
The protocol has no halted test (`pK.halted` is constantly `false`), so the read-out is taken
from the state and not through `KAlgorithm.halted`. -/
def pOut (_k s : ℕ) : Option ℕ :=
  if (PSt.dec s).nv = 0 then none else some (PSt.dec s).nv

/-- The protocol as a knows-`k` algorithm: the step is `pStep`; `init` is the dummy `0` and
`halted` the constant `false`, because the run is fixed by `IsRun` from the gathered start
through `pInit`, and the final modes `3`/`4` stay put instead of halting. -/
def pK : KAlgorithm := ⟨fun _ => 0, fun _ _ => false, pStep⟩


/-- A well-formed gathered start (the part of `GStartOk` the protocol reads): the ring has at
least `3` nodes, the agents are `4 ≤ k ≤ n` in number, their homes are distinct and their ranks
are distinct values below `k` (hence exactly `0, …, k - 1`). -/
def StartOk (n k : ℕ) (home : Fin k → ZMod n) (rk : Fin k → ℕ) : Prop :=
  3 ≤ n ∧ 4 ≤ k ∧ k ≤ n ∧ Function.Injective home ∧ Function.Injective rk ∧ ∀ i, rk i < k

/-- `c` is the synchronous run of the protocol from the gathered start on `x` (agent `i` with
rank `rk i`, blocked flags `bl`), tokens on `home`, the edge `e t` missing in step `t`: round
`0` puts every agent on `x` in the state `pInit k (rk i) (mm i)`, and every round applies
`Conf.nextN pK` with the orientation `.undirected`, all agents active (`fun _ => true`) and the
missing edge `e t`. The memory `mm` is passed to `pInit` and not read. -/
def IsRun (n k : ℕ) (home : Fin k → ZMod n) (x : ZMod n) (rk mm : Fin k → ℕ)
    (bl : Fin k → Bool) (e : ℕ → Option (ZMod n)) (c : ℕ → Conf n k ℕ) : Prop :=
  c 0 = ⟨fun _ => x, fun i => pInit k (rk i) (mm i), bl⟩ ∧
    ∀ t, c (t + 1) = (c t).nextN pK .undirected n k home (fun _ => true) (e t)

/-- The bounds every state of a run satisfies at round `t`. -/
def Inv (k t : ℕ) (s : PSt) : Prop :=
  s.t = t ∧ s.rk < k ∧ s.mode ≤ 4 ∧ s.D ≤ t ∧ s.f ≤ t ∧ s.c ≤ t + 1 ∧ s.lm ≤ t ∧ s.nv ≤ t ∧
    s.s ≤ t ∧ s.pc ≤ k

/-- `Inv` survives one `wStep` of a minor in mode `0` (a counter-clockwise sweep): the step
writes the round `t`, the mode (to `2` on a meeting, to `1` on a block) and `D`, `f`, `c`,
`nv` (`tokMove`, `tokStart`), and reads the view only through
`v.agents`, `v.blocked` and `v.token`, so `v.agents ≤ k` is all it needs of the configuration.
One of the five mode cases of `step_inv`. -/
theorem w_inv0 {k t : ℕ} {s : PSt} {v : View} (h : Inv k t s) (_hv : v.agents ≤ k)
    (hm : s.mode = 0) : Inv k (t + 1) (wStep k s v).1 := by
  obtain ⟨ht, hrk, hmo, hD, hf, hc, hlm, hnv, hs, hpc⟩ := h
  subst ht
  unfold wStep
  simp (config := {zeta := false}) only [hm]
  dsimp only [tokStart, tokMove]
  (try split_ifs) <;> simp only [Inv, true_and] <;> omega

set_option maxHeartbeats 2000000 in
/-- `Inv` survives one `mStep` of a major in mode `0` (uninformed): the sweep fields, the
meeting history `lm`, `hl`, `ab`, the token count and the side count `(t - s.lm) / 2` stay
below `t + 1`, and a learned `nv` is kept. The deadline `Ttell` is read only in mode `1`.
One of the five mode cases of `step_inv`; it is the one that needs the raised heartbeat. -/
theorem m_inv0 {k t : ℕ} {s : PSt} {v : View} (h : Inv k t s) (_hv : v.agents ≤ k)
    (hm : s.mode = 0) : Inv k (t + 1) (mStep k s v).1 := by
  obtain ⟨ht, hrk, hmo, hD, hf, hc, hlm, hnv, hs, hpc⟩ := h
  subst ht
  unfold mStep
  simp (config := {zeta := false}) only [hm]
  dsimp only [tokStart, tokMove, tellStart, tellStep]
  (try split_ifs) <;> simp only [Inv, true_and] <;> omega

/-- `Inv` survives one `wStep` of a minor in mode `1` (a clockwise sweep): the same fields as
in mode `0`, the blocked branch only advancing the round. One of the five mode cases of
`step_inv`. -/
theorem w_inv1 {k t : ℕ} {s : PSt} {v : View} (h : Inv k t s) (_hv : v.agents ≤ k)
    (hm : s.mode = 1) : Inv k (t + 1) (wStep k s v).1 := by
  obtain ⟨ht, hrk, hmo, hD, hf, hc, hlm, hnv, hs, hpc⟩ := h
  subst ht
  unfold wStep
  simp (config := {zeta := false}) only [hm]
  dsimp only [tokStart, tokMove]
  (try split_ifs) <;> simp only [Inv, true_and] <;> omega

/-- `Inv` survives one `mStep` of a major in mode `1` (informed): the step writes the meeting
history and either keeps mode `1` or starts TellN (`tellStart`, mode `2`); the deadline
`s.s + Ttell s.nv` only decides between moving and staying. One of the five mode cases of
`step_inv`. -/
theorem m_inv1 {k t : ℕ} {s : PSt} {v : View} (h : Inv k t s) (_hv : v.agents ≤ k)
    (hm : s.mode = 1) : Inv k (t + 1) (mStep k s v).1 := by
  obtain ⟨ht, hrk, hmo, hD, hf, hc, hlm, hnv, hs, hpc⟩ := h
  subst ht
  unfold mStep
  simp (config := {zeta := false}) only [hm]
  dsimp only [tokStart, tokMove, tellStart, tellStep]
  (try split_ifs) <;> simp only [Inv, true_and] <;> omega

/-- `Inv` survives one `wStep` of a minor in mode `2` (listening): either it switches to the
receiving mode `3`, recording the round in `lm` and the agent count in `pc` (≤ `k`), or
`tokStart` restarts the sweep in mode `0`. One of the five mode cases of `step_inv`. -/
theorem w_inv2 {k t : ℕ} {s : PSt} {v : View} (h : Inv k t s) (_hv : v.agents ≤ k)
    (hm : s.mode = 2) : Inv k (t + 1) (wStep k s v).1 := by
  obtain ⟨ht, hrk, hmo, hD, hf, hc, hlm, hnv, hs, hpc⟩ := h
  subst ht
  unfold wStep
  simp (config := {zeta := false}) only [hm]
  dsimp only [tokStart, tokMove]
  (try split_ifs) <;> simp only [Inv, true_and] <;> omega

/-- `Inv` survives one `mStep` of a major in mode `2` (the TellN pulse): `tellStep` writes only
the away flag `aw` and the mode, the round being advanced. One of the five mode cases of
`step_inv`. -/
theorem m_inv2 {k t : ℕ} {s : PSt} {v : View} (h : Inv k t s) (_hv : v.agents ≤ k)
    (hm : s.mode = 2) : Inv k (t + 1) (mStep k s v).1 := by
  obtain ⟨ht, hrk, hmo, hD, hf, hc, hlm, hnv, hs, hpc⟩ := h
  subst ht
  unfold mStep
  simp (config := {zeta := false}) only [hm]
  dsimp only [tokStart, tokMove, tellStart, tellStep]
  (try split_ifs) <;> simp only [Inv, true_and] <;> omega

/-- `Inv` survives one `wStep` of a minor in mode `3` (receiving): either the count `pc` is
raised to `v.agents` (at most `k`; `pc` never decreases), or the mode becomes `4` and a first
read-out sets `nv = s.t - s.lm - 3`, which is at most the new round.
One of the five mode cases of `step_inv`. -/
theorem w_inv3 {k t : ℕ} {s : PSt} {v : View} (h : Inv k t s) (_hv : v.agents ≤ k)
    (hm : s.mode = 3) : Inv k (t + 1) (wStep k s v).1 := by
  obtain ⟨ht, hrk, hmo, hD, hf, hc, hlm, hnv, hs, hpc⟩ := h
  subst ht
  unfold wStep
  simp (config := {zeta := false}) only [hm]
  dsimp only [tokStart, tokMove]
  (try split_ifs) <;> simp only [Inv, true_and] <;> omega

/-- `Inv` survives one `mStep` of a major in mode `3` (done): only the round and the meeting flag
`mlp` change. One of
the five mode cases of `step_inv`. -/
theorem m_inv3 {k t : ℕ} {s : PSt} {v : View} (h : Inv k t s) (_hv : v.agents ≤ k)
    (hm : s.mode = 3) : Inv k (t + 1) (mStep k s v).1 := by
  obtain ⟨ht, hrk, hmo, hD, hf, hc, hlm, hnv, hs, hpc⟩ := h
  subst ht
  unfold mStep
  simp (config := {zeta := false}) only [hm]
  dsimp only [tokStart, tokMove, tellStart, tellStep]
  simp only [Inv, true_and]; omega

/-- `Inv` survives one `wStep` of a minor in mode `4` (done): only the round advances. One of
the five mode cases of `step_inv`. -/
theorem w_inv4 {k t : ℕ} {s : PSt} {v : View} (h : Inv k t s) (_hv : v.agents ≤ k)
    (hm : s.mode = 4) : Inv k (t + 1) (wStep k s v).1 := by
  obtain ⟨ht, hrk, hmo, hD, hf, hc, hlm, hnv, hs, hpc⟩ := h
  subst ht
  unfold wStep
  simp (config := {zeta := false}) only [hm]
  dsimp only [tokStart, tokMove]
  (try split_ifs) <;> simp only [Inv, true_and] <;> omega

/-- `Inv` survives one `mStep` of a major in mode `4` (done): only the round and the meeting flag
`mlp` change. One of
the five mode cases of `step_inv`. -/
theorem m_inv4 {k t : ℕ} {s : PSt} {v : View} (h : Inv k t s) (_hv : v.agents ≤ k)
    (hm : s.mode = 4) : Inv k (t + 1) (mStep k s v).1 := by
  obtain ⟨ht, hrk, hmo, hD, hf, hc, hlm, hnv, hs, hpc⟩ := h
  subst ht
  unfold mStep
  simp (config := {zeta := false}) only [hm]
  dsimp only [tokStart, tokMove, tellStart, tellStep]
  simp only [Inv, true_and]; omega

/-- `Inv` survives one protocol step: the rank decides the step (`pStepS`: rank `0` is the
minor, `wStep`; any other rank is a major, `mStep`), the mode is one of `0`-`4` by `Inv`, and
`v.agents ≤ k` is the only fact about the configuration a step needs. -/
theorem step_inv {k t : ℕ} {s : PSt} {v : View} (h : Inv k t s) (hv : v.agents ≤ k) :
    Inv k (t + 1) (pStepS k s v).1 := by
  have hmo := h.2.2.1
  by_cases h0 : s.rk = 0
  · rw [show pStepS k s v = wStep k s v by simp only [pStepS, h0, ↓reduceIte]]
    obtain hm | hm | hm | hm | hm :
        s.mode = 0 ∨ s.mode = 1 ∨ s.mode = 2 ∨ s.mode = 3 ∨ s.mode = 4 := by omega
    exacts [w_inv0 h hv hm, w_inv1 h hv hm, w_inv2 h hv hm, w_inv3 h hv hm, w_inv4 h hv hm]
  · rw [show pStepS k s v = mStep k s v by simp only [pStepS, h0, ↓reduceIte]]
    obtain hm | hm | hm | hm | hm :
        s.mode = 0 ∨ s.mode = 1 ∨ s.mode = 2 ∨ s.mode = 3 ∨ s.mode = 4 := by omega
    exacts [m_inv0 h hv hm, m_inv1 h hv hm, m_inv2 h hv hm, m_inv3 h hv hm, m_inv4 h hv hm]

/-- `pStep` on the code of a record is the code of the record that `pStepS` returns: `PSt.dec`
after `PSt.enc` is the identity (`dec_enc`). Used by `run_inv` to follow the run through the
records. -/
theorem pStep_enc (k : ℕ) (s : PSt) (v : View) : (pStep k s.enc v).1 = (pStepS k s v).1.enc := by
  simp only [pStep, dec_enc]

/-- **The round invariant of a run**: from a well-formed gathered start (`StartOk`) and a run
of the protocol from it (`IsRun`), at every round `t` and for every agent `i` the agent's `ℕ`
state is the code of a record `s` with `Inv k t s`: the record's round is `t`, the rank is
below `k`, the mode at most `4`, `D`, `f`, `lm`, `nv` and `s` at most the round, `c` at most the round
plus one, and `pc` at most `k`.
Induction on the round: the base case is `pInit` with the bounds of `StartOk`, the step is
`step_inv`, and `v.agents ≤ k` comes from at most `k` agents standing on one node
(`Finset.card_filter_le`). It is where `protocol_count` takes the bounds of its state count
from. -/
theorem run_inv {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hS : StartOk n k home rk) (hR : IsRun n k home x rk mm bl e c) :
    ∀ t i, ∃ s : PSt, (c t).st i = s.enc ∧ Inv k t s
  | 0, i => by
    refine ⟨⟨rk i, 0, if rk i = 0 then 1 else 0, 0, 0, 0, false, 0, false, false, 0, 0, false, 0⟩,
      by rw [hR.1]; simp only [pInit], ?_⟩
    have := hS.2.2.2.2.2 i
    simp only [Inv, true_and]
    split_ifs <;> omega
  | t + 1, i => by
    obtain ⟨s, hs, hinv⟩ := run_inv hS hR t i
    refine ⟨(pStepS k s (viewOf home (c t) i)).1, ?_, step_inv hinv ?_⟩
    · rw [hR.2 t]
      have h1 : ((c t).nextN pK .undirected n k home (fun _ => true) (e t)).st i =
          (pStep k ((c t).st i) (viewOf home (c t) i)).1 := by
        simp [Conf.nextN, pK]
      rw [h1, hs, pStep_enc]
    · show (Finset.univ.filter fun j => (c t).pos j = (c t).pos i).card ≤ k
      exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])

/-- The encoding of a bounded record: rank `< k`, mode `< 5`, the count `pc < k + 1`, seven
counters `< T + 2`, four flags, put into the fields of `PSt` and coded by `PSt.enc`. It is the
image whose size `protocol_count` counts: by `run_inv` every state of a run up to round `T` is
the code of such a record. -/
def gEnc {k T : ℕ} (a : Fin k × Fin 5 × Fin (k + 1) × (Fin 7 → Fin (T + 2)) × (Fin 4 → Bool)) :
    ℕ :=
  PSt.enc ⟨a.1.val, (a.2.2.2.1 0).val, a.2.1.val, (a.2.2.2.1 1).val, (a.2.2.2.1 2).val,
    (a.2.2.2.1 3).val, a.2.2.2.2 0, (a.2.2.2.1 4).val, a.2.2.2.2 1, a.2.2.2.2 2,
    (a.2.2.2.1 5).val, (a.2.2.2.1 6).val, a.2.2.2.2 3, a.2.2.1.val⟩

/-- The arithmetic of the state count: for `4 ≤ k ≤ n` the number
`k * (5 * ((k + 1) * ((T + 2) ^ 7 * 2 ^ 4)))` of bounded records is at most
`(T + 1) ^ 60 * 2 ^ (60 * (k * Nat.log2 n) + 60)`. It uses `k ≤ 2 ^ k` and `k + 1 ≤ 2 ^ k`
(`Nat.lt_two_pow_self`) for the rank and the count, `1 ≤ Nat.log2 n` for `k ≥ 1`, and
`T + 2 ≤ 2 * (T + 1)` for the seven counters' `(T + 1) ^ 60`. -/
theorem count_arith (n k T : ℕ) (hk : 4 ≤ k) (hkn : k ≤ n) :
    k * (5 * ((k + 1) * ((T + 2) ^ 7 * 2 ^ 4))) ≤
      (T + 1) ^ 60 * 2 ^ (60 * (k * Nat.log2 n) + 60) := by
  have hl : 1 ≤ Nat.log2 n := (Nat.le_log2 (by omega)).2 (by omega)
  have hk1 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have hk0 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
  have hkk : k * (k + 1) ≤ 2 ^ (60 * (k * Nat.log2 n)) := by
    calc k * (k + 1) ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul hk0 hk1
      _ = 2 ^ (2 * k) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (60 * (k * Nat.log2 n)) :=
        Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hP : (T + 2) ^ 7 ≤ 128 * (T + 1) ^ 60 := by
    calc (T + 2) ^ 7 ≤ (2 * (T + 1)) ^ 7 := Nat.pow_le_pow_left (by omega) 7
      _ = 128 * (T + 1) ^ 7 := by ring
      _ ≤ 128 * (T + 1) ^ 60 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))
  rw [pow_add]
  calc k * (5 * ((k + 1) * ((T + 2) ^ 7 * 2 ^ 4)))
      = 80 * (k * (k + 1)) * (T + 2) ^ 7 := by ring
    _ ≤ 80 * 2 ^ (60 * (k * Nat.log2 n)) * (128 * (T + 1) ^ 60) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hkk) hP
    _ = 10240 * (2 ^ (60 * (k * Nat.log2 n)) * (T + 1) ^ 60) := by ring
    _ ≤ 2 ^ 60 * (2 ^ (60 * (k * Nat.log2 n)) * (T + 1) ^ 60) :=
        Nat.mul_le_mul_right _ (by norm_num)
    _ = (T + 1) ^ 60 * (2 ^ (60 * (k * Nat.log2 n)) * 2 ^ 60) := by ring

/-- **The state count**: by round `T` at most `(T + 1) ^ 60 * 2 ^ (60 k log₂ n + 60)` states
occur (every field of `PSt.dec` is at most `T + 1`, the rank below `k`, the count below
`k + 1`). -/
theorem protocol_count (n k : ℕ) (home : Fin k → ZMod n) (T : ℕ) : ∃ S : Finset ℕ,
    S.card ≤ (T + 1) ^ 60 * 2 ^ (60 * (k * Nat.log2 n) + 60) ∧
    ∀ (x : ZMod n) (rk mm : Fin k → ℕ) (bl : Fin k → Bool) (e : ℕ → Option (ZMod n))
      (c : ℕ → Conf n k ℕ), StartOk n k home rk → IsRun n k home x rk mm bl e c →
      ∀ t ≤ T, ∀ i, (c t).st i ∈ S := by
  by_cases hk : 4 ≤ k ∧ k ≤ n
  · refine ⟨Finset.univ.image (gEnc (k := k) (T := T)), ?_, ?_⟩
    · refine Finset.card_image_le.trans (le_trans (le_of_eq ?_) (count_arith n k T hk.1 hk.2))
      rw [Finset.card_univ]
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    · intro x rk mm bl e c hS hR t htT i
      obtain ⟨s, hs, ht, hrk, hmo, hD, hf, hc, hlm, hnv, hss, hpc⟩ := run_inv hS hR t i
      rw [hs]
      refine Finset.mem_image.2 ⟨(⟨s.rk, hrk⟩, ⟨s.mode, by omega⟩, ⟨s.pc, by omega⟩,
        ![⟨s.t, by omega⟩, ⟨s.D, by omega⟩, ⟨s.f, by omega⟩, ⟨s.c, by omega⟩, ⟨s.lm, by omega⟩,
          ⟨s.nv, by omega⟩, ⟨s.s, by omega⟩], ![s.mlp, s.hl, s.ab, s.aw]),
        Finset.mem_univ _, ?_⟩
      rfl
  · refine ⟨∅, by simp, ?_⟩
    intro x rk mm bl e c hS
    exact absurd ⟨hS.2.1, hS.2.2.1⟩ hk

end MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GProtocol
