module

public import MobilityMatters.Survey.BlackHoleSearch.Shared.Helpers15
public import MobilityMatters.Survey.BlackHoleSearch.TokensLivelockIniRank

@[expose] public section

/-!
# Dobrev et al. (2013), Lemma 14 (p. 43): a Suspend-departure rank on a frozen board

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013) 28–45 [Dobrev2013Tokens], Alg. 1
(p. 32), Alg. 6 Suspend (p. 37), Alg. 5 Grab-Token (p. 36), rule R4 (p. 35), Lemma 14 (p. 43).
Piece of hub #3258 (`TokensLivelockDepSuspend.dobrev_suspend_departures_stop`).

On one reachable event that changes no token place and keeps agent `i`'s map, a rank of `i` does
not increase, and it strictly decreases when the event is a departure of `i` (status `transit`
after it) whose new memory has a `sus0`–`sus5` frame, no grab frame and no Explore/Verify frame.

Intended rank (a hint, not part of the statement). On a frozen board the view of `i` depends
only on its node, entry port and its own memory, so `i` follows one deterministic run. In it:
`sus0` leaves only by its put on the centre of H (changes the places; the guard keeps the state
otherwise); `sus1` follows only that put; `sus2` goes to `grab0` (carried = 0 after the put, so
Grab-Token can only end by a take), to the take of the flag branch (changes the places), or to the
progress scan `scan _ _ true`, which visits each map node by its safe-tree route and returns home
(bounded by map length, route lengths, trace length; `home` pops the trace in `arrive`), then
`sus3` → `grab0` or `sus4` (waits, or `grab0`); `sus5` follows only the take. Entering Suspend
from `mainLoop` ends at `sus0` after one `home` walk (≤ trace length moves), which then blocks;
only `r4auto` at H can release it, and it sets `sr1`, after which it never fires again. So a
rank such as `(if sr1 then 0 else W) + (remaining Suspend-category moves of the current run)`,
with `W` above one home walk plus one progress scan, is expected to work. Tools: `MemReach`
(`TokensLivelockCentreMemReach`, `TokensLivelockCentreReach.reachable_memReach`), the rank pattern
of `TokensLivelockSuspendRank` (`mu_compute`, `step_other_state`, `own_rank`),
`guard_fires_keeps_state`, `TokensLivelockIniRank` (same statement shape for Initialize).

| Source | Lean name | Status |
|---|---|---|
| Lemma 14 (p. 43), Alg. 6 (p. 37): Suspend-departure rank on a frozen board | `dobrev_sus_dep_rank` | PROVED |
| Alg. 1, 6 (pp. 32, 37): the stack shapes of an agent with Suspend frames | `SShape`, `inv_reach` | DEFINED; invariant PROVED (every `Reachable` configuration) |
| Alg. 1 (p. 32): the main scan enters Suspend (`scan _ false false`) only after a walk home, with an empty trace | `ChainS`, `JX`, `SJ`, `step1_J`, `exec_J`, `inv_reach` | PROVED |
| one control frame / the frame interpreter / one core step from such a stack | `step_sg`, `exec_good`, `core_good`, `core_rule_good` | PROVED |
| no frame outside Suspend pushes a Suspend frame, except the end of the main scan | `step1_free` | PROVED |
| own step through the guard on an unchanged board | `own_rank` | PROVED |

Proof (hub #3318). The rank is `mu` = `srk` of the decoded memory = `scost t map stk`, with `t`
the trace length after the pending arrival (`TokensLivelockIniRank.tlE`) and `sSum map x` the
moves of the progress scan from map node `x` on (`Σ_{y ≥ x} (2·|route to y| + 1)`): `t` at
`[home, sus0] ++ B` and `[home, sus3] ++ B`; `t + 3 + sSum 0` at `sus1`; `t + 1 + sSum 0` at
`sus2`; `t + sSum x` at `[scan x false true, sus3]` and `[home, scan x false true, sus3]`;
`2|ps| + t + 1 + sSum (x+1)` at `[route ps, scan x true true, sus3]`; `t + 1 + sSum (x+1)` at
`[scan x true true, sus3]`; `0` otherwise (`sus0`, `sus3`, `sus4`, `sus5`, no Suspend frame).
`SShape` lists these segments over a stack `B` without Suspend frames; it holds on every reachable
configuration. The only entry into Suspend is the end of the main scan (`scan x false false`),
which runs with an empty trace (`ChainS`: that frame sits only directly under `home`), so it
enters at cost `0`; `sus0` leaves only by its put and `sus2` by `grab0`, the scan or its take;
on an event that leaves the places unchanged the reply has no centre operation
(`TokensLivelockIniRank.chosen_frozen`, `noOp2_of_conv`), every control step keeps or lowers the
cost, and every move from a Suspend segment lowers it (`home` pops the trace in `arrive`, `route`
pops a port, `sus1` goes back once). R4 (`r4auto`) and the exits into Grab-Token lead to stacks
without Suspend frames (cost `0`). The map hypothesis is not needed. Standard axioms only.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLivelockSusDepRank
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-! ## The Suspend frames and the rank -/

/-- The Suspend frames (Alg. 6). -/
def SusF : Fr → Bool
  | .sus0 => true
  | .sus1 => true
  | .sus2 => true
  | .sus3 => true
  | .sus4 => true
  | .sus5 => true
  | _ => false

/-- Length of the safe-tree route to map node `x`. -/
def plen (mp : List NodeRec) (x : ℕ) : ℕ := (pathSteps mp mp.length x).length

/-- The scan cost over the next `k` map nodes starting at `x`, for the map `mp`.
`sc mp 0 x = 0` for every `x`. For `k + 1`, it adds `2 * plen mp x + 1` — twice the
length of the safe-tree route to `x` (`plen`) plus one — and recurses on `k` at the
next map node `x + 1`. Hence `sc mp k x` sums that term over the `k` nodes
`x, x + 1, …, x + k - 1` (no term when `k = 0`). -/
def sc (mp : List NodeRec) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => 2 * plen mp x + 1 + sc mp k (x + 1)

/-- Moves of the progress scan from map node `x` on (route there, walk home), from H.
` sSum mp x` is `sc mp (mp.length - x) x`: the scan cost (`sc`) over the remaining
`mp.length - x` map nodes `x, x + 1, …`, starting at `x`. When `x ≥ mp.length`
the count is `0` by natural-number subtraction, so `sSum mp x = 0`. -/
def sSum (mp : List NodeRec) (x : ℕ) : ℕ := sc mp (mp.length - x) x

/-- One step of the progress scan. If `x < mp.length`, so there is a next map node
`x + 1`, then `sSum mp x` unfolds to the term for `x` itself plus the scan from
the next node: `2 * plen mp x + 1 + sSum mp (x + 1)`. -/
theorem sSum_lt (mp : List NodeRec) (x : ℕ) (hx : x < mp.length) :
    sSum mp x = 2 * plen mp x + 1 + sSum mp (x + 1) := by
  unfold sSum
  obtain ⟨k, hk⟩ : ∃ k, mp.length - x = k + 1 := ⟨mp.length - x - 1, by omega⟩
  have hk' : mp.length - (x + 1) = k := by omega
  rw [hk, hk', sc]

/-- The cost of a Suspend stack, with `t` the trace length and `mp` the map. -/
def scost (t : ℕ) (mp : List NodeRec) : List Fr → ℕ
  | .home :: .sus0 :: _ => t
  | .sus1 :: _ => t + 3 + sSum mp 0
  | .sus2 :: _ => t + 1 + sSum mp 0
  | .scan x false true :: .sus3 :: _ => t + sSum mp x
  | .route ps :: .scan x true true :: .sus3 :: _ => 2 * ps.length + t + 1 + sSum mp (x + 1)
  | .scan x true true :: .sus3 :: _ => t + 1 + sSum mp (x + 1)
  | .home :: .scan x false true :: .sus3 :: _ => t + sSum mp x
  | .home :: .sus3 :: _ => t
  | _ => 0

/-- The `scost` of a stack headed by `.home :: .sus0` (the remaining frames `B` are
irrelevant) is the trace length `t`. This is the first clause of `scost`. -/
theorem sc_h0 (t : ℕ) (mp : List NodeRec) (B : List Fr) :
    scost t mp (.home :: .sus0 :: B) = t := rfl
/-- A bare `.sus0` head (not under `.home`) matches no `scost` clause, so its
`scost` is `0`, independently of `t`, `mp` and the rest of the stack `B`. -/
theorem sc_s0 (t : ℕ) (mp : List NodeRec) (B : List Fr) : scost t mp (.sus0 :: B) = 0 := rfl
/-- The `scost` of a stack headed by `.sus1` is `t + 3 + sSum mp 0`: the trace
length `t`, three further moves, and the whole progress scan from map node `0`.
The rest of the stack `B` is irrelevant. -/
theorem sc_s1 (t : ℕ) (mp : List NodeRec) (B : List Fr) :
    scost t mp (.sus1 :: B) = t + 3 + sSum mp 0 := rfl
/-- The `scost` of a stack headed by `.sus2` is `t + 1 + sSum mp 0`: the trace
length `t`, one further move, and the whole progress scan from map node `0`.
The rest of the stack `B` is irrelevant. -/
theorem sc_s2 (t : ℕ) (mp : List NodeRec) (B : List Fr) :
    scost t mp (.sus2 :: B) = t + 1 + sSum mp 0 := rfl
/-- The `scost` of a stack headed by `.scan x false true :: .sus3` is
`t + sSum mp x`: the trace length `t` plus the progress scan from map node `x`.
The rest of the stack `B` is irrelevant. -/
theorem sc_p1 (t : ℕ) (mp : List NodeRec) (x : ℕ) (B : List Fr) :
    scost t mp (.scan x false true :: .sus3 :: B) = t + sSum mp x := rfl
/-- The `scost` of a stack headed by `.route ps :: .scan x true true :: .sus3` is
`2 * ps.length + t + 1 + sSum mp (x + 1)`: twice the route length, the trace
length `t`, one further move, and the progress scan from the next map node
`x + 1`. The rest of the stack `B` is irrelevant. -/
theorem sc_p2 (t : ℕ) (mp : List NodeRec) (ps : List ℕ) (x : ℕ) (B : List Fr) :
    scost t mp (.route ps :: .scan x true true :: .sus3 :: B) =
      2 * ps.length + t + 1 + sSum mp (x + 1) := rfl
/-- The `scost` of a stack headed by `.scan x true true :: .sus3` (with no route
frame above it) is `t + 1 + sSum mp (x + 1)`: the trace length `t`, one further
move, and the progress scan from the next map node `x + 1`. The rest of the
stack `B` is irrelevant. -/
theorem sc_p3 (t : ℕ) (mp : List NodeRec) (x : ℕ) (B : List Fr) :
    scost t mp (.scan x true true :: .sus3 :: B) = t + 1 + sSum mp (x + 1) := rfl
/-- The `scost` of a stack headed by `.home :: .scan x false true :: .sus3` is
`t + sSum mp x`: the trace length `t` plus the progress scan from map node `x`.
The rest of the stack `B` is irrelevant. -/
theorem sc_p4 (t : ℕ) (mp : List NodeRec) (x : ℕ) (B : List Fr) :
    scost t mp (.home :: .scan x false true :: .sus3 :: B) = t + sSum mp x := rfl
/-- The `scost` of a stack headed by `.home :: .sus3` is the trace length `t`.
The rest of the stack `B` is irrelevant. -/
theorem sc_p5 (t : ℕ) (mp : List NodeRec) (B : List Fr) :
    scost t mp (.home :: .sus3 :: B) = t := rfl
/-- A bare `.sus3` head (not under `.home` or a `scan` frame) matches no `scost`
clause, so its `scost` is `0`, independently of `t`, `mp` and the rest of the
stack `B`. -/
theorem sc_s3 (t : ℕ) (mp : List NodeRec) (B : List Fr) : scost t mp (.sus3 :: B) = 0 := rfl
/-- A bare `.sus4` head matches no `scost` clause, so its `scost` is `0`, independently of `t`, `mp` and the rest of the stack `B`. -/
theorem sc_s4 (t : ℕ) (mp : List NodeRec) (B : List Fr) : scost t mp (.sus4 :: B) = 0 := rfl
/-- A bare `.sus5` head matches no `scost` clause, so its `scost` is `0`, independently of `t`, `mp` and the rest of the stack `B`. -/
theorem sc_s5 (t : ℕ) (mp : List NodeRec) (B : List Fr) : scost t mp (.sus5 :: B) = 0 := rfl

/-- If `s` contains no Suspend frame, as tested by `s.any SusF = false`, then the Suspend cost `scost t mp s` is `0`, independently of the trace length `t` and the map `mp`. -/
theorem scost_free (t : ℕ) (mp : List NodeRec) (s : List Fr) (h : s.any SusF = false) :
    scost t mp s = 0 := by
  unfold scost
  split <;> simp_all [SusF]

/-- `scost` is monotone in the trace length: if `t ≤ t'`, then `scost t mp s ≤ scost t' mp s` for the same map `mp` and stack `s`. -/
theorem scost_mono {t t' : ℕ} (h : t ≤ t') (mp : List NodeRec) (s : List Fr) :
    scost t mp s ≤ scost t' mp s := by
  unfold scost
  split <;> omega

/-- The rank of a memory: `scost` with the trace length after the pending arrival. -/
def srk (m : Mem) : ℕ := scost (TokensLivelockIniRank.tlE m) m.map m.stk

/-- If `m` has no pending move (`m.pending = none`), its rank `srk m` is `scost` of its stack at the current trace length `m.trace.length`, with `m.map` as the map. -/
theorem srk_none (m : Mem) (h : m.pending = none) : srk m = scost m.trace.length m.map m.stk := by
  rw [srk, TokensLivelockIniRank.tlE_none m h]

/-- Setting a pending move `some p` in `m` gives a rank no larger than `scost` at trace length `m.trace.length + 1`, for the same map `m.map` and stack `m.stk`; the bound does not depend on which port `p` is pending. -/
theorem srk_go_le (m : Mem) (p : ℕ) :
    srk { m with pending := some p } ≤ scost (m.trace.length + 1) m.map m.stk :=
  scost_mono (TokensLivelockIniRank.tlE_go_le m p) _ _

/-- If `m.trace = s :: t` and the pending move is `some s.2`, the second component of the head trace entry `s`, then the rank of the updated memory is `scost t.length m.map m.stk`: the head trace entry has been consumed, so only the remaining trace `t` contributes its length. -/
theorem srk_go_home (m : Mem) (s : ℕ × ℕ) (t : List (ℕ × ℕ)) (h : m.trace = s :: t) :
    srk { m with pending := some s.2 } = scost t.length m.map m.stk := by
  show scost (TokensLivelockIniRank.tlE { m with pending := some s.2 }) m.map m.stk = _
  rw [TokensLivelockIniRank.tlE_go_home m s t h]

/-- The stacks of an agent with respect to Suspend: no Suspend frame, or one of the Suspend
segments on top of a stack without Suspend frames. -/
inductive SShape : List Fr → Prop
  | free (s : List Fr) (h : s.any SusF = false) : SShape s
  | h0 (B : List Fr) (h : B.any SusF = false) : SShape (.home :: .sus0 :: B)
  | s0 (B : List Fr) (h : B.any SusF = false) : SShape (.sus0 :: B)
  | s1 (B : List Fr) (h : B.any SusF = false) : SShape (.sus1 :: B)
  | s2 (B : List Fr) (h : B.any SusF = false) : SShape (.sus2 :: B)
  | p1 (x : ℕ) (B : List Fr) (h : B.any SusF = false) : SShape (.scan x false true :: .sus3 :: B)
  | p2 (ps : List ℕ) (x : ℕ) (B : List Fr) (h : B.any SusF = false) :
      SShape (.route ps :: .scan x true true :: .sus3 :: B)
  | p3 (x : ℕ) (B : List Fr) (h : B.any SusF = false) : SShape (.scan x true true :: .sus3 :: B)
  | p4 (x : ℕ) (B : List Fr) (h : B.any SusF = false) :
      SShape (.home :: .scan x false true :: .sus3 :: B)
  | p5 (B : List Fr) (h : B.any SusF = false) : SShape (.home :: .sus3 :: B)
  | s3 (B : List Fr) (h : B.any SusF = false) : SShape (.sus3 :: B)
  | s4 (B : List Fr) (h : B.any SusF = false) : SShape (.sus4 :: B)
  | s5 (B : List Fr) (h : B.any SusF = false) : SShape (.sus5 :: B)

/-- `scan _ false false` sits inside a stack only directly under `.home`. -/
def ChainS : List Fr → Prop
  | [] => True
  | a :: l => (∀ x, l.head? = some (Fr.scan x false false) → a = Fr.home) ∧ ChainS l

/-- Invariant at the start of a frame: a head `scan _ false false` runs with an empty trace. -/
def JX (m : Mem) : Prop :=
  ChainS m.stk ∧ ∀ x, m.stk.head? = some (Fr.scan x false false) → m.trace = []

/-- The same invariant for a stored memory (with no pending move at such a head). -/
def SJ (m : Mem) : Prop :=
  ChainS m.stk ∧ ∀ x, m.stk.head? = some (Fr.scan x false false) → m.trace = [] ∧ m.pending = none

/-- The result invariant for one interpreter step: for an action result `.act _ a _ m'`, the new stack satisfies `ChainS`, and if its head is `Fr.scan x false false` for some `x` then `m'.trace = []` and the action `a` is `.wait`; for a control result `.ctl m'` or a finishing result `.fin _ m'`, the new memory satisfies `JX`. -/
def RJ : Res → Prop
  | .act _ a _ m' => ChainS m'.stk ∧
      ∀ x, m'.stk.head? = some (Fr.scan x false false) → m'.trace = [] ∧ a = .wait
  | .ctl m' => JX m'
  | .fin _ m' => JX m'

set_option maxHeartbeats 4000000 in
/-- One step of the frame interpreter preserves the scan-chain invariant: assuming `ChainS (fr :: m.stk)` and that `m.trace = []` whenever `fr` is `Fr.scan x false false` for some `x`, the result `step1 N Δ v m fr` satisfies `RJ`. -/
theorem step1_J (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (hch : ChainS (fr :: m.stk))
    (ht : ∀ x, fr = Fr.scan x false false → m.trace = []) : RJ (step1 N Δ v m fr) := by
  simp only [ChainS] at hch
  obtain ⟨hc1, hc2⟩ := hch
  cases fr
  case scan x here prog =>
    cases here <;> cases prog <;> simp only [step1] <;> (repeat' split) <;>
      simp_all [RJ, JX, ChainS, push]
  all_goals (simp only [step1]; (repeat' split) <;>
    simp_all [RJ, JX, ChainS, push, addNode, addQuasi])

/-- The interpreter preserves the scan-chain invariant for any fuel `f`: if `JX m`, then `exec N Δ v f m` satisfies `RJ`. -/
theorem exec_J (N Δ : ℕ) (v : NView) : ∀ (f : ℕ) (m : Mem), JX m → RJ (exec N Δ v f m)
  | 0, m, hJ => by
    simp only [exec]
    exact ⟨hJ.1, fun x hx => ⟨hJ.2 x hx, rfl⟩⟩
  | f + 1, m, hJ => by
    simp only [exec]
    split
    · exact ⟨hJ.1, fun x hx => ⟨hJ.2 x hx, rfl⟩⟩
    · rename_i fr rest hst
      have hch : ChainS (fr :: ({ m with stk := rest } : Mem).stk) := by
        show ChainS (fr :: rest); rw [← hst]; exact hJ.1
      have hj := step1_J N Δ v { m with stk := rest } fr hch
        (fun x hx => hJ.2 x (by rw [hst, hx]; rfl))
      generalize step1 N Δ v { m with stk := rest } fr = r at hj ⊢
      cases r with
      | ctl m' => exact exec_J N Δ v f m' hj
      | act o a wf m' => exact hj
      | fin g m' => exact hj

/-! ## One frame, the interpreter and the core rule -/

/-- A result is good relative to the bound `r0` when its new stack has Suspend shape `SShape` and its cost stays within `r0`. For an action result `.act o a _ m'`, this also requires that, when `o` has no centre operation (`TokensLivelockIniRank.NoOp2 o`), `scost m'.trace.length m'.map m'.stk ≤ r0`, and that for a move `a = .go p` the rank with `pending = some p` is at most `r0`, strictly below `r0` when `m'.stk` still contains a Suspend frame. For `.ctl m'` and `.fin _ m'`, the requirement is just the shape and `scost m'.trace.length m'.map m'.stk ≤ r0`. -/
def SGood (r0 : ℕ) : Res → Prop
  | .act o a _ m' => SShape m'.stk ∧ (TokensLivelockIniRank.NoOp2 o →
      scost m'.trace.length m'.map m'.stk ≤ r0 ∧ ∀ p, a = .go p →
        srk { m' with pending := some p } ≤ r0 ∧
        (m'.stk.any SusF = true → srk { m' with pending := some p } < r0))
  | .ctl m' => SShape m'.stk ∧ scost m'.trace.length m'.map m'.stk ≤ r0
  | .fin _ m' => SShape m'.stk ∧ scost m'.trace.length m'.map m'.stk ≤ r0

/-- A control result `.ctl m'` is `SGood r0` from the Suspend shape `hS` of `m'.stk` and the cost bound `h : scost m'.trace.length m'.map m'.stk ≤ r0`. -/
theorem g_ctl {r0 : ℕ} {m' : Mem} (hS : SShape m'.stk)
    (h : scost m'.trace.length m'.map m'.stk ≤ r0) : SGood r0 (.ctl m') := ⟨hS, h⟩

theorem g_fin {r0 : ℕ} {g : GMap} {m' : Mem} (hS : SShape m'.stk)
    (h : scost m'.trace.length m'.map m'.stk ≤ r0) : SGood r0 (.fin g m') := ⟨hS, h⟩

theorem g_wait {r0 : ℕ} {o : Option (Bool × Option ℕ)} {wf : List (Option ℕ)} {m' : Mem}
    (hS : SShape m'.stk) (h : scost m'.trace.length m'.map m'.stk ≤ r0) :
    SGood r0 (.act o .wait wf m') := ⟨hS, fun _ => ⟨h, fun q hq => by cases hq⟩⟩

theorem g_go {r0 : ℕ} {o : Option (Bool × Option ℕ)} {p : ℕ} {wf : List (Option ℕ)} {m' : Mem}
    (hS : SShape m'.stk) (h1 : scost m'.trace.length m'.map m'.stk ≤ r0)
    (h2 : srk { m' with pending := some p } < r0) : SGood r0 (.act o (.go p) wf m') :=
  ⟨hS, fun _ => ⟨h1, fun q hq => by cases hq; exact ⟨le_of_lt h2, fun _ => h2⟩⟩⟩

theorem g_op {r0 : ℕ} {bb : Bool} {a : GAct} {wf : List (Option ℕ)} {m' : Mem}
    (hS : SShape m'.stk) : SGood r0 (.act (some (bb, none)) a wf m') :=
  ⟨hS, fun h => by simp [TokensLivelockIniRank.NoOp2] at h⟩

theorem g_free {r0 : ℕ} {r : Res} (h : (TokensLivelockIniRank.resM r).stk.any SusF = false) :
    SGood r0 r := by
  cases r with
  | act o a wf m' =>
    simp only [TokensLivelockIniRank.resM] at h
    refine ⟨SShape.free _ h, fun _ => ⟨by rw [scost_free _ _ _ h]; omega, fun p _ => ⟨?_, ?_⟩⟩⟩
    · show scost _ m'.map m'.stk ≤ r0
      rw [scost_free _ _ _ h]; omega
    · intro hq; rw [h] at hq; cases hq
  | ctl m' =>
    simp only [TokensLivelockIniRank.resM] at h
    exact ⟨SShape.free _ h, by rw [scost_free _ _ _ h]; omega⟩
  | fin g m' =>
    simp only [TokensLivelockIniRank.resM] at h
    exact ⟨SShape.free _ h, by rw [scost_free _ _ _ h]; omega⟩

theorem good_mono {r0 r1 : ℕ} {r : Res} (h : SGood r0 r) (hle : r0 ≤ r1) : SGood r1 r := by
  cases r with
  | act o a wf m' =>
    exact ⟨h.1, fun hn => ⟨le_trans (h.2 hn).1 hle, fun p hp =>
      ⟨le_trans ((h.2 hn).2 p hp).1 hle, fun hq => lt_of_lt_of_le (((h.2 hn).2 p hp).2 hq) hle⟩⟩⟩
  | ctl m' => exact ⟨h.1, le_trans h.2 hle⟩
  | fin g m' => exact ⟨h.1, le_trans h.2 hle⟩

set_option maxHeartbeats 2000000 in
/-- No frame outside Suspend pushes a Suspend frame, except `scan _ false false`. -/
theorem step1_free (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (hfr : SusF fr = false)
    (hsc : ∀ x, fr ≠ Fr.scan x false false) (hm : m.stk.any SusF = false) :
    (TokensLivelockIniRank.resM (step1 N Δ v m fr)).stk.any SusF = false := by
  cases fr <;> simp only [SusF] at hfr
  case scan x here prog =>
    cases here <;> cases prog
    · exact absurd rfl (hsc x)
    all_goals (simp only [step1]; (repeat' split) <;>
      simp_all [TokensLivelockIniRank.resM, push, SusF])
  all_goals (simp only [step1]; (repeat' split) <;>
    simp_all [TokensLivelockIniRank.resM, push, SusF, addNode, addQuasi])

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
set_option maxHeartbeats 4000000 in
/-- **One control frame** from a Suspend-shaped stack: the shape is kept, the cost does not
increase, and every move without a centre operation strictly lowers it when the new stack has a
Suspend frame. -/
theorem step_sg (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (hS : SShape (fr :: m.stk))
    (hJ : ∀ x, fr = Fr.scan x false false → m.trace = []) :
    SGood (scost m.trace.length m.map (fr :: m.stk)) (step1 N Δ v m fr) := by
  obtain ⟨map, trace, pending, sr1, sr2, dang1, flag, abort, ex, stk⟩ := m
  simp only at hS hJ ⊢
  cases hS with
  | free _ hfree =>
    have h2 := hfree
    simp only [List.any_cons, Bool.or_eq_false_iff] at h2
    by_cases hsc : ∃ x, fr = Fr.scan x false false
    · obtain ⟨x, rfl⟩ := hsc
      have ht : trace = [] := hJ x rfl
      subst ht
      simp only [step1, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      split_ifs
      · exact g_fin (SShape.free _ h2.2) (by rw [scost_free _ _ _ h2.2]; omega)
      · exact g_ctl (SShape.h0 _ h2.2) (by simp [push, sc_h0])
      · exact g_free (by simp [TokensLivelockIniRank.resM, push, SusF, h2.2])
    · exact g_free (step1_free N Δ v _ fr h2.1 (fun x hx => hsc ⟨x, hx⟩) h2.2)
  | h0 B hB =>
    simp only [step1]
    cases trace with
    | nil => exact g_ctl (SShape.s0 _ hB) (by simp [sc_s0])
    | cons s t =>
      exact g_go (SShape.h0 _ hB) (by simp [push, sc_h0])
        (by rw [srk_go_home _ s t rfl]; simp [push, sc_h0])
  | s0 B hB =>
    simp only [step1]
    split_ifs
    · exact g_wait (SShape.s0 _ hB) (by simp [push, sc_s0])
    · split
      · exact g_wait (SShape.s0 _ hB) (by simp [push, sc_s0])
      · exact g_op (SShape.s1 _ hB)
  | s1 B hB =>
    simp only [step1]
    exact g_go (SShape.s2 _ hB) (by simp [push, sc_s1, sc_s2] <;> omega)
      (lt_of_le_of_lt (srk_go_le _ _) (by simp [push, sc_s1, sc_s2] <;> omega))
  | s2 B hB =>
    simp only [step1]
    split_ifs
    · exact g_free (by simp [TokensLivelockIniRank.resM, push, SusF, hB])
    · exact g_ctl (SShape.p1 _ _ hB) (by simp [push, sc_s2, sc_p1] <;> omega)
    · exact g_op (SShape.s5 _ hB)
  | p1 x B hB =>
    simp only [step1, Bool.not_false, ↓reduceIte]
    split_ifs with hx
    · exact g_ctl (SShape.s3 _ hB) (by simp [sc_s3])
    · refine g_ctl (SShape.p2 _ _ _ hB) ?_
      simp only [push, List.cons_append, List.nil_append, sc_p2, sc_p1, List.length_map]
      rw [sSum_lt map x (by omega)]
      unfold plen
      omega
  | p2 ps x B hB =>
    simp only [step1]
    cases ps with
    | nil => exact g_ctl (SShape.p3 _ _ hB) (by simp [sc_p3, sc_p2])
    | cons p ps =>
      exact g_go (SShape.p2 _ _ _ hB) (by simp [push, sc_p2] <;> omega)
        (lt_of_le_of_lt (srk_go_le _ _) (by simp [push, sc_p2] <;> omega))
  | p3 x B hB =>
    simp only [step1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · exact g_ctl (SShape.p5 _ hB) (by simp [push, sc_p5, sc_p3] <;> omega)
    · exact g_ctl (SShape.p4 _ _ hB) (by simp [push, sc_p4, sc_p3] <;> omega)
  | p4 x B hB =>
    simp only [step1]
    cases trace with
    | nil => exact g_ctl (SShape.p1 _ _ hB) (by simp [sc_p1, sc_p4])
    | cons s t =>
      exact g_go (SShape.p4 _ _ hB) (by simp [push, sc_p4])
        (by rw [srk_go_home _ s t rfl]; simp [push, sc_p4])
  | p5 B hB =>
    simp only [step1]
    cases trace with
    | nil => exact g_ctl (SShape.s3 _ hB) (by simp [sc_s3])
    | cons s t =>
      exact g_go (SShape.p5 _ hB) (by simp [push, sc_p5])
        (by rw [srk_go_home _ s t rfl]; simp [push, sc_p5])
  | s3 B hB =>
    simp only [step1]
    split_ifs
    · exact g_free (by simp [TokensLivelockIniRank.resM, push, SusF, hB])
    · exact g_ctl (SShape.s4 _ hB) (by simp [push, sc_s4])
  | s4 B hB =>
    simp only [step1]
    split_ifs
    · exact g_free (by simp [TokensLivelockIniRank.resM, push, SusF, hB])
    all_goals exact g_wait (SShape.s4 _ hB) (by simp [push, sc_s4])
  | s5 B hB =>
    simp only [step1]
    split_ifs
    · exact g_wait (SShape.s5 _ hB) (by simp [push, sc_s5])
    · exact g_free (by simp [TokensLivelockIniRank.resM, hB])

theorem exec_good (N Δ : ℕ) (v : NView) :
    ∀ (f : ℕ) (m : Mem), SShape m.stk → JX m →
      SGood (scost m.trace.length m.map m.stk) (exec N Δ v f m)
  | 0, m, hS, _ => by
    simp only [exec]
    exact g_wait hS le_rfl
  | f + 1, m, hS, hJ => by
    simp only [exec]
    split
    · exact g_wait hS le_rfl
    · rename_i fr rest hst
      have h1 : SShape (fr :: ({ m with stk := rest } : Mem).stk) := by
        show SShape (fr :: rest); rw [← hst]; exact hS
      have hJf : ∀ x, fr = Fr.scan x false false → ({ m with stk := rest } : Mem).trace = [] :=
        fun x hx => hJ.2 x (by rw [hst, hx]; rfl)
      have hch : ChainS (fr :: ({ m with stk := rest } : Mem).stk) := by
        show ChainS (fr :: rest); rw [← hst]; exact hJ.1
      have h2 := step_sg N Δ v { m with stk := rest } fr h1 hJf
      have hj := step1_J N Δ v { m with stk := rest } fr hch hJf
      have hcost : scost ({ m with stk := rest } : Mem).trace.length
          ({ m with stk := rest } : Mem).map (fr :: ({ m with stk := rest } : Mem).stk) =
          scost m.trace.length m.map m.stk := by
        show scost m.trace.length m.map (fr :: rest) = _
        rw [hst]
      rw [hcost] at h2
      generalize step1 N Δ v { m with stk := rest } fr = r at h2 hj ⊢
      cases r with
      | ctl m' => exact good_mono (exec_good N Δ v f m' h2.1 hj) h2.2
      | act o a wf m' => exact h2
      | fin g m' => exact h2


theorem r4auto_facts (u : NView) (m : Mem) :
    (r4auto u m).trace = m.trace ∧ (r4auto u m).map = m.map ∧
      ((r4auto u m).stk = m.stk ∨ (r4auto u m).stk.any SusF = false) := by
  unfold r4auto
  split
  · exact ⟨rfl, rfl, Or.inr (by simp [SusF])⟩
  · exact ⟨rfl, rfl, Or.inl rfl⟩

theorem start_J (u : NView) (m : Mem) (h : SJ m) :
    JX (r4auto u (arrive u m)) ∧ (r4auto u (arrive u m)).pending = none := by
  refine ⟨?_, (TokensProtocolTraceSound.r4auto_tp u _).2.trans
    (TokensProtocolTraceSound.arrive_pending u m)⟩
  have hA : JX (arrive u m) := by
    rcases hp : m.pending with _ | p
    · have e : arrive u m = m := by simp [arrive, hp]
      rw [e]
      exact ⟨h.1, fun x hx => (h.2 x hx).1⟩
    · refine ⟨by rw [arrive_stk]; exact h.1, fun x hx => ?_⟩
      rw [arrive_stk] at hx
      have := (h.2 x hx).2
      rw [hp] at this
      cases this
  unfold r4auto
  split
  · exact ⟨by simp [ChainS], fun x hx => by simp at hx⟩
  · exact hA

theorem core_good (N Δ : ℕ) (u : NView) (m : Mem) (hS : SShape m.stk) (hJ : SJ m) :
    SGood (scost (arrive u m).trace.length m.map m.stk) (exec N Δ u 256 (r4auto u (arrive u m))) := by
  obtain ⟨hJ1, -⟩ := start_J u m hJ
  obtain ⟨ht, hmp, hst⟩ := r4auto_facts u (arrive u m)
  rw [arrive_map] at hmp
  rw [arrive_stk] at hst
  rcases hst with hst | hst
  · have h := exec_good N Δ u 256 _ (by rw [hst]; exact hS) hJ1
    rwa [ht, hmp, hst] at h
  · have h := exec_good N Δ u 256 _ (SShape.free _ hst) hJ1
    rw [scost_free _ _ _ hst] at h
    exact good_mono h (Nat.zero_le _)

/-- **One computational step** of the core rule from a Suspend-shaped stack. -/
theorem core_rule_good (N Δ s : ℕ) (u : NView) (m : Mem)
    (hs : Encodable.decode (α := Mem) s = some m) (hS : SShape m.stk) (hJ : SJ m) (m'' : Mem)
    (hd : Encodable.decode (α := Mem) (coreRule N Δ s u).state = some m'') :
    SShape m''.stk ∧ SJ m'' ∧
    (TokensLivelockIniRank.NoOp2 (coreRule N Δ s u).op →
      srk m'' ≤ scost (arrive u m).trace.length m.map m.stk ∧
      ∀ p, (coreRule N Δ s u).act = .go p → m''.stk.any SusF = true →
        srk m'' < scost (arrive u m).trace.length m.map m.stk) := by
  have hG := core_good N Δ u m hS hJ
  obtain ⟨hJ1, hp1⟩ := start_J u m hJ
  have hR := exec_J N Δ u 256 _ hJ1
  have hT := TokensProtocolTraceSound.exec_tp N Δ u 256 (r4auto u (arrive u m))
  simp only [coreRule, hs] at hd ⊢
  generalize exec N Δ u 256 (r4auto u (arrive u m)) = res at hd hG hR hT ⊢
  cases res with
  | act o a wf m1 =>
    have hpn : m1.pending = none := hT.2.trans hp1
    cases a with
    | wait =>
      simp only [Encodable.encodek, Option.some.injEq] at hd
      subst hd
      exact ⟨hG.1, ⟨hR.1, fun x hx => ⟨(hR.2 x hx).1, hpn⟩⟩,
        fun hn => ⟨by rw [srk_none _ hpn]; exact (hG.2 hn).1, fun p hp => by cases hp⟩⟩
    | go p =>
      by_cases hpd : p < u.degree
      · simp only [hpd, ↓reduceIte, Encodable.encodek, Option.some.injEq] at hd ⊢
        subst hd
        refine ⟨hG.1, ⟨hR.1, fun x hx => ?_⟩, fun hn => ⟨((hG.2 hn).2 p rfl).1, fun q hq hQ => ?_⟩⟩
        · have := (hR.2 x hx).2
          cases this
        · simp only [CAct.go.injEq] at hq
          subst hq
          exact ((hG.2 hn).2 _ rfl).2 hQ
      · simp only [hpd, ↓reduceIte, Encodable.encodek, Option.some.injEq] at hd ⊢
        subst hd
        exact ⟨hG.1, ⟨hR.1, fun x hx => ⟨(hR.2 x hx).1, hpn⟩⟩,
          fun hn => ⟨by rw [srk_none _ hpn]; exact (hG.2 hn).1, fun q hq => by cases hq⟩⟩
  | fin g m1 =>
    have hpn : m1.pending = none := hT.2.trans hp1
    simp only [Encodable.encodek, Option.some.injEq] at hd
    subst hd
    exact ⟨hG.1, ⟨hR.1, fun x hx => ⟨hR.2 x hx, hpn⟩⟩,
      fun _ => ⟨by rw [srk_none _ hpn]; exact hG.2, fun q hq => by cases hq⟩⟩
  | ctl m1 =>
    have hpn : m1.pending = none := hT.2.trans hp1
    simp only [Encodable.encodek, Option.some.injEq] at hd
    subst hd
    exact ⟨hG.1, ⟨hR.1, fun x hx => ⟨hR.2 x hx, hpn⟩⟩,
      fun _ => ⟨by rw [srk_none _ hpn]; exact hG.2, fun q hq => by cases hq⟩⟩

/-! ## The protocol rule and reachable configurations -/

theorem own_inv (w : GraphInst) (s : ℕ) (v : LocalView w.D) (m0 : Mem)
    (hs : Encodable.decode (α := Mem) s = some m0) (hS : SShape m0.stk) (hJ : SJ m0) (m'' : Mem)
    (hd : Encodable.decode (α := Mem) ((dobrevProtocol w).rule s v).state = some m'') :
    SShape m''.stk ∧ SJ m'' := by
  rcases TokensLivelockIniRank.rule_cases w s v with ⟨h1, -, -⟩ | ⟨h1, -, -⟩
  · rw [h1, hs, Option.some.injEq] at hd
    subst hd
    exact ⟨hS, hJ⟩
  · rw [h1] at hd
    have h := core_rule_good w.n (delta w) s (forget v) m0 hs hS hJ m'' hd
    exact ⟨h.1, h.2.1⟩

/-- The Suspend shape and the `scan` chain of every agent's memory, on every reachable
configuration. -/
theorem inv_reach (w : GraphInst) (b : Fin w.n) {k : ℕ} {c : Configuration w k}
    (h : Reachable b (dobrevProtocol w) c) :
    ∀ i m, Encodable.decode (α := Mem) (c.agents.state i) = some m → SShape m.stk ∧ SJ m := by
  induction h with
  | initial =>
    intro i m hm
    have h0 : Encodable.decode (α := Mem) (Encodable.encode mem0) = some m := hm
    rw [Encodable.encodek, Option.some.injEq] at h0
    subst h0
    exact ⟨SShape.free _ (by simp [mem0, SusF]), by simp [SJ, ChainS, mem0]⟩
  | @next c d i death hr hs ih =>
    cases hs with
    | delay => exact ih
    | node _ r hen hch _ =>
      intro j m hm
      rw [(TokensProtocolTraceSound.compute_fields c i r _).1] at hm
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self] at hm
        obtain ⟨m0, hm0e⟩ := dobrev_states_coded w b hr j
        have hm0 : Encodable.decode (α := Mem) (c.agents.state j) = some m0 := by
          rw [hm0e, Encodable.encodek]
        exact own_inv w _ (localView c j) m0 hm0 (ih j m0 hm0).1 (ih j m0 hm0).2 m hm
      · rw [Function.update_of_ne hji] at hm
        exact ih j m hm
    | arrival _ p tail _ _ _ r hch _ =>
      intro j m hm
      rw [(TokensProtocolTraceSound.compute_fields _ i r _).1] at hm
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self] at hm
        obtain ⟨m0, hm0e⟩ := dobrev_states_coded w b hr j
        have hm0 : Encodable.decode (α := Mem) ((delivered c b j p).agents.state j) = some m0 := by
          rw [delivered_state, hm0e, Encodable.encodek]
        have hm0' : Encodable.decode (α := Mem) (c.agents.state j) = some m0 := by
          rw [hm0e, Encodable.encodek]
        exact own_inv w _ (localView (delivered c b j p) j) m0 hm0 (ih j m0 hm0').1
          (ih j m0 hm0').2 m hm
      · rw [Function.update_of_ne hji, delivered_state] at hm
        exact ih j m hm
    | death _ p tail _ _ _ =>
      intro j m hm
      have hm' : Encodable.decode (α := Mem) (c.agents.state j) = some m := by
        rw [← delivered_state c b i p]; exact hm
      exact ih j m hm'

/-- The Suspend rank of agent `i`: `srk` of its decoded memory. -/
noncomputable def mu (w : GraphInst) {k : ℕ} (c : Configuration w k) (i : Fin k) : ℕ :=
  match Encodable.decode (α := Mem) (c.agents.state i) with
  | some m => srk m
  | none => 0

theorem mu_of {w : GraphInst} {k : ℕ} {c : Configuration w k} {i : Fin k} {m : Mem}
    (h : Encodable.decode (α := Mem) (c.agents.state i) = some m) : mu w c i = srk m := by
  unfold mu; rw [h]

/-- The own step of an agent on an unchanged board. -/
theorem own_rank (w : GraphInst) (s : ℕ) (v : LocalView w.D) (m0 : Mem)
    (hs : Encodable.decode (α := Mem) s = some m0) (hS : SShape m0.stk) (hJ : SJ m0)
    (hent : ∀ p, m0.pending = some p → v.entry ≠ none)
    (hop : ((dobrevProtocol w).rule s v).operation = none) (m'' : Mem)
    (hd : Encodable.decode (α := Mem) ((dobrevProtocol w).rule s v).state = some m'') :
    srk m'' ≤ srk m0 ∧
    (∀ x p, afterAct (net w.G) x ((dobrevProtocol w).rule s v).action = .transit p →
      m''.stk.any SusF = true → srk m'' < srk m0) := by
  rcases TokensLivelockIniRank.rule_cases w s v with ⟨h1, -, h3⟩ | ⟨h1, h2, h3⟩
  · rw [h1, hs, Option.some.injEq] at hd
    subst hd
    exact ⟨le_refl _, fun x p ha => by rw [h3] at ha; simp [afterAct] at ha⟩
  · rw [h2] at hop
    have hn := TokensLivelockIniRank.noOp2_of_conv w.D (TokensLivelockIniRank.two_le_D w) _ hop
    rw [h1] at hd
    have hr := core_rule_good w.n (delta w) s (forget v) m0 hs hS hJ m'' hd
    have hent' : ∀ p, m0.pending = some p → (forget v).entry ≠ none := by
      intro p hp he
      apply hent p hp
      simpa [forget] using he
    have he : scost (arrive (forget v) m0).trace.length m0.map m0.stk = srk m0 := by
      rw [TokensLivelockIniRank.arrive_len _ _ hent']; rfl
    rw [he] at hr
    refine ⟨(hr.2.2 hn).1, fun x p ha hq => ?_⟩
    have hgo := TokensLivelockIniRank.afterAct_transit x _ p ha
    rw [h3] at hgo
    exact (hr.2.2 hn).2 _ (TokensLivelockIniRank.decorate_go_inv _ _ _ hgo) hq

theorem sus_of (s : List Fr) (P : Fr → Bool) (hP : ∀ f, P f = SusF f) (h : s.any P = true) :
    s.any SusF = true := by
  have e : P = SusF := funext hP
  subst e
  exact h

theorem dobrev_sus_dep_rank (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) :
    ∃ μ : Configuration w (delta w + 1) → Fin (delta w + 1) → ℕ,
      ∀ (c c' : Configuration w (delta w + 1)) (j i : Fin (delta w + 1)) (d : Bool),
        Reachable b (dobrevProtocol w) c → Step b (dobrevProtocol w) c c' j d →
        c'.resources.places = c.resources.places →
        (∀ m m' : Mem, Encodable.decode (α := Mem) (c.agents.state i) = some m →
          Encodable.decode (α := Mem) (c'.agents.state i) = some m' → m'.map = m.map) →
        μ c' i ≤ μ c i ∧
        (j = i → ∀ p m, c'.agents.status i = .transit p →
          Encodable.decode (α := Mem) (c'.agents.state i) = some m →
          (m.stk.any fun | .sus0 | .sus1 | .sus2 | .sus3 | .sus4 | .sus5 => true | _ => false) = true →
          (m.stk.any fun | .grab0 | .grab1 | .grab2 | .grab3 => true | _ => false) = false →
          ¬ (Fr.exAfter ∈ m.stk ∨
            (m.stk.any fun
              | .exStart _ _ | .exBeta | .bGo _ _ | .bChk _ | .bBack => true
              | _ => false) = true) →
          μ c' i < μ c i) := by
  refine ⟨mu w, ?_⟩
  intro c c' j i d hc hs hpl _
  by_cases hji : j = i
  swap
  · have hst := TokensLivelockIniRank.step_other_state hs hji
    have he : mu w c' i = mu w c i := by unfold mu; rw [hst]
    exact ⟨le_of_eq he, fun h => absurd h hji⟩
  subst hji
  have hinv := TokensProtocolTraceSound.inv_reachable w b hb hc
  have hI := inv_reach w b hc
  obtain ⟨m0, hm0e⟩ := dobrev_states_coded w b hc j
  have hm0 : Encodable.decode (α := Mem) (c.agents.state j) = some m0 := by
    rw [hm0e, Encodable.encodek]
  rw [mu_of hm0]
  cases hs with
  | delay _ _ hnt =>
    rw [mu_of hm0]
    exact ⟨le_refl _, fun _ p m h => absurd h (hnt p)⟩
  | death _ p tail _ _ hblack =>
    have hsd : (destroy c b j p).agents.status j = .dead := by
      simp [destroy, delivered, arriveStep, net, hblack]
    have hm' : Encodable.decode (α := Mem) ((destroy c b j p).agents.state j) = some m0 := by
      show Encodable.decode (α := Mem) ((delivered c b j p).agents.state j) = some m0
      rw [delivered_state]; exact hm0
    rw [mu_of hm']
    exact ⟨le_refl _, fun _ q m h => by rw [hsd] at h; cases h⟩
  | node _ r hen hch _ =>
    rw [compute_resources] at hpl
    have hop := TokensLivelockIniRank.chosen_frozen hch hpl
    have hent : ∀ p, m0.pending = some p → (localView c j).entry ≠ none := by
      have hi := hinv j
      rw [hen.1] at hi
      obtain ⟨-, m1, hm1, hhere⟩ := hi
      obtain rfl : m0 = m1 := Option.some.inj (hm0.symm.trans hm1)
      intro p hp
      unfold TokensProtocolTraceSound.HereOK at hhere
      simp only [hp] at hhere
      obtain ⟨y, q, -, -, -, -, -, he⟩ := hhere
      show c.agents.entry j ≠ none
      rw [he]
      exact Option.some_ne_none _
    obtain ⟨hst, -, -, hstat⟩ := TokensProtocolTraceSound.compute_fields c j r
      ((dobrevProtocol w).rule (c.agents.state j) (localView c j))
    obtain ⟨m'', hd⟩ := TokensLivelockIniRank.rule_decode w (c.agents.state j) (localView c j) m0 hm0
    have hd' : Encodable.decode (α := Mem) ((compute c j r ((dobrevProtocol w).rule
        (c.agents.state j) (localView c j))).agents.state j) = some m'' := by
      rw [hst, Function.update_self]; exact hd
    obtain ⟨hle, hlt⟩ := own_rank w _ (localView c j) m0 hm0 (hI j m0 hm0).1 (hI j m0 hm0).2
      hent hop m'' hd
    rw [mu_of hd']
    refine ⟨hle, fun _ p m htr hm hsus _ _ => ?_⟩
    rw [hd', Option.some.injEq] at hm
    subst hm
    rw [hstat, Function.update_self] at htr
    exact hlt _ p htr (sus_of _ _ (fun f => by cases f <;> rfl) hsus)
  | arrival _ p tail _ _ hsafe r hch _ =>
    rw [compute_resources] at hpl
    have hop := TokensLivelockIniRank.chosen_frozen hch hpl
    have hm0d : Encodable.decode (α := Mem) ((delivered c b j p).agents.state j) = some m0 := by
      rw [delivered_state]; exact hm0
    have hentd : (delivered c b j p).agents.entry j = some (w.G.rev (c.agents.pos j) p) := by
      simp [delivered, arriveStep, net, hsafe]
    have hent : ∀ q, m0.pending = some q → (localView (delivered c b j p) j).entry ≠ none := by
      intro _ _
      show (delivered c b j p).agents.entry j ≠ none
      rw [hentd]
      exact Option.some_ne_none _
    obtain ⟨hst, -, -, hstat⟩ := TokensProtocolTraceSound.compute_fields (delivered c b j p) j r
      ((dobrevProtocol w).rule ((delivered c b j p).agents.state j)
        (localView (delivered c b j p) j))
    obtain ⟨m'', hd⟩ := TokensLivelockIniRank.rule_decode w ((delivered c b j p).agents.state j)
      (localView (delivered c b j p) j) m0 hm0d
    have hd' : Encodable.decode (α := Mem) ((compute (delivered c b j p) j r
        ((dobrevProtocol w).rule ((delivered c b j p).agents.state j)
          (localView (delivered c b j p) j))).agents.state j) = some m'' := by
      rw [hst, Function.update_self]; exact hd
    obtain ⟨hle, hlt⟩ := own_rank w _ (localView (delivered c b j p) j) m0 hm0d
      (hI j m0 hm0).1 (hI j m0 hm0).2 hent hop m'' hd
    rw [mu_of hd']
    refine ⟨hle, fun _ q m htr hm hsus _ _ => ?_⟩
    rw [hd', Option.some.injEq] at hm
    subst hm
    rw [hstat, Function.update_self] at htr
    exact hlt _ q htr (sus_of _ _ (fun f => by cases f <;> rfl) hsus)

end MobilityMatters.Survey.BlackHoleSearch.TokensLivelockSusDepRank
