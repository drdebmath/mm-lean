module

public import MobilityMatters.Survey.BlackHoleSearch.Shared.Helpers15
public import MobilityMatters.Survey.BlackHoleSearch.Shared.ArrivePend
public import MobilityMatters.Survey.BlackHoleSearch.Shared.DegreeTwoLe
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolTraceSound
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFairRun

@[expose] public section

/-!
# Dobrev et al. (2013), Lemma 14 (p. 43): an Initialize rank on a frozen board

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013) 28–45 [Dobrev2013Tokens], Alg. 2
Initialize (p. 33), R1 cautious step (p. 32), Alg. 7 Wake-Up (p. 37), Lemma 14 (p. 43). Piece of
hub #3256 (`TokensLivelockDepIni.dobrev_initialize_departures_stop`).

On one reachable event that changes no token place and keeps agent `i`'s map, a rank of `i` does
not increase, and it strictly decreases when the event is a departure of `i` (status `transit`
after it) whose new memory has an `ini0`/`ini1` frame, no grab frame and no Explore/Verify frame.

Intended rank (a hint, not part of the statement): `0` once dead or outside Initialize (no
`ini0`/`ini1` frame: `ini0` is pushed only by `ini1`'s abort, and `r4fin`/`r4auto` drop the stack,
so leaving Initialize is final). Inside: `0` while before the put (`ini0` on top, `cs0 _ true`
on top, `ini1` with `abort`; their abort loop makes no move, and `cs0`'s put changes the places),
also `0` at `cs2 _ true` (its only progress is the take, which changes the places; the guard
keeps the state); after the take a count of remaining moves of the linear program
`home, wk0, home, route ps, cs3 l, ini1 x` (`home` ≤ trace length, a backward move pops the trace
in `arrive`; `wk0` at most one move out and back, `wk1`'s put changes the places, otherwise it
pops; `route ps` ≤ |ps|; `cs3` one forward move; `ini1` one return), counting a pending forward
move until `arrive` records it; `1 +` that for `cs1 _ true` on top. Tools: `MemReach`
(`TokensLivelockCentreMemReach`, `TokensLivelockCentreReach.reachable_memReach`),
`TokensLivelockSuspendRank` (`mu_compute`, `step_other_state`, `own_rank` pattern),
`guard_fires_keeps_state`.

| Source | Lean name | Status |
|---|---|---|
| Lemma 14 (p. 43), Alg. 2 (p. 33): Initialize rank on a frozen board | `dobrev_ini_rank` | PROVED |
| Alg. 2, R1, Alg. 5, 7 (pp. 32–37): the stack shapes of an agent inside Initialize | `IniShape`, `shapeInv_reachable` | DEFINED; invariant PROVED (every `Reachable` configuration) |
| one control frame / the frame interpreter / one core step from such a stack | `step_sg`, `exec_good`, `core_good`, `core_rule_good` | PROVED |
| no frame outside Initialize pushes `ini0`/`ini1` | `step1_free` | PROVED |
| own step through the guard on an unchanged board | `own_rank` | PROVED |

Proof (hub #3314). The rank is `mu` = `iRank` of the decoded memory = `cost t stk`, with `t` the
trace length after the pending arrival (`tlE`): `1` at `[cs1 l, ini1 x]`; `t + |ps| + 3` at
`[home, wk0] ++ R` and `[wk0] ++ R`, `t + |ps| + 1` at `[wk1] ++ R` and `R = [home, route ps,
cs3 l, ini1 x]`, `|ps| + 1` at `[route ps, cs3 l, ini1 x]`, `1` at `[cs3 l, ini1 x]`, `0` otherwise
(before the put, at `cs2`, in Grab-Token, outside Initialize). `IniShape c stk` lists these stacks
(with `l < 2` for `cs0`/`cs1`/`cs2`) and the Grab-Token stacks after Wake-Up's put
(`[route qs, home, grab0] ++ R`, …, `[grab3] ++ R`), the latter only with an empty hand `c = 0`,
plus every stack without `ini0`/`ini1`; it holds on every reachable configuration
(`shapeInv_reachable`: `ini0` is pushed only by `ini1`, and Grab-Token is left only by a take).
On an event that leaves the places unchanged the agent's reply has no token operation
(`chosen_frozen`), so the core operation is absent or on a port `≥ 2 ≤ D` (`noOp2_of_conv`,
`two_le_D`), which no Initialize frame requests; every control step keeps the rank, every move
from a stack of positive rank lowers it (`home` pops the trace in `arrive`, the other moves
lower the frame count), and every other move ends in a stack without `ini0`/`ini1` or with a
Grab-Token frame. The map hypothesis is not needed. Standard axioms only.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLivelockIniRank
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- Test whether a frame is one of the two Initialize frames: `ini0` or `ini1 _`. Returns `false` for every other frame. -/
def IniF : Fr → Bool
  | .ini0 => true
  | .ini1 _ => true
  | _ => false

/-- Test whether a frame is one of the Grab-Token frames `grab0`, `grab1`, `grab2` or `grab3`. Returns `false` for every other frame. -/
def GrabF : Fr → Bool
  | .grab0 => true
  | .grab1 => true
  | .grab2 => true
  | .grab3 => true
  | _ => false

/-- The resulting memory of a step result: the memory carried by an `act`, `ctl` or `fin` result, discarding its operation, action and other data. -/
def resM : Res → Mem
  | .act _ _ _ m => m
  | .ctl m => m
  | .fin _ m => m

/-- The common tail of the later Initialize stacks: `home`, then `route ps`, then `cs3 x`, then `ini1 y`. The parameters `ps`, `x` and `y` are the route list, the `cs3` port and the `ini1` return node. -/
abbrev Rest (ps : List ℕ) (x y : ℕ) : List Fr := [.home, .route ps, .cs3 x, .ini1 y]

/-- The stacks an agent may have while its hand is `c`: either a stack with no Initialize frame (`free`, checked by `IniF`), one of the early Initialize stacks `[ini0]`, `[cs0 x bb, ini1 y]`, `[ini1 y]`, `[cs1 x bb, ini1 y]` or `[cs2 x bb, ini1 y]` (with `x < 2` for `cs0`, `cs1` and `cs2`), a later Initialize stack that is `Rest ps x y`, extends it or is a suffix of it, or a Grab-Token stack built on `Rest ps x y` (the `g1`–`g6` cases, which require the hand `c = 0`). -/
inductive IniShape : ℕ → List Fr → Prop
  | free (c : ℕ) (s : List Fr) (h : s.any IniF = false) : IniShape c s
  | a (c : ℕ) : IniShape c [.ini0]
  | b (c x y : ℕ) (bb : Bool) (hx : x < 2) : IniShape c [.cs0 x bb, .ini1 y]
  | c1 (c y : ℕ) : IniShape c [.ini1 y]
  | d (c x y : ℕ) (bb : Bool) (hx : x < 2) : IniShape c [.cs1 x bb, .ini1 y]
  | e (c x y : ℕ) (bb : Bool) (hx : x < 2) : IniShape c [.cs2 x bb, .ini1 y]
  | f1 (c : ℕ) (ps : List ℕ) (x y : ℕ) : IniShape c (.home :: .wk0 :: Rest ps x y)
  | f2 (c : ℕ) (ps : List ℕ) (x y : ℕ) : IniShape c (.wk0 :: Rest ps x y)
  | f3 (c : ℕ) (ps : List ℕ) (x y : ℕ) : IniShape c (.wk1 :: Rest ps x y)
  | f4 (c : ℕ) (ps : List ℕ) (x y : ℕ) : IniShape c (Rest ps x y)
  | f5 (c : ℕ) (ps : List ℕ) (x y : ℕ) : IniShape c [.route ps, .cs3 x, .ini1 y]
  | f6 (c x y : ℕ) : IniShape c [.cs3 x, .ini1 y]
  | g1 (qs ps : List ℕ) (x y : ℕ) : IniShape 0 (.route qs :: .home :: .grab0 :: Rest ps x y)
  | g2 (ps : List ℕ) (x y : ℕ) : IniShape 0 (.home :: .grab0 :: Rest ps x y)
  | g3 (ps : List ℕ) (x y : ℕ) : IniShape 0 (.grab0 :: Rest ps x y)
  | g4 (ps : List ℕ) (x y : ℕ) : IniShape 0 (.grab1 :: Rest ps x y)
  | g5 (ps : List ℕ) (x y : ℕ) : IniShape 0 (.grab2 :: Rest ps x y)
  | g6 (ps : List ℕ) (x y : ℕ) : IniShape 0 (.grab3 :: Rest ps x y)

/-- The Initialize rank of a stack, given `t`, the trace length after any pending arrival. It is `1` at `[cs1 _, ini1 _]`; on the `home`/`wk0`/`wk1`/`route`/`cs3`/`ini1` stacks it counts the remaining moves, as `t + ps.length + 3`, `t + ps.length + 1`, `ps.length + 1` or `1` according to the stack; and it is `0` on every other stack, including stacks before the put, at `cs2`, and in Grab-Token. -/
def cost (t : ℕ) : List Fr → ℕ
  | [.cs1 _ _, .ini1 _] => 1
  | [.home, .wk0, .home, .route ps, .cs3 _, .ini1 _] => t + ps.length + 3
  | [.wk0, .home, .route ps, .cs3 _, .ini1 _] => t + ps.length + 3
  | [.wk1, .home, .route ps, .cs3 _, .ini1 _] => t + ps.length + 1
  | [.home, .route ps, .cs3 _, .ini1 _] => t + ps.length + 1
  | [.route ps, .cs3 _, .ini1 _] => ps.length + 1
  | [.cs3 _, .ini1 _] => 1
  | _ => 0

/-- The length of the trace of `m` after resolving its pending move with `arrive`: a pending forward move is counted here, until `arrive` records it in the trace. -/
def tlE (m : Mem) : ℕ := (arrive ⟨0, some 0, fun _ => 0, 0⟩ m).trace.length

/-- The Initialize rank of a memory: `cost` of its stack, with the trace length after any pending arrival (`tlE`). -/
def iRank (m : Mem) : ℕ := cost (tlE m) m.stk

/-- Whether a step's token operation is absent, or acts on a port `q` with `2 ≤ q`. A token operation with no port (`some (_, none)`) is not `NoOp2`. -/
def NoOp2 : Option (Bool × Option ℕ) → Prop
  | none => True
  | some (_, none) => False
  | some (_, some q) => 2 ≤ q

/-- Whether a stack qualifies for a strict rank decrease on a departure: it contains an Initialize frame and no Grab-Token frame. -/
def Qual (s : List Fr) : Prop := s.any IniF = true ∧ s.any GrabF = false

/-- Whether a hand change `c → c'` is consistent with a step's operation `o`: with no operation the hand is unchanged, and for the operation `some (true, none)` the new hand is `0`. -/
def CarryOK (c : ℕ) (o : Option (Bool × Option ℕ)) (c' : ℕ) : Prop :=
  (o = none → c' = c) ∧ (o = some (true, none) → c' = 0)

/-- Whether a step result is good for an agent with current hand `c` and rank bound `r0`. An `act` result must put the resulting stack in `IniShape` for every hand `c'` consistent with its operation, and, when `NoOp2` holds, keep the rank at most `r0` (strictly below `r0` after a `go` with a pending move, when the resulting stack `Qual`s). A `ctl` or `fin` result must keep the stack in `IniShape` at the same hand and keep the rank at most `r0`. -/
def Good (c r0 : ℕ) : Res → Prop
  | .act o a _ m' => (∀ c', CarryOK c o c' → IniShape c' m'.stk) ∧
      (NoOp2 o → iRank m' ≤ r0 ∧ ∀ p, a = .go p →
        iRank { m' with pending := some p } ≤ r0 ∧
        (Qual m'.stk → iRank { m' with pending := some p } < r0))
  | .ctl m' => IniShape c m'.stk ∧ iRank m' ≤ r0
  | .fin _ m' => IniShape c m'.stk ∧ iRank m' ≤ r0

/-- A strengthening of `Good` for control steps, with `act` and `fin` results required only to be `Good`. A `ctl` result must put the stack in `IniShape`, have no pending move when the stack contains an Initialize frame, and have `cost` of its actual trace length at most `r0`. -/
def SG (c r0 : ℕ) : Res → Prop
  | .ctl m' => IniShape c m'.stk ∧ (m'.stk.any IniF = true → m'.pending = none) ∧
      cost m'.trace.length m'.stk ≤ r0
  | .act o a wf m' => Good c r0 (.act o a wf m')
  | .fin g m' => Good c r0 (.fin g m')

/-! ## Rank facts -/

/-- A stack with no Initialize frame has cost `0`, for every trace length `t`. -/
theorem cost_free (t : ℕ) (s : List Fr) (h : s.any IniF = false) : cost t s = 0 := by
  unfold cost
  split <;> simp_all [IniF]

/-- Monotonicity of `cost` in the trace length: if `t ≤ t'`, then every stack has cost at most as large at `t` as at `t'`. The stacks whose cost mentions `t` grow with `t`; all other stacks have the same cost at both lengths. -/
theorem cost_mono {t t' : ℕ} (h : t ≤ t') (s : List Fr) : cost t s ≤ cost t' s := by
  unfold cost
  split <;> omega

/-- With no pending move, resolving the memory with `arrive` leaves its trace unchanged, so `tlE m` is just the length of `m.trace`. -/
theorem tlE_none (m : Mem) (h : m.pending = none) : tlE m = m.trace.length := by
  simp [tlE, arrive, h]

/-- With no pending move, the rank of `m` is `cost` of its stack at its actual trace length, since `tlE m` reduces to `m.trace.length` by `tlE_none`. -/
theorem iRank_none (m : Mem) (h : m.pending = none) : iRank m = cost m.trace.length m.stk := by
  rw [iRank, tlE_none m h]

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
/-- A pending forward move `p` adds at most one entry to the trace after `arrive` resolves it: the trace length after the pending move is at most `m.trace.length + 1`. -/
theorem tlE_go_le (m : Mem) (p : ℕ) : tlE { m with pending := some p } ≤ m.trace.length + 1 := by
  obtain ⟨map, trace, pending, sr1, sr2, dang1, flag, abort, ex, stk⟩ := m
  simp only [tlE, arrive]
  cases trace with
  | nil => simp
  | cons s t => by_cases hp : p = s.2 <;> simp [hp] <;> omega

/-- If the trace is `s :: t` and the pending move is `s.2`, the return port of the last recorded step `s`, then `arrive` pops `s` and the trace length after the pending move is exactly `t.length`. -/
theorem tlE_go_home (m : Mem) (s : ℕ × ℕ) (t : List (ℕ × ℕ)) (h : m.trace = s :: t) :
    tlE { m with pending := some s.2 } = t.length := by
  simp [tlE, arrive, h]

/-- An upper bound for the rank after setting a pending move `p`: the stack is unchanged, and by `tlE_go_le` the effective trace length is at most `m.trace.length + 1`, so the rank is at most `cost (m.trace.length + 1) m.stk`. -/
theorem iRank_go_le (m : Mem) (p : ℕ) :
    iRank { m with pending := some p } ≤ cost (m.trace.length + 1) m.stk :=
  cost_mono (tlE_go_le m p) _

/-- A stack containing a Grab-Token frame has cost `0` for every trace length `t`: none of the positive-cost patterns of `cost` contains a `grab0`–`grab3` frame. -/
theorem cost_grab (t : ℕ) (s : List Fr) (h : s.any GrabF = true) : cost t s = 0 := by
  unfold cost
  split <;> simp_all [GrabF]

/-- The rank of `m` is `0` when its stack is outside Initialize (no `IniF` frame) or contains a Grab-Token frame, by `cost_free` and `cost_grab` respectively. -/
theorem iRank_zero (m : Mem) (h : m.stk.any IniF = false ∨ m.stk.any GrabF = true) :
    iRank m = 0 := by
  rcases h with h | h
  · exact cost_free _ _ h
  · exact cost_grab _ _ h

/-- A memory whose stack contains no Initialize frame has rank `0`, by `cost_free`. -/
theorem iRank_free (m : Mem) (h : m.stk.any IniF = false) : iRank m = 0 := cost_free _ _ h

set_option maxHeartbeats 1000000 in
/-- Stepping a non-Initialize frame `fr` (`IniF fr = false`) on a memory whose stack has no Initialize frame produces a result whose stack still has no Initialize frame: stepping such a frame pushes no `ini0`/`ini1` frame. -/
theorem step1_free (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (hfr : IniF fr = false)
    (hm : m.stk.any IniF = false) : (resM (step1 N Δ v m fr)).stk.any IniF = false := by
  cases fr <;> simp only [IniF] at hfr <;> simp only [step1] <;> (repeat' split) <;>
    simp_all [resM, push, IniF, addNode, addQuasi]

/-- Any result whose resulting stack contains no Initialize frame is `SG` for arbitrary hand `c` and bound `r0`: its stack is in `IniShape` by the `free` case, its rank is `0` by `iRank_free`, and the `Qual` strict-decrease condition is vacuous since `Qual` requires an Initialize frame. -/
theorem sg_free (c r0 : ℕ) (r : Res) (h : (resM r).stk.any IniF = false) : SG c r0 r := by
  cases r with
  | act o a wf m' =>
    simp only [resM] at h
    refine ⟨fun c' _ => IniShape.free _ _ h, fun _ => ⟨by rw [iRank_free _ h]; omega,
      fun p _ => ⟨by rw [iRank_free _ (by simpa using h)]; omega, fun hq => ?_⟩⟩⟩
    rw [hq.1] at h; cases h
  | ctl m' =>
    simp only [resM] at h
    exact ⟨IniShape.free _ _ h, (fun h' => by rw [h] at h'; cases h'), by rw [cost_free _ _ h]; omega⟩
  | fin g m' =>
    simp only [resM] at h
    exact ⟨IniShape.free _ _ h, by rw [iRank_free _ h]; omega⟩

/-- Builds an `SG` witness for a control result `.ctl m'`: from the shape hypothesis `IniShape c m'.stk`, no pending move in `m'`, and `cost` of the stack at the actual trace length at most `r0`. -/
theorem sg_ctl {c r0 : ℕ} {m' : Mem} (hS : IniShape c m'.stk) (hp : m'.pending = none)
    (h : cost m'.trace.length m'.stk ≤ r0) : SG c r0 (.ctl m') := ⟨hS, fun _ => hp, h⟩

/-- Builds an `SG` witness for an `act` result with no token operation. Since the operation is `none`, `CarryOK` forces the resulting hand to be `c`, so `hS` gives the required shape; `hp` lets `iRank_none` reduce the rank to `cost` at the actual trace length, bounded by `h1`. For a `go` to `p`, `h2` supplies the rank bound after the pending move, strictly below `r0` when the resulting stack `Qual`s. -/
theorem sg_none {c r0 : ℕ} {a : GAct} {wf : List (Option ℕ)} {m' : Mem} (hS : IniShape c m'.stk)
    (hp : m'.pending = none) (h1 : cost m'.trace.length m'.stk ≤ r0)
    (h2 : ∀ p, a = .go p → iRank { m' with pending := some p } ≤ r0 ∧
      (Qual m'.stk → iRank { m' with pending := some p } < r0)) :
    SG c r0 (.act none a wf m') :=
  ⟨fun c' hc' => by rw [hc'.1 rfl]; exact hS, fun _ => ⟨by rw [iRank_none _ hp]; exact h1, h2⟩⟩

/-- Builds an `SG` witness for an `act` result whose operation acts on port `x < 2`. Then `NoOp2` fails, so the rank and pending-move conditions of `Good` are vacuous. The operation imposes no `CarryOK` restriction on the resulting hand, so the shape must hold for every `c'`, as supplied by `hS`. -/
theorem sg_port {c r0 : ℕ} {bb : Bool} {x : ℕ} {a : GAct} {wf : List (Option ℕ)} {m' : Mem}
    (hx : x < 2) (hS : ∀ c', IniShape c' m'.stk) : SG c r0 (.act (some (bb, some x)) a wf m') :=
  ⟨fun c' _ => hS c', fun h => absurd h (by simp only [NoOp2]; omega)⟩

/-- Builds an `SG` witness for a port-less put `some (true, none)`. The put case of `CarryOK` forces the resulting hand to be `0`, so the shape is needed only at hand `0` (`hS`). The operation is not `NoOp2`, so the rank conditions of `Good` are vacuous. -/
theorem sg_put0 {c r0 : ℕ} {a : GAct} {wf : List (Option ℕ)} {m' : Mem} (hS : IniShape 0 m'.stk) :
    SG c r0 (.act (some (true, none)) a wf m') :=
  ⟨fun c' hc => by rw [hc.2 rfl]; exact hS, fun h => by simp [NoOp2] at h⟩

/-- Builds an `SG` witness for a port-less take `some (false, none)`. This operation imposes no `CarryOK` restriction on the resulting hand, so the shape must hold for every `c'`, as supplied by `hS`. The operation is not `NoOp2`, so the rank conditions of `Good` are vacuous. -/
theorem sg_take0 {c r0 : ℕ} {a : GAct} {wf : List (Option ℕ)} {m' : Mem}
    (hS : ∀ c', IniShape c' m'.stk) : SG c r0 (.act (some (false, none)) a wf m') :=
  ⟨fun c' _ => hS c', fun h => by simp [NoOp2] at h⟩

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
set_option maxHeartbeats 4000000 in
/-- One control step preserves the Initialize shape and rank bound. Stepping the top frame `fr` of a stack in `IniShape c` for a memory whose view carries `c`, with no pending move when the stack contains an Initialize frame, yields an `SG` result bounded by `cost` of the original stack `fr :: m.stk` at `m`'s actual trace length. The bound covers `ctl` results directly and `act`/`fin` results through `Good`, including the strict decrease after a `go` when the new stack `Qual`s. -/
theorem step_sg (N Δ : ℕ) (v : NView) (c : ℕ) (hc : v.carried = c) (m : Mem) (fr : Fr)
    (hS : IniShape c (fr :: m.stk)) (hp : (fr :: m.stk).any IniF = true → m.pending = none) :
    SG c (cost m.trace.length (fr :: m.stk)) (step1 N Δ v m fr) := by
  obtain ⟨map, trace, pending, sr1, sr2, dang1, flag, abort, ex, stk⟩ := m
  simp only at hS hp ⊢
  by_cases hfree : (fr :: stk).any IniF = false
  · have h2 := hfree
    simp only [List.any_cons, Bool.or_eq_false_iff] at h2
    exact sg_free _ _ _ (step1_free N Δ v _ fr h2.1 h2.2)
  have hp0 : pending = none := hp (by revert hfree; cases (fr :: stk).any IniF <;> simp)
  subst hp0
  cases hS
  case free h => exact absurd h hfree
  all_goals simp only [step1]
  all_goals (repeat' split)
  all_goals first
    | (exfalso; omega)
    | exact sg_ctl (by first | exact IniShape.a _ | exact IniShape.b _ _ _ _ (by first | omega | (split <;> omega)) | exact IniShape.c1 _ _ | exact IniShape.d _ _ _ _ (by assumption) | exact IniShape.e _ _ _ _ (by assumption) | exact IniShape.f1 _ _ _ _ | exact IniShape.f2 _ _ _ _ | exact IniShape.f3 _ _ _ _ | exact IniShape.f4 _ _ _ _ | exact IniShape.f5 _ _ _ _ | exact IniShape.f6 _ _ _ | exact IniShape.g1 _ _ _ _ | exact IniShape.g2 _ _ _ | exact IniShape.g3 _ _ _ | exact IniShape.g4 _ _ _ | exact IniShape.g5 _ _ _ | exact IniShape.g6 _ _ _ | exact IniShape.free _ _ (by simp [IniF, push])) rfl (by simp [cost, push] <;> omega)
    | exact sg_port (by omega) (fun _ => (by first | exact IniShape.a _ | exact IniShape.b _ _ _ _ (by first | omega | (split <;> omega)) | exact IniShape.c1 _ _ | exact IniShape.d _ _ _ _ (by assumption) | exact IniShape.e _ _ _ _ (by assumption) | exact IniShape.f1 _ _ _ _ | exact IniShape.f2 _ _ _ _ | exact IniShape.f3 _ _ _ _ | exact IniShape.f4 _ _ _ _ | exact IniShape.f5 _ _ _ _ | exact IniShape.f6 _ _ _ | exact IniShape.g1 _ _ _ _ | exact IniShape.g2 _ _ _ | exact IniShape.g3 _ _ _ | exact IniShape.g4 _ _ _ | exact IniShape.g5 _ _ _ | exact IniShape.g6 _ _ _ | exact IniShape.free _ _ (by simp [IniF, push])))
    | exact sg_put0 (by first | exact IniShape.a _ | exact IniShape.b _ _ _ _ (by first | omega | (split <;> omega)) | exact IniShape.c1 _ _ | exact IniShape.d _ _ _ _ (by assumption) | exact IniShape.e _ _ _ _ (by assumption) | exact IniShape.f1 _ _ _ _ | exact IniShape.f2 _ _ _ _ | exact IniShape.f3 _ _ _ _ | exact IniShape.f4 _ _ _ _ | exact IniShape.f5 _ _ _ _ | exact IniShape.f6 _ _ _ | exact IniShape.g1 _ _ _ _ | exact IniShape.g2 _ _ _ | exact IniShape.g3 _ _ _ | exact IniShape.g4 _ _ _ | exact IniShape.g5 _ _ _ | exact IniShape.g6 _ _ _ | exact IniShape.free _ _ (by simp [IniF, push]))
    | exact sg_take0 (fun _ => (by first | exact IniShape.a _ | exact IniShape.b _ _ _ _ (by first | omega | (split <;> omega)) | exact IniShape.c1 _ _ | exact IniShape.d _ _ _ _ (by assumption) | exact IniShape.e _ _ _ _ (by assumption) | exact IniShape.f1 _ _ _ _ | exact IniShape.f2 _ _ _ _ | exact IniShape.f3 _ _ _ _ | exact IniShape.f4 _ _ _ _ | exact IniShape.f5 _ _ _ _ | exact IniShape.f6 _ _ _ | exact IniShape.g1 _ _ _ _ | exact IniShape.g2 _ _ _ | exact IniShape.g3 _ _ _ | exact IniShape.g4 _ _ _ | exact IniShape.g5 _ _ _ | exact IniShape.g6 _ _ _ | exact IniShape.free _ _ (by simp [IniF, push])))
    | exact sg_none (by first | exact IniShape.a _ | exact IniShape.b _ _ _ _ (by first | omega | (split <;> omega)) | exact IniShape.c1 _ _ | exact IniShape.d _ _ _ _ (by assumption) | exact IniShape.e _ _ _ _ (by assumption) | exact IniShape.f1 _ _ _ _ | exact IniShape.f2 _ _ _ _ | exact IniShape.f3 _ _ _ _ | exact IniShape.f4 _ _ _ _ | exact IniShape.f5 _ _ _ _ | exact IniShape.f6 _ _ _ | exact IniShape.g1 _ _ _ _ | exact IniShape.g2 _ _ _ | exact IniShape.g3 _ _ _ | exact IniShape.g4 _ _ _ | exact IniShape.g5 _ _ _ | exact IniShape.g6 _ _ _ | exact IniShape.free _ _ (by simp [IniF, push])) rfl (by simp [cost, push] <;> omega) (by first | (intro p hp; cases hp; done) | (intro p hp; cases hp; refine ⟨?_, fun _ => ?_⟩ <;> simp [iRank, tlE, arrive, cost, push] <;> omega) | (intro p hp; cases hp; refine ⟨le_of_lt (lt_of_le_of_lt (iRank_go_le _ _) ?_), fun _ => lt_of_le_of_lt (iRank_go_le _ _) ?_⟩ <;> simp [cost, push] <;> omega) | (intro p hp; cases hp; exact ⟨by rw [iRank_zero _ (by simp [IniF, GrabF, push])]; exact Nat.zero_le _, fun hq => by simp [Qual, IniF, GrabF, push] at hq⟩))

/-! ## The frame interpreter and the core rule -/

/-- Weakening the rank bound preserves `Good`: if a result is `Good` for bound `r0` and `r0 ≤ r1`, it is `Good` for bound `r1`. Shape requirements are unchanged, non-strict rank bounds follow by transitivity, and a strict bound below `r0` is also below `r1`. -/
theorem good_mono {c r0 r1 : ℕ} {r : Res} (h : Good c r0 r) (hle : r0 ≤ r1) : Good c r1 r := by
  cases r with
  | act o a wf m' =>
    exact ⟨h.1, fun hn => ⟨le_trans (h.2 hn).1 hle, fun p hp =>
      ⟨le_trans ((h.2 hn).2 p hp).1 hle, fun hq => lt_of_lt_of_le (((h.2 hn).2 p hp).2 hq) hle⟩⟩⟩
  | ctl m' => exact ⟨h.1, le_trans h.2 hle⟩
  | fin g m' => exact ⟨h.1, le_trans h.2 hle⟩

/-- The rank of `m` is at most `cost` of its stack at its actual trace length. If the stack has no Initialize frame the rank is `0` by `iRank_free`; otherwise `hp` gives `pending = none`, so `iRank_none` identifies the rank with that `cost`. -/
theorem iRank_le_cost (m : Mem) (hp : m.stk.any IniF = true → m.pending = none) :
    iRank m ≤ cost m.trace.length m.stk := by
  cases h : m.stk.any IniF
  · rw [iRank_free m h]; exact Nat.zero_le _
  · rw [iRank_none m (hp h)]

/-- A waiting `act` with no operation and action `.wait` keeps the memory unchanged, so it is `Good` for bound `cost m.trace.length m.stk`. The shape is preserved because the hand is unchanged; the rank bound is `iRank_le_cost`; and the `go` condition is vacuous since the action is not a `go`. -/
theorem good_wait (c : ℕ) (m : Mem) (hS : IniShape c m.stk)
    (hp : m.stk.any IniF = true → m.pending = none) :
    Good c (cost m.trace.length m.stk) (.act none .wait [] m) :=
  ⟨fun c' hc' => by rw [hc'.1 rfl]; exact hS,
    fun _ => ⟨iRank_le_cost m hp, fun p hp' => by cases hp'⟩⟩

/-- Running the frame interpreter `exec` for fuel `f` preserves the Initialize shape and rank bound: from `IniShape c m.stk` and no pending move when the stack contains an Initialize frame, the result is `Good` for bound `cost m.trace.length m.stk`. The base case (and an empty stack) is the wait result `good_wait`; a nonempty stack steps its top frame with `step_sg`, and control continuations are rebounded with `good_mono`. -/
theorem exec_good (N Δ : ℕ) (v : NView) (c : ℕ) (hc : v.carried = c) :
    ∀ (f : ℕ) (m : Mem), IniShape c m.stk → (m.stk.any IniF = true → m.pending = none) →
      Good c (cost m.trace.length m.stk) (exec N Δ v f m)
  | 0, m, hS, hp => by
    simp only [exec]
    exact good_wait c m hS hp
  | f + 1, m, hS, hp => by
    simp only [exec]
    split
    · exact good_wait c m hS hp
    · rename_i fr rest hst
      have h1 : IniShape c (fr :: ({ m with stk := rest } : Mem).stk) := by
        show IniShape c (fr :: rest); rw [← hst]; exact hS
      have h2 := step_sg N Δ v c hc { m with stk := rest } fr h1
        (by show (fr :: rest).any IniF = true → m.pending = none; rw [← hst]; exact hp)
      have hcost : cost ({ m with stk := rest } : Mem).trace.length
          (fr :: ({ m with stk := rest } : Mem).stk) = cost m.trace.length m.stk := by
        show cost m.trace.length (fr :: rest) = cost m.trace.length m.stk
        rw [hst]
      rw [hcost] at h2
      generalize step1 N Δ v { m with stk := rest } fr = r at h2 ⊢
      cases r with
      | ctl m' => exact good_mono (exec_good N Δ v c hc f m' h2.1 h2.2.1) h2.2.2
      | act o a wf m' => exact h2
      | fin g m' => exact h2

/-- A stack containing an Initialize frame inhibits R4: if some frame has `IniF` true, it is `ini0` or `ini1 _`, both of which `inhibit` lists as inhibiting frames, so `inhibit s = true`. -/
theorem inhibit_of_ini (s : List Fr) (h : s.any IniF = true) : inhibit s = true := by
  obtain ⟨f, hf, hfv⟩ := List.any_eq_true.1 h
  unfold inhibit
  exact List.any_eq_true.2 ⟨f, hf, by cases f <;> simp_all [IniF]⟩

/-- Automatic R4 cannot fire on a memory whose stack contains an Initialize frame. By `inhibit_of_ini` the `inhibit` test in the `r4auto` guard is true, so the guard's `!inhibit` condition fails and `r4auto` returns `m` unchanged, regardless of the other guard conditions. -/
theorem r4auto_ini (u : NView) (m : Mem) (h : m.stk.any IniF = true) : r4auto u m = m := by
  simp [r4auto, inhibit_of_ini _ h]

/-- Automatic R4 preserves absence of Initialize frames: if `m.stk` has no `IniF` frame, then either the `r4auto` guard fires and replaces the stack by `[.r4go _, .r4fin]`, which has no `IniF` frame, or the guard fails and the stack is unchanged. -/
theorem r4auto_free (u : NView) (m : Mem) (h : m.stk.any IniF = false) :
    (r4auto u m).stk.any IniF = false := by
  unfold r4auto
  split
  · simp [IniF]
  · exact h


/-- Resolving `m`'s pending move with `arrive` at view `u` leaves no pending move: the resulting memory's `pending` field is `none`. No hypothesis on `u` or `m` is needed. -/
theorem arrive_pend (u : NView) (m : Mem) : (arrive u m).pending = none := by
  exact Shared.ArrivePend.arrive_pending u m

/-- The trace length after `arrive` at view `u` equals `tlE m` (the trace length after resolving the pending move at the dummy view). The hypothesis `hent` says that whenever `m` has a pending move `p`, the view `u` has a non-`none` entry, so the arrival is actually recorded; without a pending move the equality holds unconditionally. -/
theorem arrive_len (u : NView) (m : Mem) (hent : ∀ p, m.pending = some p → u.entry ≠ none) :
    (arrive u m).trace.length = tlE m := by
  obtain ⟨map, trace, pending, sr1, sr2, dang1, flag, abort, ex, stk⟩ := m
  obtain ⟨d, en, tk, cr⟩ := u
  cases pending with
  | none => rfl
  | some p =>
    cases en with
    | none => exact (hent p rfl rfl).elim
    | some e =>
      cases trace with
      | nil => simp [tlE, arrive]
      | cons s t => by_cases h : p = s.2 <;> simp [tlE, arrive, h]

/-- One core step from an Initialize-shaped stack is `Good` at the rank `cost` of `m.stk` at the trace length after arrival. The hypothesis `hS` says `m.stk` is an `IniShape` stack for the carried hand `u.carried`; the step is `exec N Δ u 256 (r4auto u (arrive u m))`, i.e. arrival, the R4 trigger, then the frame interpreter. The bound is `cost (arrive u m).trace.length m.stk`. -/
theorem core_good (N Δ : ℕ) (u : NView) (m : Mem) (hS : IniShape u.carried m.stk) :
    Good u.carried (cost (arrive u m).trace.length m.stk)
      (exec N Δ u 256 (r4auto u (arrive u m))) := by
  cases hi : m.stk.any IniF
  · have hf : (r4auto u (arrive u m)).stk.any IniF = false :=
      r4auto_free u _ (by rw [arrive_stk]; exact hi)
    have h := exec_good N Δ u u.carried rfl 256 (r4auto u (arrive u m)) (IniShape.free _ _ hf)
      (fun h' => by rw [hf] at h'; cases h')
    rw [cost_free _ _ hf] at h
    exact good_mono h (Nat.zero_le _)
  · rw [r4auto_ini u _ (by rw [arrive_stk]; exact hi)]
    have h := exec_good N Δ u u.carried rfl 256 (arrive u m) (by rw [arrive_stk]; exact hS)
      (fun _ => arrive_pend u m)
    rwa [arrive_stk] at h

/-- If the state `s` decodes to the memory `m` (`hs`), then the state produced by `coreRule N Δ s u` also decodes to some memory `m'`. The conclusion only asserts decodability of the new state, not which memory it is. -/
theorem core_decode (N Δ s : ℕ) (u : NView) (m : Mem)
    (hs : Encodable.decode (α := Mem) s = some m) :
    ∃ m', Encodable.decode (α := Mem) (coreRule N Δ s u).state = some m' := by
  unfold coreRule
  rw [hs]
  dsimp only
  split
  · split
    · exact ⟨_, Encodable.encodek _⟩
    · split
      · exact ⟨_, Encodable.encodek _⟩
      · exact ⟨_, Encodable.encodek _⟩
  · exact ⟨_, Encodable.encodek _⟩
  · exact ⟨_, Encodable.encodek _⟩

/-- **One computational step** of the core rule from an Initialize-shaped stack. -/
theorem core_rule_good (N Δ s : ℕ) (u : NView) (m : Mem)
    (hs : Encodable.decode (α := Mem) s = some m) (hS : IniShape u.carried m.stk) (m'' : Mem)
    (hd : Encodable.decode (α := Mem) (coreRule N Δ s u).state = some m'') :
    (∀ c', CarryOK u.carried (coreRule N Δ s u).op c' → IniShape c' m''.stk) ∧
    (NoOp2 (coreRule N Δ s u).op →
      iRank m'' ≤ cost (arrive u m).trace.length m.stk ∧
      ∀ p, (coreRule N Δ s u).act = .go p → Qual m''.stk →
        iRank m'' < cost (arrive u m).trace.length m.stk) := by
  have hG := core_good N Δ u m hS
  simp only [coreRule, hs] at hd ⊢
  generalize exec N Δ u 256 (r4auto u (arrive u m)) = res at hd hG ⊢
  cases res with
  | act o a wf m1 =>
    cases a with
    | wait =>
      simp only [Encodable.encodek, Option.some.injEq] at hd
      subst hd
      exact ⟨hG.1, fun hn => ⟨(hG.2 hn).1, fun p hp => by cases hp⟩⟩
    | go p =>
      by_cases hpd : p < u.degree
      · simp only [hpd, ↓reduceIte, Encodable.encodek, Option.some.injEq] at hd ⊢
        subst hd
        refine ⟨hG.1, fun hn => ⟨((hG.2 hn).2 p rfl).1, fun q hq hQ => ?_⟩⟩
        simp only [CAct.go.injEq] at hq
        subst hq
        exact ((hG.2 hn).2 _ rfl).2 hQ
      · simp only [hpd, ↓reduceIte, Encodable.encodek, Option.some.injEq] at hd ⊢
        subst hd
        exact ⟨hG.1, fun hn => ⟨(hG.2 hn).1, fun q hq => by cases hq⟩⟩
  | fin g m1 =>
    simp only [Encodable.encodek, Option.some.injEq] at hd
    subst hd
    exact ⟨fun c' hc' => by rw [hc'.1 rfl]; exact hG.1, fun _ => ⟨hG.2, fun q hq => by cases hq⟩⟩
  | ctl m1 =>
    simp only [Encodable.encodek, Option.some.injEq] at hd
    subst hd
    exact ⟨fun c' hc' => by rw [hc'.1 rfl]; exact hG.1, fun _ => ⟨hG.2, fun q hq => by cases hq⟩⟩

/-! ## The protocol rule, token operations and the graph -/

/-- A link from `x` avoiding `z ≠ x` (p. 30 model); `Shared.DegreeTwoLe.exists_adj_ne`. -/
theorem exists_adj_ne (w : GraphInst) (x z : Fin w.n) (hxz : x ≠ z) :
    ∃ p : Fin w.D, p.val < w.G.degree x ∧ w.G.nbr x p ≠ z :=
  Shared.DegreeTwoLe.exists_adj_ne w x z hxz

/-- Every node has at least two ports (p. 30 model); `Shared.DegreeTwoLe.degree_two_le`. -/
theorem degree_two_le (w : GraphInst) (x : Fin w.n) : 2 ≤ w.G.degree x :=
  Shared.DegreeTwoLe.degree_two_le w x

/-- The port bound `w.D` of a graph instance `w` is at least `2`: every node has at least two ports (`degree_two_le` at the home node `w.h`), and `w.G.degree_le` bounds every degree by `w.D`. -/
theorem two_le_D (w : GraphInst) : 2 ≤ w.D := le_trans (degree_two_le w w.h) (w.G.degree_le w.h)

/-- If `2 ≤ D` (`hD`) and the natural-number operation `o` converts to no operation under `convOp D` (`h`), then `o` is `NoOp2`: it is absent, or acts on a port `q ≥ 2`. A port `q < 2` would be below `D` and would convert to a real operation, contradicting `h`, and a portless `some (_, none)` converts to `some (_, none)`, not `none`. -/
theorem noOp2_of_conv (D : ℕ) (hD : 2 ≤ D) (o : Option (Bool × Option ℕ))
    (h : convOp D o = none) : NoOp2 o := by
  rcases o with _ | ⟨bb, _ | q⟩
  · trivial
  · simp [convOp, convPlace] at h
  · show 2 ≤ q
    by_contra hq
    have hqD : q < D := by omega
    simp [convOp, convPlace, hqD] at h

/-- The protocol rule for instance `w` at state `s` and local view `v` is either the guard's hold reply — state `s` unchanged, operation `none`, action `.wait` — or the decorated core rule: state, operation (via `convOp w.D`) and action of `coreRule w.n (delta w) s (forget v)`. At least one disjunct holds; the guard gives the second when the decorated reply is legal on `v`, the first otherwise. -/
theorem rule_cases (w : GraphInst) (s : ℕ) (v : LocalView w.D) :
    (((dobrevProtocol w).rule s v).state = s ∧ ((dobrevProtocol w).rule s v).operation = none ∧
      ((dobrevProtocol w).rule s v).action = .wait) ∨
    (((dobrevProtocol w).rule s v).state = (coreRule w.n (delta w) s (forget v)).state ∧
      ((dobrevProtocol w).rule s v).operation =
        convOp w.D (coreRule w.n (delta w) s (forget v)).op ∧
      ((dobrevProtocol w).rule s v).action =
        (decorate w.D (coreRule w.n (delta w) s (forget v))).action) := by
  have e1 : ((dobrevProtocol w).rule s v).state = (genRule w.n (delta w) w.D s v).state := rfl
  have e2 : ((dobrevProtocol w).rule s v).operation =
    (genRule w.n (delta w) w.D s v).operation := rfl
  have e3 : ((dobrevProtocol w).rule s v).action = (genRule w.n (delta w) w.D s v).action := rfl
  rw [e1, e2, e3]
  unfold genRule
  by_cases hg : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = true
  · right
    rw [guard_passes _ _ _ hg]
    exact ⟨rfl, rfl, rfl⟩
  · left
    exact guard_fires_keeps_state _ _ _ (by simpa using hg)

/-- If the state `s` decodes to the memory `m` (`hs`), then the state produced by `(dobrevProtocol w).rule s v` decodes to some memory `m'`, for any local view `v`. This covers both cases of `rule_cases`: the hold reply keeps `s` (hence `m`), and the decorated core rule is handled by `core_decode`. -/
theorem rule_decode (w : GraphInst) (s : ℕ) (v : LocalView w.D) (m : Mem)
    (hs : Encodable.decode (α := Mem) s = some m) :
    ∃ m', Encodable.decode (α := Mem) ((dobrevProtocol w).rule s v).state = some m' := by
  rcases rule_cases w s v with ⟨h1, -, -⟩ | ⟨h1, -, -⟩
  · rw [h1]; exact ⟨m, hs⟩
  · rw [h1]; exact core_decode _ _ _ _ m hs

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
/-- If decorating the core reply `r` at bound `D` yields the action `.go q` (`h`), then the core reply itself requested the move `.go q.val`: the natural-number port underlying `q` is exactly the port `r` asked for. In particular `r.act` is a `.go`, not `.wait` or `.stop`. -/
theorem decorate_go_inv (D : ℕ) (r : CReply) (q : Fin D) (h : (decorate D r).action = .go q) :
    r.act = .go q.val := by
  rcases ha : r.act with _ | p | _
  · simp [decorate, ha] at h
  · simp only [decorate, ha] at h
    split_ifs at h with hp <;> (cases h; try rfl)
  · simp [decorate, ha] at h

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
/-- If taking action `a` at node `x` in the network of `w.G` leaves the agent in transit on port `p` (`h`), then `a` must be the move `.go p`. A `.wait` or `.stop` action cannot produce a `.transit` outcome. -/
theorem afterAct_transit {w : GraphInst} (x : Fin w.n) (a : Action w.D) (p : Fin w.D)
    (h : afterAct (net w.G) x a = .transit p) : a = .go p := by
  cases a with
  | wait => simp [afterAct] at h
  | go q =>
    simp only [afterAct] at h
    split_ifs at h <;> cases h
    rfl
  | stop o => simp [afterAct] at h

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
theorem chosen_frozen {w : GraphInst} {k : ℕ} {r0 r : Resources w k} {i : Fin k} {x : Fin w.n}
    {op : Option (Bool × Place w.D)} (h : Chosen r0 r i x op) (hpl : r.places = r0.places) :
    op = none := by
  rcases op with _ | ⟨_ | _, p⟩
  · rfl
  · obtain ⟨_, _, hpr, hr⟩ := h
    have := congrFun hpl (x, p)
    subst hr
    simp [replace] at this <;> omega
  · obtain ⟨_, _, hr⟩ := h
    have := congrFun hpl (x, p)
    subst hr
    simp [replace] at this

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
theorem chosen_carry_ne {w : GraphInst} {k : ℕ} {r0 r : Resources w k} {i : Fin k}
    {x : Fin w.n} {op : Option (Bool × Place w.D)} (h : Chosen r0 r i x op) (j : Fin k)
    (hj : j ≠ i) : r.carry j = r0.carry j := by
  rcases op with _ | ⟨_ | _, p⟩
  · rw [show r = r0 from h]
  · obtain ⟨_, _, _, hr⟩ := h
    subst hr
    simp [replace, Function.update_of_ne hj]
  · obtain ⟨_, _, hr⟩ := h
    subst hr
    simp [replace, Function.update_of_ne hj]

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
theorem carryOK_of_chosen {w : GraphInst} {k : ℕ} {r0 r : Resources w k} {i : Fin k}
    {x : Fin w.n} {o : Option (Bool × Option ℕ)} (h : Chosen r0 r i x (convOp w.D o)) :
    CarryOK (r0.carry i) o (r.carry i) := by
  refine ⟨fun ho => ?_, fun ho => ?_⟩
  · subst ho
    rw [show r = r0 from h]
  · subst ho
    obtain ⟨_, _, hr⟩ := h
    subst hr
    simp [replace]

theorem step_other_state {w : GraphInst} {k : ℕ} {b : Fin w.n} {P : TokenPlaces.Protocol w}
    {c d : Configuration w k} {j i : Fin k} {death : Bool} (hs : Step b P c d j death)
    (hij : j ≠ i) : d.agents.state i = c.agents.state i := by
  have hne := Ne.symm hij
  cases hs with
  | delay _ _ _ => rfl
  | node _ r _ _ _ =>
    rw [TokensProtocolFairRun.compute_agents]
    simp [actStep, Function.update_of_ne hne]
  | arrival _ p tail _ _ _ r _ _ =>
    rw [TokensProtocolFairRun.compute_agents]
    simp only [actStep, Function.update_of_ne hne, delivered, arriveStep]
    split_ifs <;> simp
  | death _ p tail _ _ _ =>
    simp only [destroy, delivered, arriveStep]
    split_ifs <;> simp

/-! ## The Initialize shape on reachable configurations -/

theorem shape_zero {c : ℕ} {s : List Fr} (h : IniShape c s) : IniShape 0 s := by
  cases h <;> first
    | exact IniShape.free _ _ ‹_›
    | exact IniShape.a _
    | exact IniShape.b _ _ _ _ ‹_›
    | exact IniShape.c1 _ _
    | exact IniShape.d _ _ _ _ ‹_›
    | exact IniShape.e _ _ _ _ ‹_›
    | exact IniShape.f1 _ _ _ _
    | exact IniShape.f2 _ _ _ _
    | exact IniShape.f3 _ _ _ _
    | exact IniShape.f4 _ _ _ _
    | exact IniShape.f5 _ _ _ _
    | exact IniShape.f6 _ _ _
    | exact IniShape.g1 _ _ _ _
    | exact IniShape.g2 _ _ _
    | exact IniShape.g3 _ _ _
    | exact IniShape.g4 _ _ _
    | exact IniShape.g5 _ _ _
    | exact IniShape.g6 _ _ _

/-- The Initialize shape of every agent's stack, read with its carried tokens. -/
def ShapeInv (w : GraphInst) {k : ℕ} (c : Configuration w k) : Prop :=
  ∀ i m, Encodable.decode (α := Mem) (c.agents.state i) = some m →
    IniShape (c.resources.carry i) m.stk

theorem own_shape (w : GraphInst) {k : ℕ} (s : ℕ) (v : LocalView w.D) (m : Mem)
    (hs : Encodable.decode (α := Mem) s = some m) (hS : IniShape v.carried m.stk)
    (r0 r : Resources w k) (i : Fin k) (x : Fin w.n) (hcar : v.carried = r0.carry i)
    (hch : Chosen r0 r i x ((dobrevProtocol w).rule s v).operation) (m' : Mem)
    (hd : Encodable.decode (α := Mem) ((dobrevProtocol w).rule s v).state = some m') :
    IniShape (r.carry i) m'.stk := by
  rcases rule_cases w s v with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · rw [h1, hs, Option.some.injEq] at hd
    subst hd
    rw [h2] at hch
    rw [show r = r0 from hch, ← hcar]
    exact hS
  · rw [h2] at hch
    rw [h1] at hd
    exact (core_rule_good w.n (delta w) s (forget v) m hs hS m' hd).1 _
      (by rw [show (forget v).carried = r0.carry i from hcar]; exact carryOK_of_chosen hch)

theorem shapeInv_reachable (w : GraphInst) (b : Fin w.n) {k : ℕ} {c : Configuration w k}
    (h : Reachable b (dobrevProtocol w) c) : ShapeInv w c := by
  induction h with
  | initial =>
    intro i m hm
    have h0 : Encodable.decode (α := Mem) (Encodable.encode mem0) = some m := hm
    rw [Encodable.encodek, Option.some.injEq] at h0
    subst h0
    exact IniShape.a _
  | @next c d i death hr hs ih =>
    cases hs with
    | delay => exact ih
    | node _ r hen hch _ =>
      intro j m hm
      rw [(TokensProtocolTraceSound.compute_fields c i r _).1] at hm
      rw [compute_resources]
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self] at hm
        obtain ⟨m0, hm0e⟩ := dobrev_states_coded w b hr j
        have hm0 : Encodable.decode (α := Mem) (c.agents.state j) = some m0 := by
          rw [hm0e, Encodable.encodek]
        exact own_shape w _ (localView c j) m0 hm0 (ih j m0 hm0) c.resources r j _ rfl hch m hm
      · rw [Function.update_of_ne hji] at hm
        rw [chosen_carry_ne hch j hji]
        exact ih j m hm
    | arrival _ p tail _ _ _ r hch _ =>
      intro j m hm
      rw [(TokensProtocolTraceSound.compute_fields _ i r _).1] at hm
      rw [compute_resources]
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self] at hm
        obtain ⟨m0, hm0e⟩ := dobrev_states_coded w b hr j
        have hm0 : Encodable.decode (α := Mem) ((delivered c b j p).agents.state j) = some m0 := by
          rw [delivered_state, hm0e, Encodable.encodek]
        have hm0' : Encodable.decode (α := Mem) (c.agents.state j) = some m0 := by
          rw [hm0e, Encodable.encodek]
        exact own_shape w _ (localView (delivered c b j p) j) m0 hm0 (ih j m0 hm0') c.resources r
          j _ rfl hch m hm
      · rw [Function.update_of_ne hji, delivered_state] at hm
        rw [chosen_carry_ne hch j hji]
        exact ih j m hm
    | death _ p tail _ _ _ =>
      intro j m hm
      have hm' : Encodable.decode (α := Mem) (c.agents.state j) = some m := by
        rw [← delivered_state c b i p]; exact hm
      show IniShape (Function.update c.resources.carry i 0 j) m.stk
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self]
        exact shape_zero (ih j m hm')
      · rw [Function.update_of_ne hji]
        exact ih j m hm'

/-! ## The rank -/

/-- The Initialize rank of agent `i`: `iRank` of its decoded memory. -/
noncomputable def mu (w : GraphInst) {k : ℕ} (c : Configuration w k) (i : Fin k) : ℕ :=
  match Encodable.decode (α := Mem) (c.agents.state i) with
  | some m => iRank m
  | none => 0

theorem mu_of {w : GraphInst} {k : ℕ} {c : Configuration w k} {i : Fin k} {m : Mem}
    (h : Encodable.decode (α := Mem) (c.agents.state i) = some m) : mu w c i = iRank m := by
  unfold mu; rw [h]

/-- The own step of an agent on an unchanged board: the rank does not increase, and it drops at a
move into a link when the new stack has an Initialize frame and no Grab-Token frame. -/
theorem own_rank (w : GraphInst) (s : ℕ) (v : LocalView w.D) (m0 : Mem)
    (hs : Encodable.decode (α := Mem) s = some m0) (hS : IniShape v.carried m0.stk)
    (hent : ∀ p, m0.pending = some p → v.entry ≠ none)
    (hop : ((dobrevProtocol w).rule s v).operation = none) (m'' : Mem)
    (hd : Encodable.decode (α := Mem) ((dobrevProtocol w).rule s v).state = some m'') :
    iRank m'' ≤ iRank m0 ∧
    (∀ x p, afterAct (net w.G) x ((dobrevProtocol w).rule s v).action = .transit p →
      Qual m''.stk → iRank m'' < iRank m0) := by
  rcases rule_cases w s v with ⟨h1, -, h3⟩ | ⟨h1, h2, h3⟩
  · rw [h1, hs, Option.some.injEq] at hd
    subst hd
    exact ⟨le_refl _, fun x p ha => by rw [h3] at ha; simp [afterAct] at ha⟩
  · rw [h2] at hop
    have hn := noOp2_of_conv w.D (two_le_D w) _ hop
    rw [h1] at hd
    have hr := core_rule_good w.n (delta w) s (forget v) m0 hs hS m'' hd
    have hent' : ∀ p, m0.pending = some p → (forget v).entry ≠ none := by
      intro p hp he
      apply hent p hp
      simpa [forget] using he
    have he : cost (arrive (forget v) m0).trace.length m0.stk = iRank m0 := by
      rw [arrive_len _ _ hent']; rfl
    rw [he] at hr
    refine ⟨(hr.2 hn).1, fun x p ha hq => ?_⟩
    have hgo := afterAct_transit x _ p ha
    rw [h3] at hgo
    exact (hr.2 hn).2 _ (decorate_go_inv _ _ _ hgo) hq

theorem qual_of (s : List Fr) (P G : Fr → Bool) (hP : ∀ f, P f = IniF f)
    (hG : ∀ f, G f = GrabF f) (h1 : s.any P = true) (h2 : s.any G = false) : Qual s := by
  have e1 : P = IniF := funext hP
  have e2 : G = GrabF := funext hG
  subst e1 e2
  exact ⟨h1, h2⟩

theorem dobrev_ini_rank (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) :
    ∃ μ : Configuration w (delta w + 1) → Fin (delta w + 1) → ℕ,
      ∀ (c c' : Configuration w (delta w + 1)) (j i : Fin (delta w + 1)) (d : Bool),
        Reachable b (dobrevProtocol w) c → Step b (dobrevProtocol w) c c' j d →
        c'.resources.places = c.resources.places →
        (∀ m m' : Mem, Encodable.decode (α := Mem) (c.agents.state i) = some m →
          Encodable.decode (α := Mem) (c'.agents.state i) = some m' → m'.map = m.map) →
        μ c' i ≤ μ c i ∧
        (j = i → ∀ p m, c'.agents.status i = .transit p →
          Encodable.decode (α := Mem) (c'.agents.state i) = some m →
          (m.stk.any fun | .ini0 | .ini1 _ => true | _ => false) = true →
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
  · have hst := step_other_state hs hji
    have he : mu w c' i = mu w c i := by unfold mu; rw [hst]
    exact ⟨le_of_eq he, fun h => absurd h hji⟩
  subst hji
  have hinv := TokensProtocolTraceSound.inv_reachable w b hb hc
  have hsh := shapeInv_reachable w b hc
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
    have hop := chosen_frozen hch hpl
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
    obtain ⟨m'', hd⟩ := rule_decode w (c.agents.state j) (localView c j) m0 hm0
    have hd' : Encodable.decode (α := Mem) ((compute c j r ((dobrevProtocol w).rule
        (c.agents.state j) (localView c j))).agents.state j) = some m'' := by
      rw [hst, Function.update_self]; exact hd
    obtain ⟨hle, hlt⟩ := own_rank w _ (localView c j) m0 hm0 (hsh j m0 hm0) hent hop m'' hd
    rw [mu_of hd']
    refine ⟨hle, fun _ p m htr hm hini hgr _ => ?_⟩
    rw [hd', Option.some.injEq] at hm
    subst hm
    rw [hstat, Function.update_self] at htr
    exact hlt _ p htr (qual_of _ _ _ (fun f => by cases f <;> rfl) (fun f => by cases f <;> rfl)
      hini hgr)
  | arrival _ p tail _ _ hsafe r hch _ =>
    rw [compute_resources] at hpl
    have hop := chosen_frozen hch hpl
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
    obtain ⟨m'', hd⟩ := rule_decode w ((delivered c b j p).agents.state j)
      (localView (delivered c b j p) j) m0 hm0d
    have hd' : Encodable.decode (α := Mem) ((compute (delivered c b j p) j r
        ((dobrevProtocol w).rule ((delivered c b j p).agents.state j)
          (localView (delivered c b j p) j))).agents.state j) = some m'' := by
      rw [hst, Function.update_self]; exact hd
    obtain ⟨hle, hlt⟩ := own_rank w _ (localView (delivered c b j p) j) m0 hm0d (hsh j m0 hm0)
      hent hop m'' hd
    rw [mu_of hd']
    refine ⟨hle, fun _ q m htr hm hini hgr _ => ?_⟩
    rw [hd', Option.some.injEq] at hm
    subst hm
    rw [hstat, Function.update_self] at htr
    exact hlt _ q htr (qual_of _ _ _ (fun f => by cases f <;> rfl) (fun f => by cases f <;> rfl)
      hini hgr)


end MobilityMatters.Survey.BlackHoleSearch.TokensLivelockIniRank
