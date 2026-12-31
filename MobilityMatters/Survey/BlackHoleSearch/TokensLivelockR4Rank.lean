module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
public import MobilityMatters.Survey.BlackHoleSearch.TokensLivelockIniRank

@[expose] public section

/-!
# Dobrev et al. (2013), Lemma 14 (p. 43): a rank of one R4 run on a frozen board

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013) 28–45 [Dobrev2013Tokens], rule R4
(p. 35), Alg. 5 Grab-Token (p. 36), Alg. 7 Wake-Up (p. 37), Lemma 14 (p. 43). Piece of hub #3257
(`TokensLivelockDepR4.dobrev_r4_departures_stop`).

On one reachable event that changes no token place and after which agent `i` is still inside R4
(an `r4fin` frame in its memory before and after), a rank of `i` does not increase, and it
strictly decreases when the event is a departure of `i` (status `transit` after it) whose new
memory has no grab frame and no Explore/Verify frame.

Intended rank (a hint, not part of the statement): `0` when a grab frame is on the stack and the
agent carries no token (`grab0`–`grab3` then only take, which changes the places, or move
inside the grab loop); otherwise a count of the remaining moves of the linear R4 program
`r4go w → home, route [1], r4take, home, r4grab w → (grab0 | r4wake w) → home, wk0 → wk1 → r4fin`,
with `home` costing the trace length after the pending move is recorded by `arrive` (a `home` move
pops the trace), `route ps` costing `|ps|` (and lengthening the trace for a later `home`), `wk0`
one move, `wk1` none (its put changes the places, otherwise it pops), `r4take` none (a take or a
pop), and a grab frame with a carried token at most three moves before `grab0` pops. Inside R4
`r4auto` does not fire (`inhibit` holds at `r4fin`) and `grab3` does not re-trigger (`r4fin` on
the stack). Tools: `MemReach` (`TokensLivelockCentreMemReach`,
`TokensLivelockCentreReach.reachable_memReach`), `TokensLivelockSuspendRank` (`mu_compute`,
`step_other_state`, `own_rank` pattern), `guard_fires_keeps_state`.

| Source | Lean name | Status |
|---|---|---|
| Lemma 14 (p. 43), R4 (p. 35): rank of an R4 run on a frozen board | `dobrev_r4_run_rank` | PROVED |
| R4, Alg. 5, 7 (pp. 35–37): the stack shapes of an agent inside R4 | `Sh`, `shInv_reachable` | DEFINED; invariant PROVED (every `Reachable` configuration) |
| one control frame inside R4 / outside R4 / the frame interpreter / one core step | `step_r4`, `step_free`, `step_clean`, `exec_shape`, `exec_rank`, `core_shape`, `core_rank` | PROVED |
| own step through the guard on an unchanged board | `own_rank` | PROVED |

Proof (hub #3317). The rank is `mu` = `rk` of the decoded memory = `cost t stk`, with `t` the
trace length after the pending arrival (`TokensLivelockIniRank.tlE`):
`3t+4` at `[r4go w, r4fin]`, `3t+3|ps|+1` at `[home, route ps, r4take, home, r4grab w, r4fin]`,
`2t+3|ps|+1` at `[route ps, r4take, home, r4grab w, r4fin]`, `2t+1` at
`[r4take, home, r4grab w, r4fin]` and `[home, r4grab w, r4fin]`, `t+1` at `[r4grab w, r4fin]`,
`[r4wake w, r4fin]`, `[home, wk0, r4fin]`, `1` at `[wk0, r4fin]`, `0` otherwise (in particular on
every Grab-Token stack). The shape invariant `Sh c stk` (on every reachable configuration, with
`c` the carried tokens) lists the R4 stacks, the Grab-Token ones only with an empty hand
(`r4grab` pushes `grab0` only with an empty hand, Wake-Up's put empties it, and a take leaves
Grab-Token), and every stack without `r4fin`. Inside R4 `r4auto` is inhibited; every control
step keeps the rank, every move to a stack without a grab frame lowers it (`home` pops the trace
in `arrive`, `route`/`wk0` lower the frame count). Once `r4fin` runs, the stack `[mainLoop]` and
every stack reached from it by control steps has no `vFwd`/`vBack`/`r4fin` frame (`Clean`), so
within the same event R4 is re-entered only by a `grab3` take, which changes the places. Hence the
rank hint's "grab frame with a carried token" case never arises. Standard axioms only.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLivelockR4Rank
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- The stacks of an agent inside R4 (with `c` the carried tokens), and every stack without
`r4fin`. -/
inductive Sh : ℕ → List Fr → Prop
  | z (c : ℕ) (w : Bool) : Sh c [.r4go w, .r4fin]
  | a (c : ℕ) (ps : List ℕ) (w : Bool) : Sh c [.home, .route ps, .r4take, .home, .r4grab w, .r4fin]
  | b (c : ℕ) (ps : List ℕ) (w : Bool) : Sh c [.route ps, .r4take, .home, .r4grab w, .r4fin]
  | cc (c : ℕ) (w : Bool) : Sh c [.r4take, .home, .r4grab w, .r4fin]
  | d (c : ℕ) (w : Bool) : Sh c [.home, .r4grab w, .r4fin]
  | e (c : ℕ) (w : Bool) : Sh c [.r4grab w, .r4fin]
  | g0 (w : Bool) : Sh 0 [.grab0, .r4wake w, .r4fin]
  | g1 (w : Bool) : Sh 0 [.grab1, .r4wake w, .r4fin]
  | g2 (w : Bool) : Sh 0 [.grab2, .r4wake w, .r4fin]
  | g3 (w : Bool) : Sh 0 [.grab3, .r4wake w, .r4fin]
  | wv (c : ℕ) (w : Bool) : Sh c [.r4wake w, .r4fin]
  | h1 (c : ℕ) : Sh c [.home, .wk0, .r4fin]
  | h2 (c : ℕ) : Sh c [.wk0, .r4fin]
  | h3 (c : ℕ) : Sh c [.wk1, .r4fin]
  | q1 (qs : List ℕ) : Sh 0 [.route qs, .home, .grab0, .r4fin]
  | q2 : Sh 0 [.home, .grab0, .r4fin]
  | q3 : Sh 0 [.grab0, .r4fin]
  | q4 : Sh 0 [.grab1, .r4fin]
  | q5 : Sh 0 [.grab2, .r4fin]
  | q6 : Sh 0 [.grab3, .r4fin]
  | f (c : ℕ) : Sh c [.r4fin]
  | free (c : ℕ) (s : List Fr) (h : Fr.r4fin ∉ s) : Sh c s

/-- Remaining moves of the R4 program (`t` = trace length). -/
def cost (t : ℕ) : List Fr → ℕ
  | [.r4go _, .r4fin] => 3 * t + 4
  | [.home, .route ps, .r4take, .home, .r4grab _, .r4fin] => 3 * t + 3 * ps.length + 1
  | [.route ps, .r4take, .home, .r4grab _, .r4fin] => 2 * t + 3 * ps.length + 1
  | [.r4take, .home, .r4grab _, .r4fin] => 2 * t + 1
  | [.home, .r4grab _, .r4fin] => 2 * t + 1
  | [.r4grab _, .r4fin] => t + 1
  | [.r4wake _, .r4fin] => t + 1
  | [.home, .wk0, .r4fin] => t + 1
  | [.wk0, .r4fin] => 1
  | _ => 0

/-- The R4 rank of a memory. -/
def rk (m : Mem) : ℕ := cost (TokensLivelockIniRank.tlE m) m.stk

/-- Whether a frame is a Verify walk frame: `true` exactly for `.vFwd _` and `.vBack _`, and `false` for every other frame. Used by `Clean` to exclude such frames from a stack. -/
def VF : Fr → Bool
  | .vFwd _ => true
  | .vBack _ => true
  | _ => false

/-- Stacks from which control steps never reach `r4fin`. -/
def Clean (s : List Fr) : Prop := Fr.r4fin ∉ s ∧ s.any VF = false

/-- No token operation at the centre. -/
def NoC (o : Option (Bool × Option ℕ)) : Prop := ∀ bb, o ≠ some (bb, none)

/-- Monotonicity of `cost` in its trace-length parameter: if `t ≤ t'`, then for every stack `s`, `cost t s ≤ cost t' s`. No hypothesis on `s` is needed. -/
theorem cost_mono {t t' : ℕ} (h : t ≤ t') (s : List Fr) : cost t s ≤ cost t' s := by
  unfold cost
  split <;> omega

/-- If `m.pending = none`, the R4 rank of `m` is `cost m.trace.length m.stk`: with no pending move, `TokensLivelockIniRank.tlE m` reduces to `m.trace.length`. -/
theorem rk_none (m : Mem) (h : m.pending = none) : rk m = cost m.trace.length m.stk := by
  rw [rk, TokensLivelockIniRank.tlE_none m h]

/-- Recording a pending move to port `p` raises the rank by at most one trace step: for every memory `m` and port `p`, `rk { m with pending := some p } ≤ cost (m.trace.length + 1) m.stk`, where the stack is unchanged. This follows from `TokensLivelockIniRank.tlE_go_le` and `cost_mono`. -/
theorem rk_go_le (m : Mem) (p : ℕ) :
    rk { m with pending := some p } ≤ cost (m.trace.length + 1) m.stk :=
  cost_mono (TokensLivelockIniRank.tlE_go_le m p) _

/-! ## Frame facts -/

set_option maxHeartbeats 2000000 in
/-- One frame step does not change the pending move: for every `N`, `Δ`, view `v`, memory `m` and frame `fr`, the resulting memory `TokensLivelockIniRank.resM (step1 N Δ v m fr)` has the same `pending` as `m`. No hypothesis on `fr` or `m` is needed. -/
theorem step1_pending (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) :
    (TokensLivelockIniRank.resM (step1 N Δ v m fr)).pending = m.pending := by
  cases fr <;> simp only [step1] <;> (repeat' split) <;>
    simp [TokensLivelockIniRank.resM, push, addNode, addQuasi]

/-- A stack `s` is in the free form `FR` when it contains no `r4fin` frame, or it is exactly `[.r4go w, .r4fin]` for some `w`, or exactly `[.r4wake w, .r4fin]` for some `w`. -/
def FR (s : List Fr) : Prop :=
  Fr.r4fin ∉ s ∨ (∃ w, s = [.r4go w, .r4fin]) ∨ ∃ w, s = [.r4wake w, .r4fin]

set_option maxHeartbeats 2000000 in
/-- A frame step starting outside R4 stays in free form: if `Fr.r4fin ∉ fr :: m.stk`, then the stack of the resulting memory `TokensLivelockIniRank.resM (step1 N Δ v m fr)` satisfies `FR`. -/
theorem step_free (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (h : Fr.r4fin ∉ fr :: m.stk) :
    FR (TokensLivelockIniRank.resM (step1 N Δ v m fr)).stk := by
  simp only [List.mem_cons, not_or] at h
  obtain ⟨h1, h2⟩ := h
  cases fr <;> simp only [step1] <;> (repeat' split) <;>
    simp_all [FR, TokensLivelockIniRank.resM, push, addNode, addQuasi]

/-- The classification of a `Res` obtained from a `Clean` stack. For `.ctl m'` it requires `Clean m'.stk`. For `.act o _ _ m'` (the action and witness fields are ignored), if `Fr.r4fin ∈ m'.stk` then the operation must be `some (false, none)`, a take with no port. For `.fin _ m'` it requires `Fr.r4fin ∉ m'.stk`. -/
def CR : Res → Prop
  | .ctl m' => Clean m'.stk
  | .act o _ _ m' => Fr.r4fin ∈ m'.stk → o = some (false, none)
  | .fin _ m' => Fr.r4fin ∉ m'.stk

set_option maxHeartbeats 2000000 in
/-- A frame step starting from a `Clean` stack yields a `CR` result: if `Clean (fr :: m.stk)`, i.e. `fr :: m.stk` contains no `r4fin` frame and no frame with `VF = true`, then `CR (step1 N Δ v m fr)`. -/
theorem step_clean (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (h : Clean (fr :: m.stk)) :
    CR (step1 N Δ v m fr) := by
  obtain ⟨h1, h2⟩ := h
  simp only [List.mem_cons, not_or, List.any_cons, Bool.or_eq_false_iff] at h1 h2
  obtain ⟨h1, h1'⟩ := h1
  obtain ⟨h2, h2'⟩ := h2
  cases fr <;> simp only [step1] <;> (repeat' split) <;>
    simp_all [CR, Clean, VF, push, addNode, addQuasi]

/-! ## One frame inside R4 -/

/-- The one-step rank invariant for a frame inside R4, with `c` the number of carried tokens and `r0` the rank bound. For `.ctl m'` it requires `Sh c m'.stk`, `cost m'.trace.length m'.stk ≤ r0` whenever `Fr.r4fin ∈ m'.stk`, and `Clean m'.stk` whenever `Fr.r4fin ∉ m'.stk`. For `.act o a _ m'` it requires `Sh c' m'.stk` for every `c'` with `TokensLivelockIniRank.CarryOK c o c'`; and when `NoC o` holds and `Fr.r4fin ∈ m'.stk`, it requires `cost m'.trace.length m'.stk ≤ r0`, and for every `p` with `a = .go p`, `rk { m' with pending := some p } ≤ r0`, strictly below `r0` when `m'.stk` contains no frame with `TokensLivelockIniRank.GrabF = true`. For `.fin _ m'` it requires `Sh c m'.stk` and `cost m'.trace.length m'.stk ≤ r0` whenever `Fr.r4fin ∈ m'.stk`. -/
def SR (c r0 : ℕ) : Res → Prop
  | .ctl m' => Sh c m'.stk ∧ (Fr.r4fin ∈ m'.stk → cost m'.trace.length m'.stk ≤ r0) ∧
      (Fr.r4fin ∉ m'.stk → Clean m'.stk)
  | .act o a _ m' => (∀ c', TokensLivelockIniRank.CarryOK c o c' → Sh c' m'.stk) ∧
      (NoC o → Fr.r4fin ∈ m'.stk → cost m'.trace.length m'.stk ≤ r0 ∧
        ∀ p, a = .go p → rk { m' with pending := some p } ≤ r0 ∧
          (m'.stk.any TokensLivelockIniRank.GrabF = false → rk { m' with pending := some p } < r0))
  | .fin _ m' => Sh c m'.stk ∧ (Fr.r4fin ∈ m'.stk → cost m'.trace.length m'.stk ≤ r0)

/-- A control result already satisfying the R4 shape and rank bound gives `SR`. Given `Sh c m'.stk`, `Fr.r4fin ∈ m'.stk` and `cost m'.trace.length m'.stk ≤ r0`, the result `SR c r0 (.ctl m')` holds; its `Fr.r4fin ∉ m'.stk` case is vacuous by the membership hypothesis. -/
theorem sr_ctl {c r0 : ℕ} {m' : Mem} (hS : Sh c m'.stk) (hin : Fr.r4fin ∈ m'.stk)
    (h : cost m'.trace.length m'.stk ≤ r0) : SR c r0 (.ctl m') :=
  ⟨hS, fun _ => h, fun hn => absurd hin hn⟩

/-- The `mainLoop` stack satisfies `SR` for every `c` and `r0`: if `m'.stk = [.mainLoop]`, then `SR c r0 (.ctl m')` holds, since `[.mainLoop]` is an `Sh.free` stack with no `r4fin` frame and no `VF` frame, hence `Clean`. -/
theorem sr_main {c r0 : ℕ} {m' : Mem} (h : m'.stk = [.mainLoop]) : SR c r0 (.ctl m') := by
  refine ⟨?_, fun hh => ?_, fun _ => ?_⟩
  · rw [h]; exact Sh.free _ _ (by simp)
  · rw [h] at hh; simp at hh
  · rw [h]; exact ⟨by simp, by simp [VF]⟩

/-- The `SR` package for a frame step with no token operation (`none`): given `Sh c m'.stk`, `cost m'.trace.length m'.stk ≤ r0`, and the `go` bound `h2` — for every `p` with `a = .go p`, `rk { m' with pending := some p } ≤ r0`, strictly below `r0` when `m'.stk` has no `TokensLivelockIniRank.GrabF` frame — the result `SR c r0 (.act none a wf m')` holds. The shape clause follows since `CarryOK c none c'` forces `c' = c`, and the `NoC`/`r4fin` clause is exactly `h1` and `h2`. -/
theorem sr_none {c r0 : ℕ} {a : GAct} {wf : List (Option ℕ)} {m' : Mem} (hS : Sh c m'.stk)
    (h1 : cost m'.trace.length m'.stk ≤ r0)
    (h2 : ∀ p, a = .go p → rk { m' with pending := some p } ≤ r0 ∧
      (m'.stk.any TokensLivelockIniRank.GrabF = false → rk { m' with pending := some p } < r0)) :
    SR c r0 (.act none a wf m') :=
  ⟨fun c' hc' => by rw [hc'.1 rfl]; exact hS, fun _ _ => ⟨h1, h2⟩⟩

/-- The `SR` package for a frame step that puts a token at the centre (`some (true, none)`): given `Sh 0 m'.stk`, the result `SR c r0 (.act (some (true, none)) a wf m')` holds for every `c` and `r0`. The shape clause follows since `CarryOK c (some (true, none)) c'` forces `c' = 0`, and the `NoC` clause is vacuous, as `some (true, none)` is a centre operation. -/
theorem sr_put0 {c r0 : ℕ} {a : GAct} {wf : List (Option ℕ)} {m' : Mem} (hS : Sh 0 m'.stk) :
    SR c r0 (.act (some (true, none)) a wf m') :=
  ⟨fun c' hc => by rw [hc.2 rfl]; exact hS, fun h => (h true rfl).elim⟩

/-- The `SR` package for a frame step that takes a token with no port (`some (false, none)`): given `Sh c' m'.stk` for every `c'`, the result `SR c r0 (.act (some (false, none)) a wf m')` holds for every `c` and `r0`. The `NoC` clause is vacuous, as `some (false, none)` is a centre operation. -/
theorem sr_take0 {c r0 : ℕ} {a : GAct} {wf : List (Option ℕ)} {m' : Mem}
    (hS : ∀ c', Sh c' m'.stk) : SR c r0 (.act (some (false, none)) a wf m') :=
  ⟨fun c' _ => hS c', fun h => (h false rfl).elim⟩

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
set_option maxHeartbeats 4000000 in
/-- One frame step inside R4: if `v.carried = c`, the stack `fr :: m.stk` satisfies `Sh c (fr :: m.stk)`, contains `Fr.r4fin`, and `m.pending = none`, then `step1 N Δ v m fr` satisfies `SR c (cost m.trace.length (fr :: m.stk))`, i.e. the resulting stack stays in `Sh` (for every hand consistent with the operation) and its rank stays at most the `cost` of the input stack, strictly below that bound on a `go` departure from a stack with no `TokensLivelockIniRank.GrabF` frame. -/
theorem step_r4 (N Δ : ℕ) (v : NView) (c : ℕ) (hc : v.carried = c) (m : Mem) (fr : Fr)
    (hS : Sh c (fr :: m.stk)) (hin : Fr.r4fin ∈ fr :: m.stk) (hp : m.pending = none) :
    SR c (cost m.trace.length (fr :: m.stk)) (step1 N Δ v m fr) := by
  obtain ⟨map, trace, pending, sr1, sr2, dang1, flag, abort, ex, stk⟩ := m
  simp only at hS hin hp ⊢
  subst hp
  cases hS
  case free h => exact absurd hin h
  all_goals simp only [step1]
  all_goals (repeat' split)
  all_goals first
    | (exfalso; omega)
    | exact sr_main rfl
    | exact sr_ctl (by first | (constructor!; done) | (rw [← hc, ‹v.carried = 0›]; constructor!; done))
        (by simp [push]) (by simp [cost, push] <;> omega)
    | exact sr_put0 (by constructor!; done)
    | exact sr_take0 (fun _ => by constructor!; done)
    | exact sr_none (by constructor!; done) (by simp [cost, push] <;> omega) (by
        first
          | (intro p hp; cases hp; done)
          | (intro p hp; cases hp; refine ⟨?_, fun _ => ?_⟩ <;>
              simp [rk, TokensLivelockIniRank.tlE, arrive, cost, push] <;> omega)
          | (intro p hp; cases hp; refine ⟨le_trans (rk_go_le _ _) ?_,
              fun _ => lt_of_le_of_lt (rk_go_le _ _) ?_⟩ <;> simp [cost, push] <;> omega)
          | (intro p hp; cases hp; exact ⟨le_trans (rk_go_le _ _) (by simp [cost, push]),
              fun hq => by simp [TokensLivelockIniRank.GrabF, push] at hq⟩))

/-! ## The frame interpreter -/

/-- The shape of a frame-step result for an agent carrying `c` tokens before the step. For `.act o _ _ m'` it requires `Sh c' m'.stk` for every `c'` with `TokensLivelockIniRank.CarryOK c o c'`; for `.ctl m'` and `.fin _ m'` it requires `Sh c m'.stk`. Unlike `SR`, it imposes no rank bound. -/
def ShR (c : ℕ) : Res → Prop
  | .act o _ _ m' => ∀ c', TokensLivelockIniRank.CarryOK c o c' → Sh c' m'.stk
  | .ctl m' => Sh c m'.stk
  | .fin _ m' => Sh c m'.stk

/-- Every free-form stack is an `Sh` stack for every hand `c`: a stack with no `Fr.r4fin` is `Sh.free`, `[.r4go w, .r4fin]` is `Sh.z`, and `[.r4wake w, .r4fin]` is `Sh.wv`. -/
theorem sh_any {s : List Fr} (h : FR s) (c : ℕ) : Sh c s := by
  rcases h with h | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact Sh.free _ _ h
  · exact Sh.z _ _
  · exact Sh.wv _ _

/-- One frame step preserves the shape, with no rank bound: if `v.carried = c`, `Sh c (fr :: m.stk)` and `m.pending = none`, then `ShR c (step1 N Δ v m fr)`. If `fr :: m.stk` contains `Fr.r4fin` this is the shape part of `step_r4`; otherwise `step_free` puts the result in free form and `sh_any` applies. -/
theorem step_shape (N Δ : ℕ) (v : NView) (c : ℕ) (hc : v.carried = c) (m : Mem) (fr : Fr)
    (hS : Sh c (fr :: m.stk)) (hp : m.pending = none) : ShR c (step1 N Δ v m fr) := by
  by_cases hin : Fr.r4fin ∈ fr :: m.stk
  · have h := step_r4 N Δ v c hc m fr hS hin hp
    generalize step1 N Δ v m fr = r at h ⊢
    cases r with
    | ctl m' => exact h.1
    | act o a wf m' => exact h.1
    | fin g m' => exact h.1
  · have h := step_free N Δ v m fr hin
    generalize step1 N Δ v m fr = r at h ⊢
    cases r with
    | ctl m' => exact sh_any h c
    | act o a wf m' => exact fun c' _ => sh_any h c'
    | fin g m' => exact sh_any h c

/-- Iterating `step_shape` through the frame interpreter: for every fuel `f` and memory `m`, if `m.pending = none` and `Sh c m.stk`, then `ShR c (exec N Δ v f m)`. The zero-fuel and stopped cases are `Sh` itself (with `CarryOK` forcing `c' = c` for a no-operation result). -/
theorem exec_shape (N Δ : ℕ) (v : NView) (c : ℕ) (hc : v.carried = c) :
    ∀ (f : ℕ) (m : Mem), m.pending = none → Sh c m.stk → ShR c (exec N Δ v f m)
  | 0, m, _, hS => by
    simp only [exec]
    exact fun c' hc' => by rw [hc'.1 rfl]; exact hS
  | f + 1, m, hp, hS => by
    simp only [exec]
    split
    · exact fun c' hc' => by rw [hc'.1 rfl]; exact hS
    · rename_i fr rest hst
      have h1 : Sh c (fr :: ({ m with stk := rest } : Mem).stk) := by
        show Sh c (fr :: rest); rw [← hst]; exact hS
      have hpend := step1_pending N Δ v { m with stk := rest } fr
      have h2 := step_shape N Δ v c hc { m with stk := rest } fr h1 hp
      generalize step1 N Δ v { m with stk := rest } fr = r at h2 hpend ⊢
      cases r with
      | ctl m' => exact exec_shape N Δ v c hc f m' (hpend.trans hp) h2
      | act o a wf m' => exact h2
      | fin g m' => exact h2

/-- The rank package for an `exec` result, with bound `r0`. For `.act o a _ m'` it requires, under `NoC o` and `Fr.r4fin ∈ m'.stk`, `rk m' ≤ r0` and, for every `p` with `a = .go p`, `rk { m' with pending := some p } ≤ r0`, strictly below `r0` when `m'.stk` has no `TokensLivelockIniRank.GrabF` frame. For `.ctl m'` and `.fin _ m'` it requires `rk m' ≤ r0` whenever `Fr.r4fin ∈ m'.stk`. Unlike `SR`, it imposes no shape requirement. -/
def Good (r0 : ℕ) : Res → Prop
  | .act o a _ m' => NoC o → Fr.r4fin ∈ m'.stk → rk m' ≤ r0 ∧ ∀ p, a = .go p →
      rk { m' with pending := some p } ≤ r0 ∧
      (m'.stk.any TokensLivelockIniRank.GrabF = false → rk { m' with pending := some p } < r0)
  | .ctl m' => Fr.r4fin ∈ m'.stk → rk m' ≤ r0
  | .fin _ m' => Fr.r4fin ∈ m'.stk → rk m' ≤ r0

/-- Iterating `step_r4` (inside R4) and `step_clean` (outside R4) through the frame interpreter: for every fuel `f` and memory `m`, if `m.pending = none`, `Sh c m.stk`, `cost m.trace.length m.stk ≤ r0` whenever `Fr.r4fin ∈ m.stk`, and `Clean m.stk` whenever `Fr.r4fin ∉ m.stk`, then `Good r0 (exec N Δ v f m)`. -/
theorem exec_rank (N Δ : ℕ) (v : NView) (c r0 : ℕ) (hc : v.carried = c) :
    ∀ (f : ℕ) (m : Mem), m.pending = none → Sh c m.stk →
      (Fr.r4fin ∈ m.stk → cost m.trace.length m.stk ≤ r0) → (Fr.r4fin ∉ m.stk → Clean m.stk) →
      Good r0 (exec N Δ v f m)
  | 0, m, hp, _, hco, _ => by
    simp only [exec]
    exact fun _ hin => ⟨by rw [rk_none _ hp]; exact hco hin, fun p hp' => by cases hp'⟩
  | f + 1, m, hp, hS, hco, hcl => by
    simp only [exec]
    split
    · exact fun _ hin => ⟨by rw [rk_none _ hp]; exact hco hin, fun p hp' => by cases hp'⟩
    · rename_i fr rest hst
      have h1 : Sh c (fr :: ({ m with stk := rest } : Mem).stk) := by
        show Sh c (fr :: rest); rw [← hst]; exact hS
      have hpend := step1_pending N Δ v { m with stk := rest } fr
      by_cases hin : Fr.r4fin ∈ fr :: rest
      · have hco' : cost m.trace.length (fr :: rest) ≤ r0 := by
          rw [← hst]; exact hco (by rw [hst]; exact hin)
        have h2 := step_r4 N Δ v c hc { m with stk := rest } fr h1 hin hp
        generalize step1 N Δ v { m with stk := rest } fr = r at h2 hpend ⊢
        cases r with
        | ctl m' =>
          exact exec_rank N Δ v c r0 hc f m' (hpend.trans hp) h2.1
            (fun hh => le_trans (h2.2.1 hh) hco') h2.2.2
        | act o a wf m' =>
          intro hn hin'
          obtain ⟨hA, hB⟩ := h2.2 hn hin'
          refine ⟨by rw [rk_none m' (hpend.trans hp)]; exact le_trans hA hco', fun p hp' => ?_⟩
          obtain ⟨x, y⟩ := hB p hp'
          exact ⟨le_trans x hco', fun hq => lt_of_lt_of_le (y hq) hco'⟩
        | fin g m' =>
          intro hin'
          rw [rk_none m' (hpend.trans hp)]
          exact le_trans (h2.2 hin') hco'
      · have hcl' : Clean (fr :: rest) := by
          rw [← hst]; exact hcl (by rw [hst]; exact hin)
        have h2 := step_clean N Δ v { m with stk := rest } fr hcl'
        generalize step1 N Δ v { m with stk := rest } fr = r at h2 hpend ⊢
        cases r with
        | ctl m' =>
          exact exec_rank N Δ v c r0 hc f m' (hpend.trans hp) (Sh.free _ _ h2.1)
            (fun hh => absurd hh h2.1) (fun _ => h2)
        | act o a wf m' => exact fun hn hin' => absurd (h2 hin') (hn false)
        | fin g m' => exact fun hin' => absurd hin' h2

/-! ## One core step -/

/-- A stack containing `Fr.r4fin` inhibits the automatic R4 entry: if `Fr.r4fin ∈ s`, then `inhibit s = true`. -/
theorem inhibit_of_r4fin (s : List Fr) (h : Fr.r4fin ∈ s) : inhibit s = true := by
  unfold inhibit
  exact List.any_eq_true.2 ⟨_, h, rfl⟩

/-- Inside R4, the automatic R4 entry is a no-op: if `Fr.r4fin ∈ m.stk`, then `r4auto u m = m`, because `inhibit_of_r4fin` makes `inhibit m.stk` true. -/
theorem r4auto_in (u : NView) (m : Mem) (h : Fr.r4fin ∈ m.stk) : r4auto u m = m := by
  simp [r4auto, inhibit_of_r4fin _ h]

theorem r4auto_sh (u : NView) (m : Mem) (c : ℕ) (h : Sh c m.stk) :
    Sh c (r4auto u m).stk ∧ (r4auto u m).pending = m.pending := by
  unfold r4auto
  split
  · exact ⟨Sh.z _ _, rfl⟩
  · exact ⟨h, rfl⟩

theorem core_shape (N Δ s : ℕ) (u : NView) (m : Mem)
    (hs : Encodable.decode (α := Mem) s = some m) (hS : Sh u.carried m.stk) (m'' : Mem)
    (hd : Encodable.decode (α := Mem) (coreRule N Δ s u).state = some m'') :
    ∀ c', TokensLivelockIniRank.CarryOK u.carried (coreRule N Δ s u).op c' → Sh c' m''.stk := by
  obtain ⟨hA, hP⟩ := r4auto_sh u (arrive u m) u.carried
    (by rw [arrive_stk]; exact hS)
  have hG := exec_shape N Δ u u.carried rfl 256 _
    (hP.trans (TokensLivelockIniRank.arrive_pend u m)) hA
  simp only [coreRule, hs] at hd ⊢
  generalize exec N Δ u 256 (r4auto u (arrive u m)) = res at hd hG ⊢
  cases res with
  | act o a wf m1 =>
    cases a with
    | wait =>
      simp only [Encodable.encodek, Option.some.injEq] at hd
      subst hd
      exact hG
    | go p =>
      by_cases hpd : p < u.degree
      · simp only [hpd, ↓reduceIte, Encodable.encodek, Option.some.injEq] at hd ⊢
        subst hd
        exact hG
      · simp only [hpd, ↓reduceIte, Encodable.encodek, Option.some.injEq] at hd ⊢
        subst hd
        exact hG
  | fin g m1 =>
    simp only [Encodable.encodek, Option.some.injEq] at hd
    subst hd
    exact fun c' hc' => by rw [hc'.1 rfl]; exact hG
  | ctl m1 =>
    simp only [Encodable.encodek, Option.some.injEq] at hd
    subst hd
    exact fun c' hc' => by rw [hc'.1 rfl]; exact hG

theorem core_rank (N Δ s : ℕ) (u : NView) (m : Mem)
    (hs : Encodable.decode (α := Mem) s = some m) (hS : Sh u.carried m.stk)
    (hin : Fr.r4fin ∈ m.stk) (m'' : Mem)
    (hd : Encodable.decode (α := Mem) (coreRule N Δ s u).state = some m'') :
    NoC (coreRule N Δ s u).op → Fr.r4fin ∈ m''.stk →
      rk m'' ≤ cost (arrive u m).trace.length m.stk ∧
      ∀ p, (coreRule N Δ s u).act = .go p → m''.stk.any TokensLivelockIniRank.GrabF = false →
        rk m'' < cost (arrive u m).trace.length m.stk := by
  have hin' : Fr.r4fin ∈ (arrive u m).stk := by rw [arrive_stk]; exact hin
  have hG := exec_rank N Δ u u.carried (cost (arrive u m).trace.length m.stk) rfl 256 (arrive u m)
    (TokensLivelockIniRank.arrive_pend u m) (by rw [arrive_stk]; exact hS)
    (fun _ => by rw [arrive_stk]) (fun h => absurd hin' h)
  simp only [coreRule, hs, r4auto_in u _ hin'] at hd ⊢
  generalize exec N Δ u 256 (arrive u m) = res at hd hG ⊢
  cases res with
  | act o a wf m1 =>
    cases a with
    | wait =>
      simp only [Encodable.encodek, Option.some.injEq] at hd
      subst hd
      exact fun hn hin'' => ⟨(hG hn hin'').1, fun p hp => by cases hp⟩
    | go p =>
      by_cases hpd : p < u.degree
      · simp only [hpd, ↓reduceIte, Encodable.encodek, Option.some.injEq] at hd ⊢
        subst hd
        intro hn hin''
        have h := hG hn hin''
        refine ⟨(h.2 p rfl).1, fun q hq hQ => ?_⟩
        simp only [CAct.go.injEq] at hq
        subst hq
        exact (h.2 _ rfl).2 hQ
      · simp only [hpd, ↓reduceIte, Encodable.encodek, Option.some.injEq] at hd ⊢
        subst hd
        exact fun hn hin'' => ⟨(hG hn hin'').1, fun q hq => by cases hq⟩
  | fin g m1 =>
    simp only [Encodable.encodek, Option.some.injEq] at hd
    subst hd
    exact fun _ hin'' => ⟨hG hin'', fun q hq => by cases hq⟩
  | ctl m1 =>
    simp only [Encodable.encodek, Option.some.injEq] at hd
    subst hd
    exact fun _ hin'' => ⟨hG hin'', fun q hq => by cases hq⟩

/-! ## The protocol rule and reachable configurations -/

theorem noC_of_conv (D : ℕ) (o : Option (Bool × Option ℕ)) (h : convOp D o = none) : NoC o := by
  rintro bb rfl
  simp [convOp, convPlace] at h

theorem own_rank (w : GraphInst) (s : ℕ) (v : LocalView w.D) (m0 : Mem)
    (hs : Encodable.decode (α := Mem) s = some m0) (hS : Sh v.carried m0.stk)
    (hin : Fr.r4fin ∈ m0.stk) (hent : ∀ p, m0.pending = some p → v.entry ≠ none)
    (hop : ((dobrevProtocol w).rule s v).operation = none) (m'' : Mem)
    (hd : Encodable.decode (α := Mem) ((dobrevProtocol w).rule s v).state = some m'')
    (hin'' : Fr.r4fin ∈ m''.stk) :
    rk m'' ≤ rk m0 ∧
    (∀ x p, afterAct (net w.G) x ((dobrevProtocol w).rule s v).action = .transit p →
      m''.stk.any TokensLivelockIniRank.GrabF = false → rk m'' < rk m0) := by
  rcases TokensLivelockIniRank.rule_cases w s v with ⟨h1, -, h3⟩ | ⟨h1, h2, h3⟩
  · rw [h1, hs, Option.some.injEq] at hd
    subst hd
    exact ⟨le_refl _, fun x p ha => by rw [h3] at ha; simp [afterAct] at ha⟩
  · rw [h2] at hop
    have hn := noC_of_conv w.D _ hop
    rw [h1] at hd
    have hr := core_rank w.n (delta w) s (forget v) m0 hs hS hin m'' hd hn hin''
    have hent' : ∀ p, m0.pending = some p → (forget v).entry ≠ none := by
      intro p hp he
      apply hent p hp
      simpa [forget] using he
    have he : cost (arrive (forget v) m0).trace.length m0.stk = rk m0 := by
      rw [TokensLivelockIniRank.arrive_len _ _ hent']; rfl
    rw [he] at hr
    refine ⟨hr.1, fun x p ha hq => ?_⟩
    have hgo := TokensLivelockIniRank.afterAct_transit x _ p ha
    rw [h3] at hgo
    exact hr.2 _ (TokensLivelockIniRank.decorate_go_inv _ _ _ hgo) hq

set_option linter.unusedTactic false in
theorem sh_zero {c : ℕ} {s : List Fr} (h : Sh c s) : Sh 0 s := by
  cases h <;> first | exact Sh.free _ _ ‹_› | (constructor!; done)

/-- The R4 shape of every agent's stack, read with its carried tokens. -/
def ShInv (w : GraphInst) {k : ℕ} (c : Configuration w k) : Prop :=
  ∀ i m, Encodable.decode (α := Mem) (c.agents.state i) = some m →
    Sh (c.resources.carry i) m.stk

theorem own_shape (w : GraphInst) {k : ℕ} (s : ℕ) (v : LocalView w.D) (m : Mem)
    (hs : Encodable.decode (α := Mem) s = some m) (hS : Sh v.carried m.stk)
    (r0 r : Resources w k) (i : Fin k) (x : Fin w.n) (hcar : v.carried = r0.carry i)
    (hch : Chosen r0 r i x ((dobrevProtocol w).rule s v).operation) (m' : Mem)
    (hd : Encodable.decode (α := Mem) ((dobrevProtocol w).rule s v).state = some m') :
    Sh (r.carry i) m'.stk := by
  rcases TokensLivelockIniRank.rule_cases w s v with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · rw [h1, hs, Option.some.injEq] at hd
    subst hd
    rw [h2] at hch
    rw [show r = r0 from hch, ← hcar]
    exact hS
  · rw [h2] at hch
    rw [h1] at hd
    exact core_shape w.n (delta w) s (forget v) m hs hS m' hd _
      (by rw [show (forget v).carried = r0.carry i from hcar]
          exact TokensLivelockIniRank.carryOK_of_chosen hch)

theorem shInv_reachable (w : GraphInst) (b : Fin w.n) {k : ℕ} {c : Configuration w k}
    (h : Reachable b (dobrevProtocol w) c) : ShInv w c := by
  induction h with
  | initial =>
    intro i m hm
    have h0 : Encodable.decode (α := Mem) (Encodable.encode mem0) = some m := hm
    rw [Encodable.encodek, Option.some.injEq] at h0
    subst h0
    exact Sh.free _ _ (by simp [mem0])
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
        rw [TokensLivelockIniRank.chosen_carry_ne hch j hji]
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
        rw [TokensLivelockIniRank.chosen_carry_ne hch j hji]
        exact ih j m hm
    | death _ p tail _ _ _ =>
      intro j m hm
      have hm' : Encodable.decode (α := Mem) (c.agents.state j) = some m := by
        rw [← delivered_state c b i p]; exact hm
      show Sh (Function.update c.resources.carry i 0 j) m.stk
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self]
        exact sh_zero (ih j m hm')
      · rw [Function.update_of_ne hji]
        exact ih j m hm'

/-! ## The rank -/

/-- The R4 rank of agent `i`: `rk` of its decoded memory. -/
noncomputable def mu {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k) : ℕ :=
  match Encodable.decode (α := Mem) (c.agents.state i) with
  | some m => rk m
  | none => 0

theorem mu_of {w : GraphInst} {k : ℕ} {c : Configuration w k} {i : Fin k} {m : Mem}
    (h : Encodable.decode (α := Mem) (c.agents.state i) = some m) : mu c i = rk m := by
  unfold mu; rw [h]

theorem grab_of (s : List Fr) (P : Fr → Bool) (hP : ∀ f, P f = TokensLivelockIniRank.GrabF f)
    (h : s.any P = false) : s.any TokensLivelockIniRank.GrabF = false := by
  have e : P = TokensLivelockIniRank.GrabF := funext hP
  subst e
  exact h

theorem dobrev_r4_run_rank (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) :
    ∃ μ : Configuration w (delta w + 1) → Fin (delta w + 1) → ℕ,
      ∀ (c c' : Configuration w (delta w + 1)) (j i : Fin (delta w + 1)) (d : Bool),
        Reachable b (dobrevProtocol w) c → Step b (dobrevProtocol w) c c' j d →
        c'.resources.places = c.resources.places →
        (∃ m : Mem, Encodable.decode (α := Mem) (c.agents.state i) = some m ∧ Fr.r4fin ∈ m.stk) →
        (∃ m : Mem, Encodable.decode (α := Mem) (c'.agents.state i) = some m ∧ Fr.r4fin ∈ m.stk) →
        μ c' i ≤ μ c i ∧
        (j = i → ∀ p m, c'.agents.status i = .transit p →
          Encodable.decode (α := Mem) (c'.agents.state i) = some m →
          (m.stk.any fun | .grab0 | .grab1 | .grab2 | .grab3 => true | _ => false) = false →
          ¬ (Fr.exAfter ∈ m.stk ∨
            (m.stk.any fun
              | .exStart _ _ | .exBeta | .bGo _ _ | .bChk _ | .bBack => true
              | _ => false) = true) →
          μ c' i < μ c i) := by
  refine ⟨mu, ?_⟩
  intro c c' j i d hc hs hpl hpre hpost
  by_cases hji : j = i
  swap
  · have hst := TokensLivelockIniRank.step_other_state hs hji
    have he : mu c' i = mu c i := by unfold mu; rw [hst]
    exact ⟨le_of_eq he, fun h => absurd h hji⟩
  subst hji
  obtain ⟨m0, hm0, hin0⟩ := hpre
  obtain ⟨m2, hm2, hin2⟩ := hpost
  have hinv := TokensProtocolTraceSound.inv_reachable w b hb hc
  have hsh := shInv_reachable w b hc
  rw [mu_of hm0, mu_of hm2]
  cases hs with
  | delay _ _ hnt =>
    rw [hm0, Option.some.injEq] at hm2
    subst hm2
    exact ⟨le_refl _, fun _ p m h => absurd h (hnt p)⟩
  | death _ p tail _ _ hblack =>
    have hsd : (destroy c b j p).agents.status j = .dead := by
      simp [destroy, delivered, arriveStep, net, hblack]
    have hst : (destroy c b j p).agents.state j = c.agents.state j := by
      show (delivered c b j p).agents.state j = _
      rw [delivered_state]
    rw [hst, hm0, Option.some.injEq] at hm2
    subst hm2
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
    have hd := hm2
    rw [hst, Function.update_self] at hd
    obtain ⟨hle, hlt⟩ := own_rank w _ (localView c j) m0 hm0 (hsh j m0 hm0) hin0 hent hop m2 hd
      hin2
    refine ⟨hle, fun _ p m htr hm hgr _ => ?_⟩
    rw [hm2, Option.some.injEq] at hm
    subst hm
    rw [hstat, Function.update_self] at htr
    exact hlt _ p htr (grab_of _ _ (fun f => by cases f <;> rfl) hgr)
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
    have hd := hm2
    rw [hst, Function.update_self] at hd
    obtain ⟨hle, hlt⟩ := own_rank w _ (localView (delivered c b j p) j) m0 hm0d (hsh j m0 hm0)
      hin0 hent hop m2 hd hin2
    refine ⟨hle, fun _ q m htr hm hgr _ => ?_⟩
    rw [hm2, Option.some.injEq] at hm
    subst hm
    rw [hstat, Function.update_self] at htr
    exact hlt _ q htr (grab_of _ _ (fun f => by cases f <;> rfl) hgr)

end MobilityMatters.Survey.BlackHoleSearch.TokensLivelockR4Rank
