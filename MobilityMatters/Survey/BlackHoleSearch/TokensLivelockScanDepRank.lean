module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
public import MobilityMatters.Survey.BlackHoleSearch.TokensLivelockSusDepRank
public import MobilityMatters.Survey.BlackHoleSearch.TokensInterpreterHalts
public import MobilityMatters.Survey.BlackHoleSearch.TokensLivelockGrabSweep

@[expose] public section

/-!
# Dobrev et al. (2013), Lemma 14 (p. 43): a main-scan-departure rank on a frozen board

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013) 28–45 [Dobrev2013Tokens], Alg. 1
(p. 32), Alg. 2 Initialize (p. 33), Alg. 3 Explore (p. 34), rule R4 (p. 35), Lemma 14 (p. 43).
Piece of hub #3259 (`TokensLivelockDepScan.dobrev_scan_departures_stop`).

On one reachable event that changes no token place and keeps agent `i`'s map, a rank of `i` does
not increase, and it strictly decreases when the event is a departure of `i` (status `transit`
after it) whose new memory has no grab frame, no Initialize frame, no `r4fin`, no Suspend frame
and no Explore/Verify frame (a main-loop `home`/`route`/`scan` move).

Intended rank (a hint, not part of the statement). On a frozen board the view of `i` depends
only on its node, entry port and its own memory, so `i` follows one deterministic run. A main
scan (`mainLoop` → `home` → `scan 0 false false` → `route` → `scan x true false` → `home` → …)
makes a number of moves bounded by the trace length, the map length and the safe-tree route
lengths (`pathSteps`), and then either stops (`fin`), pushes `cs0 p false, exStart x p` (on a
frozen board `cs0` with the same view either puts, which changes the places, or waits for the
centre forever), or pushes `home, sus0` (Suspend category; `sus0` leaves only by its put). The
main loop is re-entered without a token change or a map change only through: `ini1` (once; it
pushes `mainLoop`), `exStart` with a pending `abort` (a `cs0` that waited on the centre before
the board froze), `exAfter` with `flag` and an unchanged `addQuasi`, and `r4fin` with
`map = resetMap map` (after which `dang1 = false` and `sr1 = true`, so `r4auto` never fires
again). So a rank such as `W * (number of such pending re-entries readable from i's memory and
view) + (remaining main-scan moves of the current run)`, with `W` above one full main scan, is
expected to work. Tools: `MemReach` (`TokensLivelockCentreMemReach`,
`TokensLivelockCentreReach.reachable_memReach`), the rank pattern of `TokensLivelockSuspendRank`
(`mu_compute`, `step_other_state`, `own_rank`), `guard_fires_keeps_state`, and the sibling ranks
`TokensLivelockIniRank`, `TokensLivelockSusDepRank` (same statement shape).

| Source | Lean name | Status |
|---|---|---|
| Lemma 14 (p. 43), Alg. 1 (p. 32): main-scan-departure rank on a frozen board | `dobrev_scan_dep_rank` | PROVED |
| Alg. 1–5 (pp. 32–36): per-frame cost of one control step (`cs`, `CG`) | `cg_all` | PROVED |
| Alg. 1 (p. 32), rule R4 (p. 35): frame rank `rk` = pending-R4 weight + stack cost | `fg_step`, `exec_fg` | PROVED |
| Alg. 2 Initialize (p. 33): `ini1` pays the R4 weight `wt` on entering the main loop | `fg_ini1` | PROVED |
| rule R4 (p. 35): automatic trigger `r4auto` does not raise the rank | `r4_rank` | PROVED |
| Alg. 1 (p. 32): after a map change the next atomic step changes no map | `pc_change`, `pc_exec` | PROVED |
| Alg. 3 (p. 34): `abort` is never pending between steps (reachable) | `ab_reach` | PROVED |
| Alg. 5 (p. 36): empty hand in Grab-Token and Suspend (reachable) | `hc_reach` | PROVED |
| one own step of the core rule, frozen board, kept map | `own_rank`, `own_step` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLivelockScanDepRank
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- Verify loops still possible (Alg. 4 l. 20–27): `pos`, `neg` below `K`. -/
def qv (K pos neg : ℕ) : ℕ := if pos < K ∧ neg < K then (K - pos) + (K - neg) - 1 else 0

/-- The cost of a stack. -/
def cs (K : ℕ) (u : NView) (ab fl : Bool) (t : ℕ) (mp : List NodeRec) (n pos neg : ℕ) :
    List Fr → ℕ
  | [.mainLoop] => t + TokensLivelockSusDepRank.sSum mp 0
  | [.home, .scan x false false, .mainLoop] => t + TokensLivelockSusDepRank.sSum mp x
  | [.scan x false false, .mainLoop] => t + TokensLivelockSusDepRank.sSum mp x
  | [.route ps, .scan x true false, .mainLoop] => 2 * ps.length + t + 1 + TokensLivelockSusDepRank.sSum mp (x + 1)
  | [.scan x true false, .mainLoop] => t + 1 + TokensLivelockSusDepRank.sSum mp (x + 1)
  | [.cs0 p _, .exStart _ _, .mainLoop] =>
      if tok u none = 0 ∧ 0 < tok u (some p) then t + TokensLivelockSusDepRank.sSum mp 0 else 0
  | [.exStart _ _, .mainLoop] => if ab then t + TokensLivelockSusDepRank.sSum mp 0 else 0
  | [.exAfter, .mainLoop] => if fl then t + TokensLivelockSusDepRank.sSum mp 0 else 0
  | [.sus5, .mainLoop] => if tok u none = 0 then t + TokensLivelockSusDepRank.sSum mp 0 else 0
  | [.route ps, .vLoop, .exAfter, .mainLoop] =>
      2 * ps.length + t + 2 * n + 3 + (TokensLivelockSusDepRank.sSum mp 0 + 3) + (2 * n + 3) * (qv K pos neg - 1)
  | [.vLoop, .exAfter, .mainLoop] =>
      t + 2 * n + 3 + (TokensLivelockSusDepRank.sSum mp 0 + 3) + (2 * n + 3) * (qv K pos neg - 1)
  | [.home, .route ps, .vOther, .home, .vH13, .exAfter, .mainLoop] =>
      t + 2 * ps.length + 2 * n + 1 + (TokensLivelockSusDepRank.sSum mp 0 + 3) + (2 * n + 3) * (qv K pos neg - 1)
  | [.route ps, .vOther, .home, .vH13, .exAfter, .mainLoop] =>
      2 * ps.length + t + 2 * n + 1 + (TokensLivelockSusDepRank.sSum mp 0 + 3) + (2 * n + 3) * (qv K pos neg - 1)
  | [.vOther, .home, .vH13, .exAfter, .mainLoop] =>
      t + 2 * n + 1 + (TokensLivelockSusDepRank.sSum mp 0 + 3) + (2 * n + 3) * (qv K pos neg - 1)
  | [.home, .vH13, .exAfter, .mainLoop] =>
      t + 2 * n + 1 + (TokensLivelockSusDepRank.sSum mp 0 + 3) + (2 * n + 3) * (qv K pos neg - 1)
  | [.vH13, .exAfter, .mainLoop] =>
      t + 2 * n + 1 + (TokensLivelockSusDepRank.sSum mp 0 + 3) + (2 * n + 3) * (qv K pos neg - 1)
  | [.vFwd j, .exAfter, .mainLoop] =>
      t + (n - j) + n + (TokensLivelockSusDepRank.sSum mp 0 + 3) + (2 * n + 3) * (qv K pos neg - 1)
  | [.vBack j, .exAfter, .mainLoop] => t + j + (TokensLivelockSusDepRank.sSum mp 0 + 3) + (2 * n + 3) * qv K pos neg
  | [.r4fin] => t + TokensLivelockSusDepRank.sSum mp 0
  | [.r4go _, .r4fin] => t + TokensLivelockSusDepRank.sSum mp 0 + 3
  | [.home, .route ps, .r4take, .home, .r4grab _, .r4fin] => t + 2 * ps.length + TokensLivelockSusDepRank.sSum mp 0 + 1
  | [.route ps, .r4take, .home, .r4grab _, .r4fin] => 2 * ps.length + t + TokensLivelockSusDepRank.sSum mp 0 + 1
  | [.r4take, .home, .r4grab _, .r4fin] => t + TokensLivelockSusDepRank.sSum mp 0 + 1
  | [.home, .r4grab _, .r4fin] => t + TokensLivelockSusDepRank.sSum mp 0 + 1
  | [.r4grab _, .r4fin] => t + TokensLivelockSusDepRank.sSum mp 0 + 1
  | [.r4wake _, .r4fin] => t + TokensLivelockSusDepRank.sSum mp 0 + 1
  | [.home, .wk0, .r4fin] => t + TokensLivelockSusDepRank.sSum mp 0 + 1
  | [.wk0, .r4fin] => t + TokensLivelockSusDepRank.sSum mp 0 + 1
  | [.wk1, .r4fin] => t + TokensLivelockSusDepRank.sSum mp 0
  | [.ini1 _] => if ab then 0 else t + 2 * TokensLivelockSusDepRank.sSum mp 0 + 5
  | [.cs3 _, .ini1 _] => t + 2 * TokensLivelockSusDepRank.sSum mp 0 + 6
  | [.route ps, .cs3 _, .ini1 _] => 2 * ps.length + t + 2 * TokensLivelockSusDepRank.sSum mp 0 + 6
  | [.home, .route ps, .cs3 _, .ini1 _] => t + 2 * ps.length + 2 * TokensLivelockSusDepRank.sSum mp 0 + 6
  | [.wk1, .home, .route ps, .cs3 _, .ini1 _] => t + 2 * ps.length + 2 * TokensLivelockSusDepRank.sSum mp 0 + 6
  | [.wk0, .home, .route ps, .cs3 _, .ini1 _] => t + 2 * ps.length + 2 * TokensLivelockSusDepRank.sSum mp 0 + 7
  | [.home, .wk0, .home, .route ps, .cs3 _, .ini1 _] => t + 2 * ps.length + 2 * TokensLivelockSusDepRank.sSum mp 0 + 7
  | [.cs0 x _, .ini1 _] => if 2 ≤ x then 3 * t + 2 * TokensLivelockSusDepRank.sSum mp 0 + 13 else 0
  | [.cs2 _ _, .ini1 _] => 3 * t + 2 * TokensLivelockSusDepRank.sSum mp 0 + 7
  | [.cs1 _ _, .ini1 _] => 3 * t + 2 * TokensLivelockSusDepRank.sSum mp 0 + 10
  | _ => 0

/-- A pending automatic R4 trigger (p. 35): `Sr1` seen marked, not yet known safe, outside R4
and Initialize. -/
def pv (m : Mem) : ℕ :=
  if m.dang1 = true ∧ m.sr1 = false ∧ Fr.r4fin ∉ m.stk ∧
    m.stk.any TokensLivelockIniRank.IniF = false then 1 else 0

/-- Weight of a pending R4 trigger. -/
def wt (mp : List NodeRec) : ℕ := TokensLivelockSusDepRank.sSum mp 0 + 3

/-- The frame-level rank. -/
def rk (K : ℕ) (u : NView) (m : Mem) : ℕ :=
  wt m.map * pv m + cs K u m.abort m.flag m.trace.length m.map m.ex.beta.length m.ex.pos m.ex.neg m.stk

/-- The stored memory after its pending arrival (trace length only). -/
def mR (m : Mem) : Mem := arrive ⟨0, some 0, fun _ => 0, 0⟩ m

/-- Whether the head of a stack is a frame that reads the abort flag: `ini1 _`, `exStart _ _` or `bChk _`. It is `false` for every other head, including the empty stack. `AbI` uses it to require that a set abort flag only occurs directly above one of these frames. -/
def abHead : List Fr → Bool
  | .ini1 _ :: _ => true
  | .exStart _ _ :: _ => true
  | .bChk _ :: _ => true
  | _ => false

/-- The abort flag is set only right above the frame that reads it. -/
def AbI (m : Mem) : Prop := m.abort = true → abHead m.stk = true

/-- Whether a frame belongs to Grab-Token (`grab0`–`grab3`) or to the body of Suspend (`sus1`–`sus4`); `sus0` and `sus5` are excluded. `Hc` uses `stk.any GS` to require an empty hand (`c = 0`) while the stack contains such a frame. -/
def GS : Fr → Bool
  | .grab0 | .grab1 | .grab2 | .grab3 | .sus1 | .sus2 | .sus3 | .sus4 => true
  | _ => false

/-- Empty hand inside Grab-Token and after the put of Suspend. -/
def Hc (c : ℕ) (stk : List Fr) : Prop := stk.any GS = true → c = 0

/-- The stack shapes just after a map change, relative to the view `u`. The listed `mainLoop`/`home`/`route`/`scan`/`sus0` shapes hold unconditionally; the two shapes headed by `cs0` hold exactly when `tok u (some p) = 0`, i.e. there is no token on that port in `u`. Every other stack shape is rejected. `PC` pairs this with `abort = false`. -/
def PCs (u : NView) : List Fr → Prop
  | [.mainLoop] => True
  | [.home, .scan _ false false, .mainLoop] => True
  | [.scan _ _ false, .mainLoop] => True
  | [.route _, .scan _ true false, .mainLoop] => True
  | [.cs0 p _, .exStart _ _, .mainLoop] => tok u (some p) = 0
  | [.home, .sus0, .mainLoop] => True
  | [.sus0, .mainLoop] => True
  | [.cs0 x _, .ini1 _] => tok u (some x) = 0
  | _ => False

/-- Memories right after a map change: the next atomic step changes no map. -/
def PC (u : NView) (m : Mem) : Prop := m.abort = false ∧ PCs u m.stk

/-- Whether a frame is a Grab-Token frame (`grab0`–`grab3`). `DepQ` requires `stk.any isG = false`, so a main-loop departure stack contains no Grab-Token frame. -/
def isG : Fr → Bool
  | .grab0 | .grab1 | .grab2 | .grab3 => true
  | _ => false
/-- Whether a frame is an Initialize frame (`ini0` or `ini1 _`). `DepQ` requires `stk.any isI = false`, so a main-loop departure stack contains no Initialize frame. -/
def isI : Fr → Bool
  | .ini0 | .ini1 _ => true
  | _ => false
/-- Whether a frame is a Suspend frame (`sus0`–`sus5`). `DepQ` requires `stk.any isS = false`, so a main-loop departure stack contains no Suspend frame. -/
def isS : Fr → Bool
  | .sus0 | .sus1 | .sus2 | .sus3 | .sus4 | .sus5 => true
  | _ => false
/-- Whether a frame is an Explore or β-traversal frame: `exStart _ _`, `exBeta`, `bGo _ _`, `bChk _` or `bBack`. `exAfter` is deliberately not included here; `DepQ` excludes it separately. `DepQ` requires `stk.any isE = false`. -/
def isE : Fr → Bool
  | .exStart _ _ | .exBeta | .bGo _ _ | .bChk _ | .bBack => true
  | _ => false

/-- A main-loop departure (the stub's condition). -/
def DepQ (s : List Fr) : Prop :=
  s.any isG = false ∧ s.any isI = false ∧ Fr.r4fin ∉ s ∧ s.any isS = false ∧
    ¬ (Fr.exAfter ∈ s ∨ s.any isE = true)

/-- The full rank goal for one interpreter result, with bound parameter `K`, view `u`, frozen map `M` and rank bound `r0`. For a control result `.ctl m'`, an unchanged map requires `rk K u m' ≤ r0` and a changed map requires the post-change shape `PC u m'`. For an action result `.act o a _ m'`, under `NoOp2 o` and an unchanged map, `rk K u m' ≤ r0`, and after a `go p` departure the pending-arrival memory `mR { m' with pending := some p }` also satisfies `rk ≤ r0`, strictly `< r0` when `DepQ m'.stk` (a main-loop departure). A finished result `.fin _ _` imposes no condition. -/
def FG (K : ℕ) (u : NView) (M : List NodeRec) (r0 : ℕ) : Res → Prop
  | .ctl m' => (m'.map = M → rk K u m' ≤ r0) ∧ (m'.map ≠ M → PC u m')
  | .act o a _ m' => TokensLivelockIniRank.NoOp2 o → m'.map = M →
      rk K u m' ≤ r0 ∧ ∀ p, a = .go p → ∀ u' : NView,
        rk K u' (mR { m' with pending := some p }) ≤ r0 ∧
        (DepQ m'.stk → rk K u' (mR { m' with pending := some p }) < r0)
  | .fin _ _ => True



/-- The stack cost `cs` of `m` at an explicitly supplied trace length `t`: `cs K u m.abort m.flag t m.map m.ex.beta.length m.ex.pos m.ex.neg m.stk`. Unlike `rk`, which uses `m.trace.length`, this abbreviation takes `t` as a parameter so a bound can be stated before the trace length is fixed. -/
abbrev csm (K : ℕ) (u : NView) (m : Mem) (t : ℕ) : ℕ :=
  cs K u m.abort m.flag t m.map m.ex.beta.length m.ex.pos m.ex.neg m.stk

/-- The counterpart of `FG` for the cheaper rank `csm K u m' m'.trace.length` (the frame cost at the current trace length), with bound `c0`. For `.ctl m'`, an unchanged map requires `csm ≤ c0`. For `.act o a _ m'`, under `NoOp2 o` and an unchanged map, `csm K u m' m'.trace.length ≤ c0`; after a `go p` departure, for every `t' ≤ m'.trace.length + 1` that matches the last trace entry (`m'.trace = s :: tl`, `p = s.2`, `t' = tl.length`), `csm K u' m' t' ≤ c0`, strictly `< c0` when `DepQ m'.stk`. A finished result imposes no condition. -/
def CG (K : ℕ) (u : NView) (M : List NodeRec) (c0 : ℕ) : Res → Prop
  | .ctl m' => m'.map = M → csm K u m' m'.trace.length ≤ c0
  | .act o a _ m' => TokensLivelockIniRank.NoOp2 o → m'.map = M →
      csm K u m' m'.trace.length ≤ c0 ∧
      ∀ p, a = .go p → ∀ (u' : NView) (t' : ℕ), t' ≤ m'.trace.length + 1 →
        (∀ s tl, m'.trace = s :: tl → p = s.2 → t' = tl.length) →
        csm K u' m' t' ≤ c0 ∧ (DepQ m'.stk → csm K u' m' t' < c0)
  | .fin _ _ => True

/-- When the action output is `some (bb, q)` and is not a `NoOp2` output, the `CG` condition for `.act (some (bb, q)) a wf m'` holds vacuously: its only nontrivial hypothesis is `NoOp2 (some (bb, q))`, which contradicts `h`. The parameters `bb`, `q`, `a`, `wf` and `m'` are otherwise arbitrary. -/
theorem cg_op {K : ℕ} {u : NView} {M : List NodeRec} {c0 : ℕ} {bb : Bool} {q : Option ℕ}
    {a : GAct} {wf : List (Option ℕ)} {m' : Mem}
    (h : ¬ TokensLivelockIniRank.NoOp2 (some (bb, q))) : CG K u M c0 (.act (some (bb, q)) a wf m') :=
  fun h' => absurd h' h

/-- `TokensLivelockIniRank.NoOp2 (some (bb, none))` is `False` by definition (the second component being `none` is the excluded case), so its negation holds for every `bb`. -/
theorem noop_none (bb : Bool) : ¬ TokensLivelockIniRank.NoOp2 (some (bb, none)) := fun h => h

/-- Appending a new node changes the memory's map: `addNode` appends one `NodeRec` (and rewrites a port entry), so `(addNode m).map` is strictly longer than `m.map` and therefore cannot equal `m.map`. -/
theorem addNode_map_ne (m : Mem) : (addNode m).map ≠ m.map := by
  intro h
  have := congrArg List.length h
  simp [addNode, setPort] at this

/-- Incrementing the first Verify counter `pos` does not raise the scaled Verify-loop budget `qv`: for every `L`, `K`, `pos` and `neg`, `L * qv K (pos + 1) neg ≤ L * (qv K pos neg - 1)`. When `pos + 1 < K` and `neg < K`, `qv` drops by exactly one; otherwise `qv K (pos + 1) neg` is `0`, so the inequality holds trivially. -/
theorem vf_pos (L K pos neg : ℕ) : L * qv K (pos + 1) neg ≤ L * (qv K pos neg - 1) := by
  apply Nat.mul_le_mul_left
  unfold qv
  split_ifs <;> omega

/-- Incrementing the second Verify counter `neg` does not raise the scaled Verify-loop budget `qv`: for every `L`, `K`, `pos` and `neg`, `L * qv K pos (neg + 1) ≤ L * (qv K pos neg - 1)`. When `pos < K` and `neg + 1 < K`, `qv` drops by exactly one; otherwise `qv K pos (neg + 1)` is `0`, so the inequality holds trivially. -/
theorem vf_neg (L K pos neg : ℕ) : L * qv K pos (neg + 1) ≤ L * (qv K pos neg - 1) := by
  apply Nat.mul_le_mul_left
  unfold qv
  split_ifs <;> omega

/-- When both Verify counters are below `K` (`pos < K` and `neg < K`), the budget `qv K pos neg` is at least `1`, so one loop iteration costs at most `L` without exceeding the budget: `L * (qv K pos neg - 1) + L ≤ L * qv K pos neg` (in fact equality holds). -/
theorem vb_loop (L : ℕ) {K pos neg : ℕ} (h1 : pos < K) (h2 : neg < K) :
    L * (qv K pos neg - 1) + L ≤ L * qv K pos neg := by
  have hq : 1 ≤ qv K pos neg := by
    unfold qv
    split_ifs with h
    · omega
    · exact absurd ⟨h1, h2⟩ h
  obtain ⟨k, hk⟩ : ∃ k, qv K pos neg = k + 1 := ⟨qv K pos neg - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel, Nat.mul_succ]

set_option linter.unusedTactic false in
set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
set_option maxHeartbeats 40000000 in
/-- One core step `step1 N Δ u m fr` from the stack `fr :: m.stk` does not raise the frame-cost bound `CG`: assuming the stack shape `TokensInterpreterHalts.Good (fr :: m.stk)`, the abort discipline `AbI { m with stk := fr :: m.stk }` and the hand discipline `Hc u.carried (fr :: m.stk)`, the result satisfies `CG (Kb N Δ) u m.map` with bound `csm (Kb N Δ) u { m with stk := fr :: m.stk } m.trace.length`, i.e. the cost of the pre-step stack at its current trace length. The conclusion is the `CG` statement for control, action and finished results, including the strict decrease after a `DepQ` departure. -/
theorem cg_all (N Δ : ℕ) (u : NView) (m : Mem) (fr : Fr)
    (hG : TokensInterpreterHalts.Good (fr :: m.stk)) (hA : AbI { m with stk := fr :: m.stk })
    (hc : Hc u.carried (fr :: m.stk)) :
    CG (Kb N Δ) u m.map (csm (Kb N Δ) u { m with stk := fr :: m.stk } m.trace.length)
      (step1 N Δ u m fr) := by
  obtain ⟨map, trace, pending, sr1, sr2, dang1, flag, abort, ex, stk⟩ := m
  simp only [AbI, Hc] at hA hc
  cases fr
  case scan x here prog =>
    cases here <;> cases prog <;>
      simp only [TokensInterpreterHalts.Good, TokensInterpreterHalts.Ctx, TokensInterpreterHalts.HomeCtx, TokensInterpreterHalts.RouteCtx, TokensInterpreterHalts.IsC, TokensInterpreterHalts.IsW, TokensInterpreterHalts.IsT, TokensInterpreterHalts.IsX] at hG <;>
      (try casesm* _ ∨ _, _ ∧ _, Exists _) <;> subst_vars <;>
      simp only [step1, push, List.cons_append, List.nil_append] <;>
      (repeat' split) <;>
      simp only [CG, csm, cs, TokensLivelockIniRank.NoOp2, List.length_cons, List.length_nil] <;>
      (try simp only [GS, abHead, List.any_cons, List.any_nil, Bool.or_false, Bool.or_true,
        Bool.false_or, Bool.true_or, Bool.false_eq_true, imp_false, forall_const, true_implies,
        Bool.not_eq_true] at hA hc) <;>
      intros <;> (repeat' (first | (intro _) | (apply And.intro))) <;>
      (try contradiction) <;> (try omega) <;> (try (simp_all [DepQ, isG, isI, isS, isE]; done)) <;>
      (try (simp_all [addNode_map_ne]; done)) <;>
      (try (simp only [List.length_map, List.length_reverse] at *; omega)) <;>
      (try (split <;> simp_all <;> omega)) <;> (try (split_ifs at * <;> omega)) <;>
      (try (exfalso; exact addNode_map_ne _ ‹_›)) <;>
      (try (have := vf_pos (2 * ex.beta.length + 3) (Kb N Δ) ex.pos ex.neg; omega)) <;>
      (try (have := vf_neg (2 * ex.beta.length + 3) (Kb N Δ) ex.pos ex.neg; omega)) <;>
      (try (have := @vb_loop (2 * ex.beta.length + 3) (Kb N Δ) ex.pos ex.neg (by omega) (by omega); omega)) <;>
      (try (rw [List.length_map, TokensLivelockSusDepRank.sSum_lt map x (by omega)]; unfold TokensLivelockSusDepRank.plen; omega)) <;>
      (try (simp only [addQuasi] at *; simp_all))

  all_goals
      simp only [TokensInterpreterHalts.Good, TokensInterpreterHalts.Ctx, TokensInterpreterHalts.HomeCtx, TokensInterpreterHalts.RouteCtx, TokensInterpreterHalts.IsC, TokensInterpreterHalts.IsW, TokensInterpreterHalts.IsT, TokensInterpreterHalts.IsX] at hG <;>
      (try casesm* _ ∨ _, _ ∧ _, Exists _) <;> subst_vars <;>
      simp only [step1, push, List.cons_append, List.nil_append] <;>
      (repeat' split) <;>
      simp only [CG, csm, cs, TokensLivelockIniRank.NoOp2, List.length_cons, List.length_nil] <;>
      (try simp only [GS, abHead, List.any_cons, List.any_nil, Bool.or_false, Bool.or_true,
        Bool.false_or, Bool.true_or, Bool.false_eq_true, imp_false, forall_const, true_implies,
        Bool.not_eq_true] at hA hc) <;>
      intros <;> (repeat' (first | (intro _) | (apply And.intro))) <;>
      (try contradiction) <;> (try omega) <;> (try (simp_all [DepQ, isG, isI, isS, isE]; done)) <;>
      (try (simp_all [addNode_map_ne]; done)) <;>
      (try (simp only [List.length_map, List.length_reverse] at *; omega)) <;>
      (try (split <;> simp_all <;> omega)) <;> (try (split_ifs at * <;> omega)) <;>
      (try (exfalso; exact addNode_map_ne _ ‹_›)) <;>
      (try (have := vf_pos (2 * ex.beta.length + 3) (Kb N Δ) ex.pos ex.neg; omega)) <;>
      (try (have := vf_neg (2 * ex.beta.length + 3) (Kb N Δ) ex.pos ex.neg; omega)) <;>
      (try (have := @vb_loop (2 * ex.beta.length + 3) (Kb N Δ) ex.pos ex.neg (by omega) (by omega); omega)) <;>
      (try (rw [List.length_map, TokensLivelockSusDepRank.sSum_lt map x (by omega)]; unfold TokensLivelockSusDepRank.plen; omega)) <;>
      (try (simp only [addQuasi] at *; simp_all))

set_option maxHeartbeats 4000000 in
/-- One core step does not create a pending R4 trigger: if `fr` is not an `ini1 y` frame, then `pv` of the result memory `TokensInterpreterHalts.resMem (step1 N Δ u m fr)` is at most `pv { m with stk := fr :: m.stk }`. Here `pv` is `1` exactly when a pending automatic R4 trigger is visible (`dang1 = true`, `sr1 = false`, no `r4fin` on the stack and no Initialize frame) and `0` otherwise; the `ini1` case is excluded from this step. -/
theorem pv_le (N Δ : ℕ) (u : NView) (m : Mem) (fr : Fr) (hfr : ∀ y, fr ≠ .ini1 y) :
    pv (TokensInterpreterHalts.resMem (step1 N Δ u m fr)) ≤ pv { m with stk := fr :: m.stk } := by
  obtain ⟨map, trace, pending, sr1, sr2, dang1, flag, abort, ex, stk⟩ := m
  cases fr <;> simp only [step1, push, List.cons_append, List.nil_append] <;> (repeat' split) <;>
    simp only [TokensInterpreterHalts.resMem, pv, addNode, addQuasi] <;>
    (try (exfalso; exact hfr _ rfl)) <;>
    (split_ifs <;> simp_all [TokensLivelockIniRank.IniF])

/-- The rank `rk K u` after the pending arrival `mR x` is the rank of `x` with the trace length replaced by `TokensLivelockIniRank.tlE x`: `rk K u (mR x) = wt x.map * pv x + csm K u x (TokensLivelockIniRank.tlE x)`. The pending arrival preserves the map, the pending-R4 indicator `pv` and the stack inputs to `cs`; only the trace length changes, to `tlE x`. -/
theorem rk_mR (K : ℕ) (u : NView) (x : Mem) :
    rk K u (mR x) = wt x.map * pv x + csm K u x (TokensLivelockIniRank.tlE x) := by
  obtain ⟨map, trace, pending, sr1, sr2, dang1, flag, abort, ex, stk⟩ := x
  cases pending <;> rfl

/-- Combine a frame-cost bound with a pending-R4 bound into the full rank bound `FG`: if `r` satisfies `CG K u M c0` and `pv` of its result memory is at most `p0`, then `r` satisfies `FG K u M (wt M * p0 + c0)`. For a control result whose map changed from `M`, the additional hypothesis `hpc` supplies the required post-change shape `PC u m'`; action and finished results need no such hypothesis. -/
theorem fg_of {K : ℕ} {u : NView} {M : List NodeRec} {c0 p0 : ℕ} {r : Res}
    (hcg : CG K u M c0 r) (hpv : pv (TokensInterpreterHalts.resMem r) ≤ p0)
    (hpc : ∀ m', r = .ctl m' → m'.map ≠ M → PC u m') : FG K u M (wt M * p0 + c0) r := by
  cases r with
  | ctl m' =>
    refine ⟨fun hM => ?_, fun hM => hpc m' rfl hM⟩
    have h1 := hcg hM
    simp only [csm] at h1
    simp only [TokensInterpreterHalts.resMem] at hpv
    have hw := Nat.mul_le_mul_left (wt M) hpv
    unfold rk; rw [hM] at h1 ⊢; omega
  | act o a wf m' =>
    intro hn hM
    obtain ⟨h1, h2⟩ := hcg hn hM
    simp only [csm] at h1
    simp only [TokensInterpreterHalts.resMem] at hpv
    have hw := Nat.mul_le_mul_left (wt M) hpv
    refine ⟨by unfold rk; rw [hM] at h1 ⊢; omega, fun p hp u' => ?_⟩
    have ht := TokensLivelockIniRank.tlE_go_le m' p
    have hh : ∀ s tl, m'.trace = s :: tl → p = s.2 →
        TokensLivelockIniRank.tlE { m' with pending := some p } = tl.length := by
      intro s tl hs hp2; subst hp2; exact TokensLivelockIniRank.tlE_go_home m' s tl hs
    obtain ⟨h3, h4⟩ := h2 p hp u' _ ht hh
    rw [rk_mR]
    have e1 : ({ m' with pending := some p } : Mem).map = M := hM
    have e2 : pv { m' with pending := some p } = pv m' := rfl
    have e3 : csm K u' { m' with pending := some p }
        (TokensLivelockIniRank.tlE { m' with pending := some p }) =
        csm K u' m' (TokensLivelockIniRank.tlE { m' with pending := some p }) := rfl
    rw [e2, e3, e1]
    simp only [csm, hM] at h1 h3 h4 ⊢
    exact ⟨by omega, fun hq => by have := h4 hq; omega⟩
  | fin g m' => trivial

/-- The rank goal `FG K u M r0 r` is monotone in its bound: if `r0 ≤ r1` and `r` satisfies `FG K u M r0`, then `r` satisfies `FG K u M r1`. Non-strict bounds weaken directly, and a strict bound for a `DepQ` departure stays strict through `r0 ≤ r1`; finished results impose no condition. -/
theorem fg_mono {K : ℕ} {u : NView} {M : List NodeRec} {r0 r1 : ℕ} {r : Res}
    (h : FG K u M r0 r) (hle : r0 ≤ r1) : FG K u M r1 r := by
  cases r with
  | ctl m' => exact ⟨fun hM => (h.1 hM).trans hle, h.2⟩
  | act o a wf m' =>
    intro hn hM
    obtain ⟨h1, h2⟩ := h hn hM
    exact ⟨h1.trans hle, fun p hp u' =>
      ⟨(h2 p hp u').1.trans hle, fun hq => lt_of_lt_of_le ((h2 p hp u').2 hq) hle⟩⟩
  | fin g m' => trivial

set_option linter.unusedTactic false in
set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
/-- A control step that changes the map leaves a post-map-change memory: if `step1 N Δ u m fr = .ctl m'` and `m'.map ≠ m.map`, under the stack shape `TokensInterpreterHalts.Good (fr :: m.stk)` and abort discipline `AbI { m with stk := fr :: m.stk }`, then `PC u m'` holds, i.e. `m'.abort = false` and `m'.stk` is one of the shapes listed by `PCs u`. -/
theorem pc_change (N Δ : ℕ) (u : NView) (m : Mem) (fr : Fr) (hG : TokensInterpreterHalts.Good (fr :: m.stk))
    (hA : AbI { m with stk := fr :: m.stk }) (m' : Mem) (h : step1 N Δ u m fr = .ctl m')
    (hM : m'.map ≠ m.map) : PC u m' := by
  obtain ⟨map, trace, pending, sr1, sr2, dang1, flag, abort, ex, stk⟩ := m
  simp only [AbI] at hA
  cases fr <;> simp only [TokensInterpreterHalts.Good, TokensInterpreterHalts.Ctx, TokensInterpreterHalts.HomeCtx, TokensInterpreterHalts.RouteCtx, TokensInterpreterHalts.IsC, TokensInterpreterHalts.IsW, TokensInterpreterHalts.IsT, TokensInterpreterHalts.IsX] at hG <;>
    (try casesm* _ ∨ _, _ ∧ _, Exists _) <;> subst_vars <;>
    simp only [step1, push, List.cons_append, List.nil_append] at h <;>
    (repeat' split at h) <;> simp only [Res.ctl.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [abHead, Bool.false_eq_true, imp_false, Bool.not_eq_true] at hA <;>
    simp_all [PC, PCs, addNode, addQuasi] <;>
    (first | (split_ifs <;> omega) | (apply ‹0 < tok u (some 0) → _›; omega))

/-- Unpack the post-map-change stack predicate `PCs u s` into its explicit cases: `s` is one of the `mainLoop`/`home`/`route`/`scan`/`sus0` shapes, or a `cs0`/`exStart`/`mainLoop` shape or a `cs0`/`ini1` shape, in the latter two cases with `tok u (some p) = 0` (no token on that port in the view `u`). The existential packaging records the frame arguments of each shape. -/
theorem pcs_cases (u : NView) (s : List Fr) (h : PCs u s) :
    s = [.mainLoop] ∨ (∃ x, s = [.home, .scan x false false, .mainLoop]) ∨
    (∃ x b, s = [.scan x b false, .mainLoop]) ∨
    (∃ ps x, s = [.route ps, .scan x true false, .mainLoop]) ∨
    (∃ p a b c, s = [.cs0 p a, .exStart b c, .mainLoop] ∧ tok u (some p) = 0) ∨
    s = [.home, .sus0, .mainLoop] ∨ s = [.sus0, .mainLoop] ∨
    (∃ x a y, s = [.cs0 x a, .ini1 y] ∧ tok u (some x) = 0) := by
  unfold PCs at h
  split at h <;> simp_all

set_option linter.unusedTactic false in
set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
set_option maxHeartbeats 4000000 in
/-- From a post-map-change memory the next atomic step changes no map and preserves the post-change shape: if `PC u { m with stk := fr :: m.stk }` (so the abort flag is `false` and the stack is a `PCs u` shape), then the result memory of `step1 N Δ u m fr` has map `m.map`, and any control result `.ctl m'` of that step again satisfies `PC u m'`. -/
theorem pc_step (N Δ : ℕ) (u : NView) (m : Mem) (fr : Fr)
    (hP : PC u { m with stk := fr :: m.stk }) :
    (TokensInterpreterHalts.resMem (step1 N Δ u m fr)).map = m.map ∧ ∀ m', step1 N Δ u m fr = .ctl m' → PC u m' := by
  obtain ⟨map, trace, pending, sr1, sr2, dang1, flag, abort, ex, stk⟩ := m
  obtain ⟨hab, hP⟩ := hP
  simp only at hab hP
  subst hab
  rcases pcs_cases u _ hP with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h, ht⟩ | h | h |
      ⟨_, _, _, h, ht⟩ <;>
    simp only [List.cons.injEq, and_true] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp only [step1, push, List.cons_append, List.nil_append] <;> (repeat' split) <;>
    simp_all [TokensInterpreterHalts.resMem, PC, PCs] <;>
    (try (have := List.find?_some ‹_›; simp_all))

/-- The abort invariant after one interpreter result: for a control result `.ctl m'` it requires `AbI m'` (a set abort flag only sits directly above a frame that reads it, `ini1 _`, `exStart _ _` or `bChk _`); for an action or finished result it requires the resulting memory's abort flag to be `false`. -/
def AR : Res → Prop
  | .ctl m' => AbI m'
  | .act _ _ _ m' => m'.abort = false
  | .fin _ m' => m'.abort = false

set_option maxHeartbeats 4000000 in
/-- One core step preserves the abort discipline in the form `AR`: from `fr :: m.stk` with the stack shape `TokensInterpreterHalts.Good (fr :: m.stk)` and `AbI { m with stk := fr :: m.stk }`, the result `step1 N Δ u m fr` is a control result `.ctl m'` satisfying `AbI m'`, or an action/finished result whose memory has `abort = false`. Thus a set abort flag after a control step still sits directly above a frame that reads it (`ini1 _`, `exStart _ _` or `bChk _`), while atomic/finished outcomes clear it. -/
theorem ab_step (N Δ : ℕ) (u : NView) (m : Mem) (fr : Fr) (hG : TokensInterpreterHalts.Good (fr :: m.stk))
    (hA : AbI { m with stk := fr :: m.stk }) : AR (step1 N Δ u m fr) := by
  obtain ⟨map, trace, pending, sr1, sr2, dang1, flag, abort, ex, stk⟩ := m
  simp only [AbI] at hA
  cases fr <;> simp only [TokensInterpreterHalts.Good, TokensInterpreterHalts.Ctx, TokensInterpreterHalts.HomeCtx, TokensInterpreterHalts.RouteCtx, TokensInterpreterHalts.IsC, TokensInterpreterHalts.IsW, TokensInterpreterHalts.IsT, TokensInterpreterHalts.IsX] at hG <;>
    (try casesm* _ ∨ _, _ ∧ _, Exists _) <;> subst_vars <;>
    simp only [step1, push, List.cons_append, List.nil_append] <;> (repeat' split) <;>
    simp_all [AR, AbI, abHead, addNode, addQuasi]

set_option maxHeartbeats 4000000 in
/-- A control step preserves the empty-hand discipline `Hc` at the carried count `u.carried`: if `fr :: m.stk` has shape `TokensInterpreterHalts.Good (fr :: m.stk)` and satisfies `Hc u.carried (fr :: m.stk)`, and `step1 N Δ u m fr = .ctl m'`, then `Hc u.carried m'.stk` holds, i.e. whenever the new stack contains a Grab-Token frame (`grab0`–`grab3`) or a Suspend-body frame (`sus1`–`sus4`), the carried count is `0`. -/
theorem hc_step (N Δ : ℕ) (u : NView) (m : Mem) (fr : Fr) (hG : TokensInterpreterHalts.Good (fr :: m.stk))
    (hc : Hc u.carried (fr :: m.stk)) (m' : Mem) (h : step1 N Δ u m fr = .ctl m') :
    Hc u.carried m'.stk := by
  obtain ⟨map, trace, pending, sr1, sr2, dang1, flag, abort, ex, stk⟩ := m
  simp only [Hc] at hc
  cases fr <;> simp only [TokensInterpreterHalts.Good, TokensInterpreterHalts.Ctx, TokensInterpreterHalts.HomeCtx, TokensInterpreterHalts.RouteCtx, TokensInterpreterHalts.IsC, TokensInterpreterHalts.IsW, TokensInterpreterHalts.IsT, TokensInterpreterHalts.IsX] at hG <;>
    (try casesm* _ ∨ _, _ ∧ _, Exists _) <;> subst_vars <;>
    simp only [step1, push, List.cons_append, List.nil_append] at h <;>
    (repeat' split at h) <;> simp only [Res.ctl.injEq, reduceCtorEq] at h <;> subst h <;>
    simp_all [Hc, GS, addNode, addQuasi]

/-- The pending-R4 indicator `pv` is always at most `1`: by definition `pv m` is `1` exactly when `m.dang1 = true`, `m.sr1 = false`, `r4fin ∉ m.stk` and `m.stk` contains no Initialize frame, and `0` otherwise. -/
theorem pv_le_one (m : Mem) : pv m ≤ 1 := by unfold pv; split_ifs <;> omega

/-- At the bare main-loop stack `x.stk = [.mainLoop]`, the rank `rk K u x` is bounded by the trace length plus twice the map cost `TokensLivelockSusDepRank.sSum x.map 0`, plus `3`: the stack cost `cs` at `[.mainLoop]` contributes `x.trace.length + sSum x.map 0`, and the pending-R4 term `wt x.map * pv x` contributes at most `sSum x.map 0 + 3` since `pv x ≤ 1`. The view `u` plays no role in this bound. -/
theorem rk_main (K : ℕ) (u : NView) (x : Mem) (hx : x.stk = [.mainLoop]) :
    rk K u x ≤ x.trace.length + 2 * TokensLivelockSusDepRank.sSum x.map 0 + 3 := by
  have h1 := Nat.mul_le_mul_left (wt x.map) (pv_le_one x)
  unfold rk; rw [hx]; simp only [cs, wt] at h1 ⊢; omega

/-- The same main-loop bound, up to `+4` instead of `+3`, after a pending departure: if `x.stk = [.mainLoop]`, then for every port `p`, the rank of the pending-arrival memory `mR { x with pending := some p }` is at most `x.trace.length + 2 * TokensLivelockSusDepRank.sSum x.map 0 + 4`. The pending arrival changes only the trace length (to `TokensLivelockIniRank.tlE`), which the `tlE_go_le` bound controls, while `pv` stays at most `1`. -/
theorem rk_mR_go (K : ℕ) (u : NView) (x : Mem) (p : ℕ) (hx : x.stk = [.mainLoop]) :
    rk K u (mR { x with pending := some p }) ≤ x.trace.length + 2 * TokensLivelockSusDepRank.sSum x.map 0 + 4 := by
  rw [rk_mR]
  have h1 := Nat.mul_le_mul_left (wt x.map) (pv_le_one { x with pending := some p })
  have h2 := TokensLivelockIniRank.tlE_go_le x p
  simp only [csm, hx, cs, wt] at h1 h2 ⊢
  omega

/-- The `ini1 y` step satisfies the full rank goal `FG` with bound `rk (Kb N Δ) u { m with stk := .ini1 y :: m.stk }` and frozen map `m.map`. It needs only the stack shape `TokensInterpreterHalts.Good (.ini1 y :: m.stk)`; the abort flag is split on: when it is `false` the step pushes `mainLoop`, and the bound is discharged through `rk_main`/`rk_mR_go`; when it is `true` the `cs` cost of an `ini1` stack is `0` and the goal is vacuous on the changed-map side. -/
theorem fg_ini1 (N Δ : ℕ) (u : NView) (m : Mem) (y : ℕ) (hG : TokensInterpreterHalts.Good (.ini1 y :: m.stk)) :
    FG (Kb N Δ) u m.map (rk (Kb N Δ) u { m with stk := .ini1 y :: m.stk })
      (step1 N Δ u m (.ini1 y)) := by
  simp only [TokensInterpreterHalts.Good, TokensInterpreterHalts.Ctx] at hG
  cases hab : m.abort
  · simp only [step1, push, hab, hG, Bool.false_eq_true, ↓reduceIte, List.cons_append,
      List.nil_append]
    intro _ _
    have e0 : rk (Kb N Δ) u { m with stk := [.ini1 y], abort := false } =
        m.trace.length + 2 * TokensLivelockSusDepRank.sSum m.map 0 + 5 := by
      simp [rk, pv, cs, TokensLivelockIniRank.IniF]
    rw [e0]
    refine ⟨le_trans (rk_main _ _ _ rfl) ?_, fun p hp u' =>
      ⟨le_trans (rk_mR_go _ _ _ p rfl) ?_, fun _ => lt_of_le_of_lt (rk_mR_go _ _ _ p rfl) ?_⟩⟩ <;>
      simp only <;> omega
  · simp only [step1, push, hab, hG, ↓reduceIte, List.cons_append, List.nil_append]
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    simp [rk, pv, cs, TokensLivelockIniRank.IniF]

/-- One core step satisfies the full rank goal `FG (Kb N Δ) u m.map` with bound `rk (Kb N Δ) u { m with stk := fr :: m.stk }`, from the stack shape `TokensInterpreterHalts.Good (fr :: m.stk)`, the abort discipline `AbI { m with stk := fr :: m.stk }` and the hand discipline `Hc u.carried (fr :: m.stk)`. The `ini1 y` case goes through `fg_ini1`; every other frame combines the frame-cost bound `cg_all`, the pending-R4 bound `pv_le` (which excludes `ini1`), and the post-map-change shape `pc_change`. -/
theorem fg_step (N Δ : ℕ) (u : NView) (m : Mem) (fr : Fr) (hG : TokensInterpreterHalts.Good (fr :: m.stk))
    (hA : AbI { m with stk := fr :: m.stk }) (hc : Hc u.carried (fr :: m.stk)) :
    FG (Kb N Δ) u m.map (rk (Kb N Δ) u { m with stk := fr :: m.stk }) (step1 N Δ u m fr) := by
  by_cases hfr : ∃ y, fr = .ini1 y
  · obtain ⟨y, rfl⟩ := hfr
    exact fg_ini1 N Δ u m y hG
  · have hfr' : ∀ y, fr ≠ .ini1 y := fun y h => hfr ⟨y, h⟩
    exact fg_of (cg_all N Δ u m fr hG hA hc) (pv_le N Δ u m fr hfr')
      (fun m' h hM => pc_change N Δ u m fr hG hA m' h hM)

/-- The interpreter invariant for a view `u` and memory `m`: the stack has shape `TokensInterpreterHalts.Good m.stk`, the abort flag satisfies `AbI m` (set only directly above a frame that reads it), and the hand satisfies `Hc u.carried m.stk` (empty hand while a Grab-Token or Suspend-body frame is present). `exec_fg` propagates `FG` along `exec` from this invariant. -/
def Inv (u : NView) (m : Mem) : Prop := TokensInterpreterHalts.Good m.stk ∧ AbI m ∧ Hc u.carried m.stk

/-- Eta/round-trip for the stack update used by `exec` and its lemmas: if `m.stk = fr :: rest`, then replacing the stack by `rest` and then pushing `fr` back restores `m` exactly, since only the stack field is changed and all other fields of `m` are preserved. -/
theorem mem_eta (m : Mem) (fr : Fr) (rest : List Fr) (h : m.stk = fr :: rest) :
    ({ ({ m with stk := rest } : Mem) with stk := fr :: ({ m with stk := rest } : Mem).stk } : Mem)
      = m := by
  cases m; cases h; rfl

/-- `exec` never returns a control result: for every fuel `f` and memories `m m'`, `exec N Δ u f m ≠ .ctl m'`. With fuel `0` (or an empty stack) it returns an action; with positive fuel it recurses on control results and returns the first action or finished result, so no `.ctl` survives. -/
theorem exec_ne_ctl (N Δ : ℕ) (u : NView) : ∀ (f : ℕ) (m m' : Mem), exec N Δ u f m ≠ .ctl m'
  | 0, m, m' => by simp [exec]
  | f + 1, m, m' => by
    simp only [exec]
    split
    · simp
    · split
      · exact exec_ne_ctl N Δ u f _ m'
      · intro h; simp_all

/-- Starting from a post-map-change memory `PC u m`, running `exec` for any fuel does not change the map: the resulting memory `(TokensInterpreterHalts.resMem (exec N Δ u f m)).map` equals `m.map`. The first step from a `PC` stack keeps the map and, when it is a control result, again satisfies `PC`, so the induction on fuel applies; action and finished results keep the map by `pc_step`. -/
theorem pc_exec (N Δ : ℕ) (u : NView) : ∀ (f : ℕ) (m : Mem), PC u m →
    (TokensInterpreterHalts.resMem (exec N Δ u f m)).map = m.map
  | 0, m, _ => rfl
  | f + 1, m, hP => by
    simp only [exec]
    split
    · rfl
    · rename_i fr rest hst
      obtain ⟨h1, h2⟩ := pc_step N Δ u { m with stk := rest } fr
        (by rw [mem_eta m fr rest hst]; exact hP)
      generalize step1 N Δ u { m with stk := rest } fr = r at h1 h2 ⊢
      cases r with
      | ctl m' =>
        dsimp only
        rw [pc_exec N Δ u f m' (h2 m' rfl)]
        exact h1
      | act o a wf m' => exact h1
      | fin g m' => exact h1

/-- Running `exec` for any fuel preserves the full rank goal from the invariant: if `Inv u m` holds, then `exec N Δ u f m` satisfies `FG (Kb N Δ) u m.map (rk (Kb N Δ) u m)`. Each control step is handled by `fg_step` (with `ab_step`, `hc_step` and `TokensInterpreterHalts.good_step` restoring `Inv` for the recursive call, and `fg_mono` absorbing a changed bound when the map is unchanged); when a step changes the map, `pc_exec` and `exec_ne_ctl` rule out an action/finished result on a changed map, and a map change is therefore impossible in the recursive call. Action and finished results of the first step are handled directly by `fg_step`. -/
theorem exec_fg (N Δ : ℕ) (u : NView) : ∀ (f : ℕ) (m : Mem), Inv u m →
    FG (Kb N Δ) u m.map (rk (Kb N Δ) u m) (exec N Δ u f m)
  | 0, m, _ => fun _ _ => ⟨le_rfl, fun p hp => by cases hp⟩
  | f + 1, m, hI => by
    simp only [exec]
    split
    · exact fun _ _ => ⟨le_rfl, fun p hp => by cases hp⟩
    · rename_i fr rest hst
      have e := mem_eta m fr rest hst
      obtain ⟨hG, hA, hc⟩ := hI
      rw [hst] at hG hc
      have hF := fg_step N Δ u { m with stk := rest } fr hG (by rw [e]; exact hA) hc
      have hAR := ab_step N Δ u { m with stk := rest } fr hG (by rw [e]; exact hA)
      have hH := hc_step N Δ u { m with stk := rest } fr hG hc
      have hGd := TokensInterpreterHalts.good_step N Δ u { m with stk := rest } fr hG
      rw [e] at hF
      generalize step1 N Δ u { m with stk := rest } fr = r at hF hAR hH hGd ⊢
      cases r with
      | ctl m' =>
        dsimp only
        by_cases hM : m'.map = m.map
        · have ih := exec_fg N Δ u f m' ⟨hGd, hAR, hH m' rfl⟩
          rw [hM] at ih
          exact fg_mono ih (hF.1 hM)
        · have hp := pc_exec N Δ u f m' (hF.2 hM)
          have hne := exec_ne_ctl N Δ u f m'
          generalize exec N Δ u f m' = r2 at hp hne ⊢
          cases r2 with
          | ctl m2 => exact absurd rfl (hne m2)
          | act o a wf m2 => intro _ h; exact absurd (hp.symm.trans h) hM
          | fin g m2 => trivial
      | act o a wf m' => exact hF
      | fin g m' => exact hF

/-- Running `exec N Δ u f m` for a stopping fuel `f` does not set the abort flag: if `TokensInterpreterHalts.ExecStops N Δ u f m`, the stack `m.stk` is `TokensInterpreterHalts.Good`, and `AbI m` holds, then the result memory `TokensInterpreterHalts.resMem (exec N Δ u f m)` has `abort = false`. -/
theorem exec_ab (N Δ : ℕ) (u : NView) : ∀ (f : ℕ) (m : Mem), TokensInterpreterHalts.ExecStops N Δ u f m →
    TokensInterpreterHalts.Good m.stk → AbI m → (TokensInterpreterHalts.resMem (exec N Δ u f m)).abort = false
  | 0, m, h, _, _ => h.elim
  | f + 1, m, h, hG, hA => by
    simp only [TokensInterpreterHalts.ExecStops] at h
    simp only [exec]
    split
    · rename_i hst; simp [hst] at h
    · rename_i fr rest hst
      simp only [hst] at h
      have e := mem_eta m fr rest hst
      rw [hst] at hG
      have hAR := ab_step N Δ u { m with stk := rest } fr hG (by rw [e]; exact hA)
      have hGd := TokensInterpreterHalts.good_step N Δ u { m with stk := rest } fr hG
      generalize step1 N Δ u { m with stk := rest } fr = r at h hAR hGd ⊢
      cases r with
      | ctl m' => exact exec_ab N Δ u f m' h hGd hAR
      | act o a wf m' => exact hAR
      | fin g m' => exact hAR

/-- The rank `rk K _ m` depends on the view only through its token function: if `u.tokens = u'.tokens`, then `rk K u m = rk K u' m`. The node, entry port, and carried count of the views play no part in the equality. -/
theorem rk_view (K : ℕ) (u u' : NView) (m : Mem) (h : u.tokens = u'.tokens) :
    rk K u m = rk K u' m := by
  obtain ⟨d, e, t, c⟩ := u
  obtain ⟨d', e', t', c'⟩ := u'
  simp only at h
  subst h
  rfl

/-- Forgetting a local view preserves the token equality: if `v.tokens = v'.tokens`, then `(forget v).tokens = (forget v').tokens`. Thus `forget` does not change which token counts are seen at any port or centre. -/
theorem forget_tok {D : ℕ} (v v' : TokenPlaces.LocalView D) (h : v.tokens = v'.tokens) :
    (forget v).tokens = (forget v').tokens := by
  funext q
  cases q <;> simp [forget, tokL, h]

/-- A memory with no pending arrival is unchanged by `mR`: if `x.pending = none`, then `mR x = x`. The dummy arrival view used in `mR` acts trivially when there is no pending port. -/
theorem mR_none (x : Mem) (h : x.pending = none) : mR x = x := by
  simp [mR, arrive, h]

/-- Under the entry hypothesis `hent` — whenever `m.pending = some p`, the view `u` has a defined entry port (`u.entry ≠ none`) — the rank after a real arrival equals the rank after the dummy pending arrival: `rk K u (arrive u m) = rk K u (mR m)`. Only the trace-length update differs between the two arrivals, and `hent` makes those updates agree. -/
theorem rk_arrive (K : ℕ) (u : NView) (m : Mem)
    (hent : ∀ p, m.pending = some p → u.entry ≠ none) : rk K u (arrive u m) = rk K u (mR m) := by
  rw [rk_mR, ← TokensLivelockIniRank.arrive_len u m hent]
  obtain ⟨d, en, tk, cr⟩ := u
  obtain ⟨map, trace, pending, sr1, sr2, dang1, flag, abort, ex, stk⟩ := m
  cases pending <;> (try cases en) <;> rfl

/-- Applying `r4auto` after an arrival preserves the map and the abort flag of `m`: `(r4auto u (arrive u m)).map = m.map` and `(r4auto u (arrive u m)).abort = m.abort`. The stack is either unchanged from `m.stk` or replaced by the single R4 frame pair `[.r4go b, .r4fin]` for some `b`. -/
theorem ra_fields (u : NView) (m : Mem) :
    (r4auto u (arrive u m)).map = m.map ∧ (r4auto u (arrive u m)).abort = m.abort ∧
      ((r4auto u (arrive u m)).stk = m.stk ∨ ∃ b, (r4auto u (arrive u m)).stk = [.r4go b, .r4fin]) := by
  have h1 : (arrive u m).map = m.map ∧ (arrive u m).abort = m.abort ∧ (arrive u m).stk = m.stk := by
    unfold arrive; split <;> (try split) <;> simp
  unfold r4auto; split_ifs <;> simp [h1]

/-- The automatic R4 trigger does not raise the rank: for every `K`, view `u`, and memory `m`, `rk K u (r4auto u m) ≤ rk K u m`. If the trigger fires, the pending-R4 indicator drops from `1` to `0`, paying for the new `.r4go`/`.r4fin` stack cost; otherwise `r4auto` is the identity. -/
theorem r4_rank (K : ℕ) (u : NView) (m : Mem) : rk K u (r4auto u m) ≤ rk K u m := by
  unfold r4auto
  split_ifs with h
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.isEmpty_iff] at h
    obtain ⟨⟨⟨⟨ht, hd⟩, hs⟩, hz⟩, hi⟩ := h
    have hA : Fr.r4fin ∉ m.stk := fun hm => by
      have : inhibit m.stk = true := List.any_eq_true.2 ⟨_, hm, rfl⟩
      simp_all
    have hB : m.stk.any TokensLivelockIniRank.IniF = false := by
      rw [List.any_eq_false]
      intro x hx hI
      have : inhibit m.stk = true := List.any_eq_true.2 ⟨x, hx, by
        cases x <;> simp_all [TokensLivelockIniRank.IniF]⟩
      simp_all
    have hp : pv m = 1 := by
      unfold pv
      split_ifs with hc
      · rfl
      · exact absurd ⟨hd, hs, hA, hB⟩ hc
    have hp2 : pv { m with stk := [Fr.r4go (hasWake m.stk), Fr.r4fin] } = 0 := by simp [pv]
    unfold rk
    rw [hp, hp2]
    simp [cs, ht, wt]
  · exact le_rfl

/-- One bounded core run from `m0` satisfies the full rank goal and leaves the abort flag clear. Assuming `TokensInterpreterHalts.Good m0.stk`, `m0.abort = false`, the hand discipline `Hc u.carried m0.stk`, and `hent` (a pending arrival in `m0` implies `u.entry ≠ none`), the result `exec N Δ u 256 (r4auto u (arrive u m0))` satisfies `FG (Kb N Δ) u m0.map (rk (Kb N Δ) u (mR m0))`, and its result memory has `abort = false`. -/
theorem core_fg (N Δ : ℕ) (u : NView) (m0 : Mem) (hG : TokensInterpreterHalts.Good m0.stk) (hab : m0.abort = false)
    (hc : Hc u.carried m0.stk) (hent : ∀ p, m0.pending = some p → u.entry ≠ none) :
    FG (Kb N Δ) u m0.map (rk (Kb N Δ) u (mR m0)) (exec N Δ u 256 (r4auto u (arrive u m0))) ∧
      (TokensInterpreterHalts.resMem (exec N Δ u 256 (r4auto u (arrive u m0)))).abort = false := by
  obtain ⟨hm, ha, hs⟩ := ra_fields u m0
  have hG2 : TokensInterpreterHalts.Good (r4auto u (arrive u m0)).stk :=
    TokensInterpreterHalts.good_r4auto u _ (by rw [arrive_stk]; exact hG)
  have hA2 : AbI (r4auto u (arrive u m0)) := fun h => by rw [ha, hab] at h; cases h
  have hc2 : Hc u.carried (r4auto u (arrive u m0)).stk := by
    rcases hs with hs | ⟨b, hs⟩
    · rw [hs]; exact hc
    · rw [hs]; intro h; simp [GS] at h
  refine ⟨?_, exec_ab N Δ u 256 _ (TokensInterpreterHalts.stops_of_good N Δ u m0 hG) hG2 hA2⟩
  have hF := exec_fg N Δ u 256 _ ⟨hG2, hA2, hc2⟩
  rw [hm] at hF
  exact fg_mono hF ((r4_rank _ u _).trans (rk_arrive _ u m0 hent).le)

/-- A single own step of the `dobrevProtocol` rule does not raise the rank, and strictly lowers it on a main-loop departure. Let `s` decode to `m0`, with `TokensInterpreterHalts.Good m0.stk`, `m0.abort = false`, `Hc v.carried m0.stk`, and `hent` (a pending arrival in `m0` implies `v.entry ≠ none`); let the rule's operation be `none` and its state decode to `m''`, with `m''.map = m0.map`. Then: if the action is `.wait`, `rk (Kb w.n (delta w)) (forget v) (mR m'') ≤ rk (Kb w.n (delta w)) (forget v) (mR m0)`; and if the action is `.go p`, then for every view `u'`, `rk (Kb w.n (delta w)) u' (mR m'') ≤ rk (Kb w.n (delta w)) (forget v) (mR m0)`, strictly `<` when `DepQ m''.stk`. -/
theorem own_rank (w : GraphInst) (s : ℕ) (v : TokenPlaces.LocalView w.D) (m0 : Mem)
    (hs : Encodable.decode (α := Mem) s = some m0) (hG : TokensInterpreterHalts.Good m0.stk) (hab : m0.abort = false)
    (hc : Hc v.carried m0.stk) (hent : ∀ p, m0.pending = some p → v.entry ≠ none)
    (hop : ((dobrevProtocol w).rule s v).operation = none) (m'' : Mem)
    (hd : Encodable.decode (α := Mem) ((dobrevProtocol w).rule s v).state = some m'')
    (hmap : m''.map = m0.map) :
    (((dobrevProtocol w).rule s v).action = .wait →
      rk (Kb w.n (delta w)) (forget v) (mR m'') ≤ rk (Kb w.n (delta w)) (forget v) (mR m0)) ∧
    (∀ p, ((dobrevProtocol w).rule s v).action = .go p → ∀ u',
      rk (Kb w.n (delta w)) u' (mR m'') ≤ rk (Kb w.n (delta w)) (forget v) (mR m0) ∧
      (DepQ m''.stk →
        rk (Kb w.n (delta w)) u' (mR m'') < rk (Kb w.n (delta w)) (forget v) (mR m0))) := by
  rcases TokensLivelockIniRank.rule_cases w s v with ⟨h1, -, h3⟩ | ⟨h1, h2, h3⟩
  · rw [h1, hs, Option.some.injEq] at hd
    subst hd
    exact ⟨fun _ => le_rfl, fun p hp => by rw [h3] at hp; cases hp⟩
  · rw [h2] at hop
    have hn := TokensLivelockIniRank.noOp2_of_conv w.D (TokensLivelockIniRank.two_le_D w) _ hop
    have hent' : ∀ p, m0.pending = some p → (forget v).entry ≠ none := by
      intro p hp he
      apply hent p hp
      simpa [forget] using he
    have hF := (core_fg w.n (delta w) (forget v) m0 hG hab hc hent').1
    have hT := TokensProtocolTraceSound.exec_tp w.n (delta w) (forget v) 256
      (r4auto (forget v) (arrive (forget v) m0))
    have hp1 := (TokensProtocolTraceSound.r4auto_tp (forget v) (arrive (forget v) m0)).2.trans
      (TokensProtocolTraceSound.arrive_pending (forget v) m0)
    have hne := exec_ne_ctl w.n (delta w) (forget v) 256 (r4auto (forget v) (arrive (forget v) m0))
    rw [h1] at hd
    rw [h3]
    simp only [coreRule, hs] at hd hn ⊢
    generalize exec w.n (delta w) (forget v) 256 (r4auto (forget v) (arrive (forget v) m0)) = res
      at hd hF hT hn hne ⊢
    cases res with
    | act o a wf m1 =>
      have hpn : m1.pending = none := hT.2.trans hp1
      cases a with
      | wait =>
        simp only [Encodable.encodek, Option.some.injEq] at hd hn
        subst hd
        rw [mR_none _ hpn]
        exact ⟨fun _ => (hF hn hmap).1, fun p hp => by simp [decorate] at hp⟩
      | go p =>
        by_cases hpd : p < (forget v).degree
        · simp only [hpd, ↓reduceIte, Encodable.encodek, Option.some.injEq] at hd hn ⊢
          subst hd
          have hF2 := (hF hn hmap).2 p rfl
          exact ⟨fun _ => (hF2 _).1, fun q _ u' => hF2 u'⟩
        · simp only [hpd, ↓reduceIte, Encodable.encodek, Option.some.injEq] at hd hn ⊢
          subst hd
          rw [mR_none _ hpn]
          exact ⟨fun _ => (hF hn hmap).1, fun q hq => by simp [decorate] at hq⟩
    | fin g m1 =>
      exact ⟨fun h => by simp [decorate] at h, fun q hq => by simp [decorate] at hq⟩
    | ctl m1 => exact absurd rfl (hne m1)

/-- A single own step of the `dobrevProtocol` rule leaves the abort flag clear in the successor memory. Let `s` decode to `m0`, with `TokensInterpreterHalts.Good m0.stk` and `m0.abort = false`; if the rule's state decodes to `m''`, then `m''.abort = false`. -/
theorem own_ab (w : GraphInst) (s : ℕ) (v : TokenPlaces.LocalView w.D) (m0 : Mem)
    (hs : Encodable.decode (α := Mem) s = some m0) (hG : TokensInterpreterHalts.Good m0.stk) (hab : m0.abort = false)
    (m'' : Mem) (hd : Encodable.decode (α := Mem) ((dobrevProtocol w).rule s v).state = some m'') :
    m''.abort = false := by
  rcases TokensLivelockIniRank.rule_cases w s v with ⟨h1, -, -⟩ | ⟨h1, -, -⟩
  · rw [h1, hs, Option.some.injEq] at hd
    subst hd
    exact hab
  · obtain ⟨-, ha, -⟩ := ra_fields (forget v) m0
    have hG2 : TokensInterpreterHalts.Good (r4auto (forget v) (arrive (forget v) m0)).stk :=
      TokensInterpreterHalts.good_r4auto _ _ (by rw [arrive_stk]; exact hG)
    have hE := exec_ab w.n (delta w) (forget v) 256 _
      (TokensInterpreterHalts.stops_of_good w.n (delta w) (forget v) m0 hG) hG2
      (fun h => by rw [ha, hab] at h; cases h)
    rw [h1] at hd
    simp only [coreRule, hs] at hd
    generalize exec w.n (delta w) (forget v) 256 (r4auto (forget v) (arrive (forget v) m0)) = res
      at hd hE
    cases res with
    | act o a wf m1 =>
      cases a with
      | wait =>
        simp only [Encodable.encodek, Option.some.injEq] at hd
        subst hd; exact hE
      | go p =>
        dsimp only at hd
        split_ifs at hd <;> simp only [Encodable.encodek, Option.some.injEq] at hd <;>
          subst hd <;> exact hE
    | fin g m1 =>
      simp only [Encodable.encodek, Option.some.injEq] at hd
      subst hd; exact hE
    | ctl m1 =>
      simp only [Encodable.encodek, Option.some.injEq] at hd
      subst hd; exact hE

/-- On every reachable configuration, no agent's decoded memory has the abort flag set. If `c` is reachable from black hole `b` under `dobrevProtocol w` and `Encodable.decode (α := Mem) (c.agents.state i) = some m` for an agent `i`, then `m.abort = false`. -/
theorem ab_reach (w : GraphInst) (b : Fin w.n) {k : ℕ} {c : Configuration w k}
    (h : Reachable b (dobrevProtocol w) c) :
    ∀ i m, Encodable.decode (α := Mem) (c.agents.state i) = some m → m.abort = false := by
  have hGd := TokensInterpreterHalts.dobrev_states_good w b h
  induction h with
  | initial =>
    intro i m hm
    have h0 : Encodable.decode (α := Mem) (Encodable.encode mem0) = some m := hm
    rw [Encodable.encodek, Option.some.injEq] at h0
    subst h0
    rfl
  | @next c d i death hr hs ih =>
    have hG0 := TokensInterpreterHalts.dobrev_states_good w b hr
    have ih := ih hG0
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
        exact own_ab w _ (localView c j) m0 hm0 (hG0 j m0 hm0) (ih j m0 hm0) m hm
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
        exact own_ab w _ (localView (delivered c b j p) j) m0 hm0 (hG0 j m0 hm0')
          (ih j m0 hm0') m hm
      · rw [Function.update_of_ne hji, delivered_state] at hm
        exact ih j m hm
    | death _ p tail _ _ _ =>
      intro j m hm
      have hm' : Encodable.decode (α := Mem) (c.agents.state j) = some m := by
        rw [← delivered_state c b i p]; exact hm
      exact ih j m hm'

set_option linter.unusedTactic false in
set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
theorem hc_of (D c : ℕ) (stk : List Fr) (hG : TokensInterpreterHalts.Good stk)
    (hH : TokensProtocolHandStack.HandTop D c stk)
    (hg : TokensLivelockGrabSweep.hasGrab stk = true → c = 0) : Hc c stk := by
  intro h
  match stk, hG with
  | f :: r, hG =>
    cases f <;> simp only [TokensInterpreterHalts.Good, TokensInterpreterHalts.Ctx, TokensInterpreterHalts.HomeCtx, TokensInterpreterHalts.RouteCtx, TokensInterpreterHalts.IsC, TokensInterpreterHalts.IsW, TokensInterpreterHalts.IsT, TokensInterpreterHalts.IsX] at hG <;>
      (try casesm* _ ∨ _, _ ∧ _, Exists _) <;> subst_vars <;>
      simp_all [Hc, GS, TokensProtocolHandStack.HandTop, TokensProtocolHandStack.HandStk,
        TokensLivelockGrabSweep.hasGrab, TokensLivelockGrabSweep.isGrab]

theorem hc_reach (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ} {c : Configuration w k}
    (h : Reachable b (dobrevProtocol w) c) (i : Fin k) (hd : c.agents.status i ≠ .dead) (m : Mem)
    (hm : Encodable.decode (α := Mem) (c.agents.state i) = some m) :
    Hc (c.resources.carry i) m.stk := by
  obtain ⟨m1, hm1, hH⟩ := (TokensProtocolBookInv.bookInv_reachable w b h).hand i hd
  obtain rfl : m = m1 := Option.some.inj (hm.symm.trans hm1)
  exact hc_of w.D _ m.stk (TokensInterpreterHalts.dobrev_states_good w b h i m hm) hH
    (TokensLivelockGrabSweep.reachable_grab_carry_zero w b hb h i hd m hm)

noncomputable def VV (w : GraphInst) {k : ℕ} (c : Configuration w k) (x : Fin w.n) : NView :=
  forget (⟨0, none, fun p => c.resources.places (x, p), 0⟩ : TokenPlaces.LocalView w.D)

/-- The rank of agent `i`: the frame rank of its memory, read in the view of the node it is at
(or arriving at). -/
noncomputable def mu (w : GraphInst) {k : ℕ} (c : Configuration w k) (i : Fin k) : ℕ :=
  match Encodable.decode (α := Mem) (c.agents.state i), c.agents.status i with
  | some m, .here => rk (Kb w.n (delta w)) (VV w c (c.agents.pos i)) (mR m)
  | some m, .transit p => rk (Kb w.n (delta w)) (VV w c (w.G.nbr (c.agents.pos i) p)) (mR m)
  | _, _ => 0

theorem mu_here {w : GraphInst} {k : ℕ} {c : Configuration w k} {i : Fin k} {m : Mem}
    (h : Encodable.decode (α := Mem) (c.agents.state i) = some m) (hs : c.agents.status i = .here) :
    mu w c i = rk (Kb w.n (delta w)) (VV w c (c.agents.pos i)) (mR m) := by
  unfold mu; rw [h, hs]

theorem mu_transit {w : GraphInst} {k : ℕ} {c : Configuration w k} {i : Fin k} {m : Mem}
    {p : Fin w.D} (h : Encodable.decode (α := Mem) (c.agents.state i) = some m)
    (hs : c.agents.status i = .transit p) :
    mu w c i = rk (Kb w.n (delta w)) (VV w c (w.G.nbr (c.agents.pos i) p)) (mR m) := by
  unfold mu; rw [h, hs]

theorem mu_zero {w : GraphInst} {k : ℕ} {c : Configuration w k} {i : Fin k}
    (hs : c.agents.status i = .dead ∨ ∃ o, c.agents.status i = .done o) : mu w c i = 0 := by
  unfold mu
  rcases hs with h | ⟨o, h⟩ <;> rw [h] <;>
    rcases Encodable.decode (α := Mem) (c.agents.state i) with _ | m <;> rfl

theorem VV_places {w : GraphInst} {k : ℕ} {c c' : Configuration w k}
    (h : c'.resources.places = c.resources.places) : VV w c' = VV w c := by
  funext x; unfold VV; rw [h]

theorem step_other_fields {w : GraphInst} {k : ℕ} {b : Fin w.n} {P : TokenPlaces.Protocol w}
    {c d : Configuration w k} {j i : Fin k} {death : Bool} (hs : Step b P c d j death)
    (hij : j ≠ i) : d.agents.status i = c.agents.status i ∧ d.agents.pos i = c.agents.pos i := by
  have hne := Ne.symm hij
  cases hs with
  | delay _ _ _ => exact ⟨rfl, rfl⟩
  | node _ r _ _ _ =>
    rw [TokensProtocolFairRun.compute_agents]
    simp [actStep, Function.update_of_ne hne]
  | arrival _ p tail _ _ _ r _ _ =>
    rw [TokensProtocolFairRun.compute_agents]
    simp only [actStep, Function.update_of_ne hne, delivered, arriveStep]
    split_ifs <;> simp [Function.update_of_ne hne]
  | death _ p tail _ _ _ =>
    simp only [destroy, delivered, arriveStep]
    split_ifs <;> simp [Function.update_of_ne hne]

theorem depQ_of (s : List Fr) (P1 P2 P4 P5 : Fr → Bool) (e1 : ∀ f, P1 f = isG f)
    (e2 : ∀ f, P2 f = isI f) (e4 : ∀ f, P4 f = isS f) (e5 : ∀ f, P5 f = isE f)
    (h1 : s.any P1 = false) (h2 : s.any P2 = false) (h3 : Fr.r4fin ∉ s) (h4 : s.any P4 = false)
    (h5 : ¬ (Fr.exAfter ∈ s ∨ s.any P5 = true)) : DepQ s := by
  obtain rfl : P1 = isG := funext e1
  obtain rfl : P2 = isI := funext e2
  obtain rfl : P4 = isS := funext e4
  obtain rfl : P5 = isE := funext e5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The own step of agent `j` from memory `m0` read in the view `v`, on a frozen board: the
rank `mu` after the step, given the rank `R0` before it. -/
theorem own_step (w : GraphInst) {c' : Configuration w (delta w + 1)} {j : Fin (delta w + 1)}
    (s : ℕ) (v : TokenPlaces.LocalView w.D) (m0 m'' : Mem) (x : Fin w.n)
    (hpos : c'.agents.pos j = x) (hVV : VV w c' x = forget (⟨0, none, v.tokens, 0⟩ : TokenPlaces.LocalView w.D))
    (hd' : Encodable.decode (α := Mem) (c'.agents.state j) = some m'')
    (hstat : c'.agents.status j = afterAct (net w.G) x ((dobrevProtocol w).rule s v).action)
    (hw : ((dobrevProtocol w).rule s v).action = .wait →
      rk (Kb w.n (delta w)) (forget v) (mR m'') ≤ rk (Kb w.n (delta w)) (forget v) (mR m0))
    (hg : ∀ p, ((dobrevProtocol w).rule s v).action = .go p → ∀ u',
      rk (Kb w.n (delta w)) u' (mR m'') ≤ rk (Kb w.n (delta w)) (forget v) (mR m0) ∧
      (DepQ m''.stk →
        rk (Kb w.n (delta w)) u' (mR m'') < rk (Kb w.n (delta w)) (forget v) (mR m0))) :
    mu w c' j ≤ rk (Kb w.n (delta w)) (forget v) (mR m0) ∧
      (∀ p, c'.agents.status j = .transit p → DepQ m''.stk →
        mu w c' j < rk (Kb w.n (delta w)) (forget v) (mR m0)) := by
  rcases ha : ((dobrevProtocol w).rule s v).action with _ | q | out
  · have hs' : c'.agents.status j = .here := by rw [hstat, ha]; rfl
    rw [mu_here hd' hs', hpos, hVV]
    refine ⟨(rk_view _ _ _ _ (forget_tok _ _ rfl)).trans_le (hw ha), fun p h => ?_⟩
    rw [hs'] at h; cases h
  · by_cases hq : q.val < w.G.degree x
    · have hs' : c'.agents.status j = .transit q := by
        rw [hstat, ha]; simp [afterAct, net, hq]
      rw [mu_transit hd' hs', hpos]
      exact ⟨(hg q ha _).1, fun p _ hQ => (hg q ha _).2 hQ⟩
    · have hs' : c'.agents.status j = .here := by
        rw [hstat, ha]; simp [afterAct, net, hq]
      rw [mu_here hd' hs', hpos]
      refine ⟨(hg q ha _).1, fun p h => ?_⟩
      rw [hs'] at h; cases h
  · have hs' : c'.agents.status j = .done out := by rw [hstat, ha]; rfl
    rw [mu_zero (Or.inr ⟨_, hs'⟩)]
    refine ⟨Nat.zero_le _, fun p h => ?_⟩
    rw [hs'] at h; cases h

theorem dobrev_scan_dep_rank (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) :
    ∃ μ : Configuration w (delta w + 1) → Fin (delta w + 1) → ℕ,
      ∀ (c c' : Configuration w (delta w + 1)) (j i : Fin (delta w + 1)) (d : Bool),
        Reachable b (dobrevProtocol w) c → Step b (dobrevProtocol w) c c' j d →
        c'.resources.places = c.resources.places →
        (∀ m m' : Mem, Encodable.decode (α := Mem) (c.agents.state i) = some m →
          Encodable.decode (α := Mem) (c'.agents.state i) = some m' → m'.map = m.map) →
        μ c' i ≤ μ c i ∧
        (j = i → ∀ p m, c'.agents.status i = .transit p →
          Encodable.decode (α := Mem) (c'.agents.state i) = some m →
          (m.stk.any fun | .grab0 | .grab1 | .grab2 | .grab3 => true | _ => false) = false →
          (m.stk.any fun | .ini0 | .ini1 _ => true | _ => false) = false →
          Fr.r4fin ∉ m.stk →
          (m.stk.any fun | .sus0 | .sus1 | .sus2 | .sus3 | .sus4 | .sus5 => true | _ => false) = false →
          ¬ (Fr.exAfter ∈ m.stk ∨
            (m.stk.any fun
              | .exStart _ _ | .exBeta | .bGo _ _ | .bChk _ | .bBack => true
              | _ => false) = true) →
          μ c' i < μ c i) := by
  refine ⟨mu w, ?_⟩
  intro c c' j i d hc hs hpl hM
  by_cases hji : j = i
  swap
  · have hst := TokensLivelockIniRank.step_other_state hs hji
    obtain ⟨hsa, hpo⟩ := step_other_fields hs hji
    have he : mu w c' i = mu w c i := by unfold mu; rw [hst, hsa, hpo, VV_places hpl]
    exact ⟨le_of_eq he, fun h => absurd h hji⟩
  subst hji
  obtain ⟨m0, hm0e⟩ := dobrev_states_coded w b hc j
  have hm0 : Encodable.decode (α := Mem) (c.agents.state j) = some m0 := by
    rw [hm0e, Encodable.encodek]
  have hG0 := TokensInterpreterHalts.dobrev_states_good w b hc j m0 hm0
  have hab0 := ab_reach w b hc j m0 hm0
  cases hs with
  | delay _ _ hnt => exact ⟨le_rfl, fun _ p m h => absurd h (hnt p)⟩
  | death _ p tail _ _ hblack =>
    have hsd : (destroy c b j p).agents.status j = .dead := by
      simp [destroy, delivered, arriveStep, net, hblack]
    rw [mu_zero (Or.inl hsd)]
    exact ⟨Nat.zero_le _, fun _ q m h => by rw [hsd] at h; cases h⟩
  | node _ r hen hch _ =>
    rw [compute_resources] at hpl
    have hop := TokensLivelockIniRank.chosen_frozen hch hpl
    have hent : ∀ p, m0.pending = some p → (localView c j).entry ≠ none := by
      have hi := TokensProtocolTraceSound.inv_reachable w b hb hc j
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
    have hcar : Hc (localView c j).carried m0.stk :=
      hc_reach w b hb hc j (by rw [hen.1]; simp) m0 hm0
    obtain ⟨hst, -, hpos, hstat⟩ := TokensProtocolTraceSound.compute_fields c j r
      ((dobrevProtocol w).rule (c.agents.state j) (localView c j))
    obtain ⟨m'', hd⟩ :=
      TokensLivelockIniRank.rule_decode w (c.agents.state j) (localView c j) m0 hm0
    have hd' : Encodable.decode (α := Mem) ((compute c j r ((dobrevProtocol w).rule
        (c.agents.state j) (localView c j))).agents.state j) = some m'' := by
      rw [hst, Function.update_self]; exact hd
    obtain ⟨hw, hg⟩ := own_rank w _ (localView c j) m0 hm0 hG0 hab0 hcar hent hop m'' hd
      (hM m0 m'' hm0 hd')
    have hVV : VV w (compute c j r ((dobrevProtocol w).rule (c.agents.state j) (localView c j)))
        (c.agents.pos j) =
        forget (⟨0, none, (localView c j).tokens, 0⟩ : TokenPlaces.LocalView w.D) := by
      have hpl' : (compute c j r ((dobrevProtocol w).rule (c.agents.state j)
          (localView c j))).resources.places = c.resources.places := by
        rw [compute_resources]; exact hpl
      rw [VV_places hpl']; rfl
    obtain ⟨hle, hlt⟩ := own_step w _ (localView c j) m0 m'' (c.agents.pos j)
      (congrFun hpos j) hVV hd' (by rw [hstat, Function.update_self]) hw hg
    have hR0 : mu w c j = rk (Kb w.n (delta w)) (forget (localView c j)) (mR m0) := by
      rw [mu_here hm0 hen.1]; exact rk_view _ _ _ _ (forget_tok _ _ rfl)
    rw [hR0]
    refine ⟨hle, fun _ p m htr hm h1 h2 h3 h4 h5 => ?_⟩
    rw [hd', Option.some.injEq] at hm
    subst hm
    exact hlt p htr (depQ_of _ _ _ _ _ (fun f => by cases f <;> rfl) (fun f => by cases f <;> rfl)
      (fun f => by cases f <;> rfl) (fun f => by cases f <;> rfl) h1 h2 h3 h4 h5)
  | arrival _ p tail htr _ hsafe r hch _ =>
    rw [compute_resources] at hpl
    have hop := TokensLivelockIniRank.chosen_frozen hch hpl
    have hm0d : Encodable.decode (α := Mem) ((delivered c b j p).agents.state j) = some m0 := by
      rw [delivered_state]; exact hm0
    have hentd : (delivered c b j p).agents.entry j = some (w.G.rev (c.agents.pos j) p) := by
      simp [delivered, arriveStep, net, hsafe]
    have hposd : (delivered c b j p).agents.pos j = w.G.nbr (c.agents.pos j) p := by
      simp [delivered, arriveStep, net, hsafe]
    have hent : ∀ q, m0.pending = some q → (localView (delivered c b j p) j).entry ≠ none := by
      intro _ _
      show (delivered c b j p).agents.entry j ≠ none
      rw [hentd]
      exact Option.some_ne_none _
    have hcar : Hc (localView (delivered c b j p) j).carried m0.stk :=
      hc_reach w b hb hc j (by rw [htr]; simp) m0 hm0
    obtain ⟨hst, -, hpos, hstat⟩ := TokensProtocolTraceSound.compute_fields (delivered c b j p) j r
      ((dobrevProtocol w).rule ((delivered c b j p).agents.state j)
        (localView (delivered c b j p) j))
    obtain ⟨m'', hd⟩ := TokensLivelockIniRank.rule_decode w ((delivered c b j p).agents.state j)
      (localView (delivered c b j p) j) m0 hm0d
    have hd' : Encodable.decode (α := Mem) ((compute (delivered c b j p) j r
        ((dobrevProtocol w).rule ((delivered c b j p).agents.state j)
          (localView (delivered c b j p) j))).agents.state j) = some m'' := by
      rw [hst, Function.update_self]; exact hd
    obtain ⟨hw, hg⟩ := own_rank w _ (localView (delivered c b j p) j) m0 hm0d hG0 hab0 hcar hent
      hop m'' hd (hM m0 m'' hm0 hd')
    have hVV : VV w (compute (delivered c b j p) j r ((dobrevProtocol w).rule
        ((delivered c b j p).agents.state j) (localView (delivered c b j p) j)))
        ((delivered c b j p).agents.pos j) =
        forget (⟨0, none, (localView (delivered c b j p) j).tokens, 0⟩ :
          TokenPlaces.LocalView w.D) := by
      have hpl' : (compute (delivered c b j p) j r ((dobrevProtocol w).rule
          ((delivered c b j p).agents.state j) (localView (delivered c b j p) j))).resources.places
          = c.resources.places := by
        rw [compute_resources]; exact hpl
      rw [VV_places hpl']; rfl
    obtain ⟨hle, hlt⟩ := own_step w _ (localView (delivered c b j p) j) m0 m''
      ((delivered c b j p).agents.pos j) (congrFun hpos j) hVV hd'
      (by rw [hstat, Function.update_self]) hw hg
    have hR0 : mu w c j =
        rk (Kb w.n (delta w)) (forget (localView (delivered c b j p) j)) (mR m0) := by
      rw [mu_transit hm0 htr]
      exact rk_view _ _ _ _ (forget_tok _ _ (by
        funext q; show _ = (delivered c b j p).resources.places _; rw [hposd]; rfl))
    rw [hR0]
    refine ⟨hle, fun _ q m htr' hm h1 h2 h3 h4 h5 => ?_⟩
    rw [hd', Option.some.injEq] at hm
    subst hm
    exact hlt q htr' (depQ_of _ _ _ _ _ (fun f => by cases f <;> rfl) (fun f => by cases f <;> rfl)
      (fun f => by cases f <;> rfl) (fun f => by cases f <;> rfl) h1 h2 h3 h4 h5)

end MobilityMatters.Survey.BlackHoleSearch.TokensLivelockScanDepRank
