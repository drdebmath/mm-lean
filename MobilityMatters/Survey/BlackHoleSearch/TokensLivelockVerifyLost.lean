module

public import MobilityMatters.Survey.BlackHoleSearch.TokensLivelockVerifyShape

@[expose] public section

/-!
# Dobrev et al. (2013), Alg. 1, 3, 4 and R4 (pp. 32–36): a lost Verify continuation is not regained in one step

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013) 28–45 [Dobrev2013Tokens], Alg. 1
(p. 32, main loop), Alg. 3 (p. 34, candidate loop), rule R4 (p. 35) and Alg. 4 (p. 36). When the
frame interpreter drops the Verify continuation `Fr.exAfter` (Verify ends at `exAfter`, or R4
replaces the stack by `[r4go _, r4fin]`), the stack is one of `LostStk`; from there every run of
`exec` stops (a move, a wait, a token operation, termination or fuel) before a new `bGo` can push
`exAfter`. Used by `TokensLivelockVerifyStepRank.coreRule_verify_rank`.

| Source | Lean name | Status |
|---|---|---|
| stacks after the continuation is dropped | `LostStk` | DEFINED |
| no `exAfter` after `exec` from such a stack | `exec_lost` | PROVED |
| the stacks reachable by control steps from `LostStk` (Alg. 1 main loop and scan, Alg. 3 l. 1–5 before β, R4 p. 35) | `Safe`, `safe_no`, `step_safe`, `exec_safe` | PROVED |

Proof: `Safe` lists the 22 stack forms that control steps (`.ctl`) can produce from `LostStk`, for
any memory and any view: main loop, scan, `cs0`/`exStart` (with or without abort), `exCand`, and
the R4 frames. The set is closed under control steps (`step_safe`) and has no `exAfter`. `exBeta`
(the only way to `bGo`, the only frame that pushes `exAfter`) appears only under the nonempty
`route [primP m]`, which always moves. So every result of `exec` (a move, a wait, a token
operation, termination, or a stack left when the fuel runs out) lacks `exAfter`.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLivelockVerifyLost
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- **Stacks without the Verify continuation** (Alg. 1 p. 32, Alg. 3 p. 34, R4 p. 35): the stack
`s` of an agent's memory after the frame interpreter has dropped `Fr.exAfter`. It is one of
1. `mainLoop :: R` with `exAfter ∉ R`: back in the main loop of Alg. 1 (for instance after `exAfter`
   pops itself with `flag` set and `addQuasi` records the quasi-safe edge, Alg. 3 l. 18–21);
2. `exCand :: mainLoop :: R` with `exAfter ∉ R`: back at the candidate loop of Alg. 3 l. 1–5 (after
   `exAfter` pops itself without `flag` and pushes `exCand`, Alg. 3 l. 18–21);
3. `[r4go wk, r4fin]` for some `wk : Bool`: the whole stack replaced by rule R4 (p. 35, `r4auto`),
   `wk` recording whether a Wake-Up (`wk0`) was pending.
Every such stack is `Safe` (`lost_safe`), so `exec` from it never yields `exAfter` (`exec_lost`).
This is the second disjunct of the step conclusion in
`TokensLivelockVerifyStepRank.coreRule_verify_rank`. -/
def LostStk (s : List Fr) : Prop :=
  (∃ R, s = Fr.mainLoop :: R ∧ Fr.exAfter ∉ R) ∨
  (∃ R, s = Fr.exCand :: Fr.mainLoop :: R ∧ Fr.exAfter ∉ R) ∨
  (∃ wk, s = [Fr.r4go wk, Fr.r4fin])

/-- The stacks reachable by control steps (`Res.ctl`) of `step1` from `LostStk`, for any memory
and any view; in every form the tail `R` has no `exAfter` (so `Safe s → exAfter ∉ s`, `safe_no`).
The 22 forms are the main loop and scan of Alg. 1 (p. 32), the cautious step `cs0` and `exStart`
(Alg. 3, p. 34), the candidate loop `exCand` up to `exBeta` (Alg. 3 l. 1–5, before β is
computed), Suspend's entry `sus0` (Alg. 6, p. 37), and the frames of rule R4 (p. 35) with its
Grab-Token (Alg. 5) and Wake-Up (Alg. 7) calls. Closure under control steps is `step_safe`. -/
inductive Safe : List Fr → Prop
  /-- First `LostStk` form: the main loop of Alg. 1 on a tail without `exAfter`; also the stack
  left by `exStart` under abort and by `exCand` with no candidate left (`addNode`). -/
  | ml {R : List Fr} (h : Fr.exAfter ∉ R) : Safe (Fr.mainLoop :: R)
  /-- Second `LostStk` form: the candidate loop of Alg. 3 (l. 1–5) above the main loop; pushed by
  `exStart` (no abort) and by `exAfter` (no `flag`). -/
  | ec {R : List Fr} (h : Fr.exAfter ∉ R) : Safe (Fr.exCand :: Fr.mainLoop :: R)
  /-- `mainLoop` (`x = 0`) or a finished node of the scan (`scan` with no free port, `x + 1`)
  pushes the walk home before scanning node `x`. -/
  | hsc {R : List Fr} {x : ℕ} {hr pg : Bool} (h : Fr.exAfter ∉ R) :
      Safe (Fr.home :: Fr.scan x hr pg :: Fr.mainLoop :: R)
  /-- Scan of node `x` of the local map (Alg. 1, p. 32); `hr` says the agent already stands at
  `x`, `pg` that it scans only for progress (Suspend, Alg. 6). -/
  | sc {R : List Fr} {x : ℕ} {hr pg : Bool} (h : Fr.exAfter ∉ R) :
      Safe (Fr.scan x hr pg :: Fr.mainLoop :: R)
  /-- `scan x false pg` with `x` in the map pushes the walk `ps` along the safe tree to `x`, then
  the scan at `x` (`here = true`). -/
  | rs {R : List Fr} {ps : List ℕ} {x : ℕ} {pg : Bool} (h : Fr.exAfter ∉ R) :
      Safe (Fr.route ps :: Fr.scan x true pg :: Fr.mainLoop :: R)
  /-- `scan` past the last map node with the termination test of Alg. 1 (l. 9) failed (`pg =
  false`): home, then Suspend (Alg. 6). -/
  | hsus {R : List Fr} (h : Fr.exAfter ∉ R) : Safe (Fr.home :: Fr.sus0 :: Fr.mainLoop :: R)
  /-- Entry `sus0` of Suspend (Alg. 6, p. 37) above the main loop; it never takes a control step
  (it waits or puts and moves). -/
  | sus {R : List Fr} (h : Fr.exAfter ∉ R) : Safe (Fr.sus0 :: Fr.mainLoop :: R)
  /-- `scan x true true` (a progress scan) that finds a free port sets `flag` and walks home
  (progress found while suspended). -/
  | hm {R : List Fr} (h : Fr.exAfter ∉ R) : Safe (Fr.home :: Fr.mainLoop :: R)
  /-- `scan x true false` that finds a free port `l` at node `x` (port tag 0, no token): the
  cautious step `cs0 l false` (R1, p. 32) above `exStart x l` (Alg. 3, p. 34). -/
  | cs {R : List Fr} {l x : ℕ} (h : Fr.exAfter ∉ R) :
      Safe (Fr.cs0 l false :: Fr.exStart x l :: Fr.mainLoop :: R)
  /-- `exStart u l` (Alg. 3, p. 34) above the main loop, after `cs0` has popped itself with
  `abort`; it either clears `abort` (to `ml`) or pushes `exCand` (to `ec`). -/
  | es {R : List Fr} {u l : ℕ} (h : Fr.exAfter ∉ R) : Safe (Fr.exStart u l :: Fr.mainLoop :: R)
  /-- `exCand` with a candidate `w` (Alg. 3 l. 1–5): home, then the one-port route `[q]` (`q =
  primP m`, to the primary storeroom), then `exBeta`. -/
  | hb {R : List Fr} {q : ℕ} (h : Fr.exAfter ∉ R) :
      Safe (Fr.home :: Fr.route [q] :: Fr.exBeta :: Fr.mainLoop :: R)
  /-- The route `[q]` to the primary storeroom above `exBeta`; being nonempty, it always moves, so
  `exBeta` (and with it `bGo`, the only push of `exAfter`) is never reached by control steps. -/
  | rb {R : List Fr} {q : ℕ} (h : Fr.exAfter ∉ R) :
      Safe (Fr.route [q] :: Fr.exBeta :: Fr.mainLoop :: R)
  /-- Third `LostStk` form: rule R4 (p. 35, `r4auto`) replaced the whole stack. -/
  | r4 {wk : Bool} : Safe [Fr.r4go wk, Fr.r4fin]
  /-- `r4go wk` with an empty hand and `sr1 = false`: home, port 1 to `Sr2`, take its token
  (`r4take`), home, then `r4grab wk`. -/
  | h4a {wk : Bool} : Safe [Fr.home, Fr.route [1], Fr.r4take, Fr.home, Fr.r4grab wk, Fr.r4fin]
  /-- The previous form after `home` popped itself at H: the one-port route `[1]`, which always
  moves. -/
  | r4a {wk : Bool} : Safe [Fr.route [1], Fr.r4take, Fr.home, Fr.r4grab wk, Fr.r4fin]
  /-- `r4go wk` otherwise (a full hand or `sr1 = true`): home, then `r4grab wk`. -/
  | h4b {wk : Bool} : Safe [Fr.home, Fr.r4grab wk, Fr.r4fin]
  /-- `r4grab wk` above `r4fin`, after the walk home. -/
  | g4 {wk : Bool} : Safe [Fr.r4grab wk, Fr.r4fin]
  /-- `r4grab wk` with an empty hand calls Grab-Token (Alg. 5, p. 36) before `r4wake wk`. -/
  | gr {wk : Bool} : Safe [Fr.grab0, Fr.r4wake wk, Fr.r4fin]
  /-- `r4wake wk` above `r4fin`: after Grab-Token, or directly when the hand is full. -/
  | wa {wk : Bool} : Safe [Fr.r4wake wk, Fr.r4fin]
  /-- `r4wake true`: home, then Wake-Up (Alg. 7, p. 37). -/
  | hw : Safe [Fr.home, Fr.wk0, Fr.r4fin]
  /-- Entry `wk0` of Wake-Up above `r4fin`; it pops itself (to `fn`) or moves. -/
  | w0 : Safe [Fr.wk0, Fr.r4fin]
  /-- `r4fin` alone; it resets the map and the storerooms and replaces the stack by `[mainLoop]`
  (`ml` with `R = []`). -/
  | fn : Safe [Fr.r4fin]

/-- A `Safe` stack contains no `exAfter` frame: in each of the 22 forms the listed frames are
not `exAfter` and the tail `R` has none by hypothesis. -/
theorem safe_no {s : List Fr} (h : Safe s) : Fr.exAfter ∉ s := by
  cases h <;> simp_all

/-- What a frame result must satisfy: a control step (`.ctl m'`) stays `Safe`; an atomic step
(`.act`: an optional token operation with a wait or a move) and termination (`.fin`) leave a memory
whose stack has no `exAfter`. -/
def RQ : Res → Prop
  | .ctl m' => Safe m'.stk
  | .act _ _ _ m' => Fr.exAfter ∉ m'.stk
  | .fin _ m' => Fr.exAfter ∉ m'.stk

/-- **One frame** from a `Safe` stack (`fr` on top of `m.stk`): `step1 N Δ v m fr` satisfies `RQ`
for every `N`, `Δ`, view `v` and memory `m`. Proof: case on the 22 forms of `Safe` and every branch
of `step1`; each control step lands in another form, each other result keeps a tail without
`exAfter`. -/
theorem step_safe (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (h : Safe (fr :: m.stk)) :
    RQ (step1 N Δ v m fr) := by
  generalize hs : fr :: m.stk = s at h
  cases h <;> (simp only [List.cons.injEq] at hs; obtain ⟨rfl, hs⟩ := hs) <;>
    simp only [step1] <;> (repeat' split) <;> (try simp_all [RQ, push, addNode]) <;>
    (constructor <;> simp_all)

/-- **`exec`** from a `Safe` stack never yields `exAfter`: for every fuel `f`, the memory of
`exec N Δ v f m` (`TokensLivelockVerifyShape.resMem`) has no `exAfter` on its stack. Induction on
the fuel: fuel `0` and the empty stack return `m` itself (`safe_no`); otherwise `step_safe` on the
top frame, and the induction hypothesis after a control step. -/
theorem exec_safe (N Δ : ℕ) (v : NView) :
    ∀ (f : ℕ) (m : Mem), Safe m.stk →
      Fr.exAfter ∉ (TokensLivelockVerifyShape.resMem (exec N Δ v f m)).stk
  | 0, m, h => by
    simp only [exec, TokensLivelockVerifyShape.resMem]
    exact safe_no h
  | f + 1, m, h => by
    simp only [exec]
    split
    · simp only [TokensLivelockVerifyShape.resMem]
      exact safe_no h
    · rename_i fr rest hst
      have h1 : Safe (fr :: ({ m with stk := rest } : Mem).stk) := by
        rw [hst] at h; exact h
      have h2 := step_safe N Δ v _ fr h1
      generalize step1 N Δ v { m with stk := rest } fr = r at h2 ⊢
      cases r with
      | ctl m' => exact exec_safe N Δ v f m' h2
      | act o a wf m' => exact h2
      | fin g m' => exact h2

/-- Each of the three `LostStk` forms is a `Safe` form (`Safe.ml`, `Safe.ec`, `Safe.r4`). -/
theorem lost_safe {s : List Fr} (h : LostStk s) : Safe s := by
  rcases h with ⟨R, hs, hR⟩ | ⟨R, hs, hR⟩ | ⟨wk, hs⟩
  · rw [hs]; exact Safe.ml hR
  · rw [hs]; exact Safe.ec hR
  · rw [hs]; exact Safe.r4

/-- **A lost Verify continuation is not regained in one computational step** (Alg. 1, 3, R4,
pp. 32–35): if the stack of `m` is one of `LostStk`, then for every `N`, `Δ`, view `v` and fuel `f`
the memory of `exec N Δ v f m` has no `exAfter` frame. From `lost_safe` and `exec_safe`. Used by
`TokensLivelockVerifyStepRank` (`exec_rank` and `coreRule_verify_rank`) to rule out `exAfter` after
the continuation was dropped or R4 fired. -/
theorem exec_lost (N Δ : ℕ) (v : NView) (f : ℕ) (m : Mem) (h : LostStk m.stk) :
    Fr.exAfter ∉ (TokensLivelockVerifyShape.resMem (exec N Δ v f m)).stk := by
  exact exec_safe N Δ v f m (lost_safe h)

end MobilityMatters.Survey.BlackHoleSearch.TokensLivelockVerifyLost
