module

public import MobilityMatters.Survey.BlackHoleSearch.Shared.Helpers15
public import MobilityMatters.Survey.BlackHoleSearch.Shared.RankCtl
public import MobilityMatters.Survey.BlackHoleSearch.Shared.StopsOfRank
public import MobilityMatters.Survey.BlackHoleSearch.TokensInterpreterGoodCore

@[expose] public section

/-!
# Strengthened stack grammar `Good` (with the ini frames) of the Dobrev token protocol, and the
# frame interpreter stops within 256 frames (hub #3352, strategy-17 R-G)

Obligation (b) of `TokensProtocolInterpreter.dobrev_interpreter_ok` (coordinator, 8 Dec 2026,
deviation 8 of #16): on every reachable configuration, at every node step and every arrival,
`exec` with fuel 256 reaches an atomic frame result (`Res.act` or `Res.fin`) from a nonempty
stack: neither the fuel-exhaustion wait nor the empty-stack wait of `exec` is used.
Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013) §3, pp. 32–37 (Algorithms 1–7,
rules R1–R4): every procedure performs a move, a token operation or a wait after finitely many
tests; the frames `Fr` of `TokensProtocolImplementation` implement them.

Strategy-17 review (`builds/coordinator-review/strategy-17-10dec.md` §2, item R-G): this grammar
`Good`, which also lists the stack shapes under the Initialize frames `ini0`/`ini1`, is the
hypothesis added by the strategy-17 restubs of #3232/#3237 and #3261–#3267; the examples at the
end check that it excludes the counterexample stacks of #3232, #3261, #3332 and #3337.

`ExecStops` is the predicate `TokensProtocolInterpreter.ExecHalts` (same recursion); it is
stated in `TokensInterpreterGoodCore` because that file imports this one.

| source | Lean name | status |
|---|---|---|
| deviation 8 of #16: fuel and empty-stack waits unreachable | `dobrev_exec_stops` | PROVED |
| stack invariant: the control stack has one of the finitely many shapes reachable from `[ini0]` | `Good`, `Ctx`, `good_step`, `good_exec`, `good_length` (≤ 8 frames) | PROVED |
| rank of control frames drops at every `.ctl` step (for every memory and view) | `rank`, `cost`, `pop`, `rank_ctl`, `rank_le` | PROVED |
| invariant on reachable states (decoded memories) | `GoodState`, `coreRule_good`, `dobrev_rule_good`, `dobrev_states_good` | PROVED |
| strategy-17: counterexample stacks of #3232, #3261, #3332, #3337 are not `Good` | `example`s at the end | PROVED |

Proof: `Good` lists the stack shapes (top frame → allowed frames below, parameters free); every
frame result of `step1` keeps it for every memory and view (`good_step`), as do `arrive` and
`r4auto`, so it holds on every decoded state of a `Reachable` configuration (induction as in
`dobrev_states_coded`; the guard keeps the old state). On a good stack (≤ 8 frames) the rank —
frame costs summed down to the first frame that cannot return into the frames below it — is at
most 160, and it drops at every control step (`rank_ctl`; the only view-dependent point is that
`cs0` does not abort right after `scan`/`ini0`/`bGo` checked its port empty), so `exec` reaches
`act`/`fin` within 161 < 256 frames from a nonempty stack.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensInterpreterGoodIni
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-! The rank definitions and lemmas are shared (`Shared.RankCtl`); the old names are re-exported. -/
export MobilityMatters.Survey.BlackHoleSearch.Shared.RankCtl
  (cost pop rank bOf cost_le rank_le pop_mono rank_mono route_ne rank_ctl)

/-! ## The stack shapes of the protocol -/

export MobilityMatters.Survey.BlackHoleSearch.TokensInterpreterGoodCore
  (ExecStops resMem IsC IsT IsW IsX HomeCtx RouteCtx grp)

/-- Frames below `cs0`-`cs2` with their `ini` flag (strategy-17 repair: Initialize's cautious
step sits only on `ini1`, the others only on `exStart`/`bChk`). -/
def IsCi (ini : Bool) (r : List Fr) : Prop :=
  (ini = true ∧ ∃ x, r = [.ini1 x]) ∨
  (ini = false ∧ ((∃ u l, r = [.exStart u l, .mainLoop]) ∨ (∃ j, r = [.bChk j, .mainLoop])))

/-- The frames allowed below a given top frame. -/
def Ctx : Fr → List Fr → Prop
  | .mainLoop, r => r = []
  | .ini0, r => r = []
  | .ini1 _, r => r = []
  | .r4fin, r => r = []
  | .exStart _ _, r => r = [.mainLoop]
  | .bChk _, r => r = [.mainLoop]
  | .cs0 _ ini, r => IsCi ini r
  | .cs1 _ ini, r => IsCi ini r
  | .cs2 _ ini, r => IsCi ini r
  | .cs3 _, r => IsC r
  | .wk0, r => IsW r
  | .wk1, r => IsW r
  | .grab0, r => IsX r
  | .grab1, r => IsX r
  | .grab2, r => IsX r
  | .grab3, r => IsX r
  | .scan _ _ prog, r =>
    (prog = true ∧ r = [.sus3, .mainLoop]) ∨ (prog = false ∧ r = [.mainLoop])
  | .sus0, r => r = [.mainLoop]
  | .sus1, r => r = [.mainLoop]
  | .sus2, r => r = [.mainLoop]
  | .sus3, r => r = [.mainLoop]
  | .sus4, r => r = [.mainLoop]
  | .sus5, r => r = [.mainLoop]
  | .exCand, r => r = [.mainLoop]
  | .exBeta, r => r = [.mainLoop]
  | .bGo _ _, r => r = [.mainLoop]
  | .exAfter, r => r = [.mainLoop]
  | .cyc fwd _ _, r =>
    (fwd = true ∧ ∃ j lp, r = [.bGo j lp, .mainLoop]) ∨
    (fwd = false ∧ ∃ o j n j' lp, r = [.bWait o, .cyc true j n, .bGo j' lp, .mainLoop])
  | .bWait _, r => ∃ j n j' lp, r = [.cyc true j n, .bGo j' lp, .mainLoop]
  | .bBack, r => r = [.exCand, .mainLoop]
  | .vStart, r => r = [.exAfter, .mainLoop]
  | .vH, r => r = [.exAfter, .mainLoop]
  | .vSr, r => r = [.exAfter, .mainLoop]
  | .vSrWait, r => r = [.exAfter, .mainLoop]
  | .vLoop, r => r = [.exAfter, .mainLoop]
  | .vH13, r => r = [.exAfter, .mainLoop]
  | .vFwd _, r => r = [.exAfter, .mainLoop]
  | .vBack _, r => r = [.exAfter, .mainLoop]
  | .vOther, r => r = [.home, .vH13, .exAfter, .mainLoop]
  | .r4go _, r => r = [.r4fin]
  | .r4grab _, r => r = [.r4fin]
  | .r4wake _, r => r = [.r4fin]
  | .r4take, r => ∃ w, r = [.home, .r4grab w, .r4fin]
  | .home, r => HomeCtx r
  | .route _, r => RouteCtx r

/-- **The stack invariant**: the control stack has one of the finitely many shapes reachable
from `[ini0]` (parameters free). -/
def Good : List Fr → Prop
  | [] => False
  | f :: r => Ctx f r

/-- A good stack has at most 8 frames. -/
theorem good_length : ∀ s : List Fr, Good s → s.length ≤ 8
  | [], h => h.elim
  | f :: r, h => by
    cases f <;> simp only [Good, Ctx, HomeCtx, RouteCtx, IsW, IsX, IsT, IsC, IsCi] at h <;>
      (try casesm* _ ∨ _, _ ∧ _, Exists _) <;> subst_vars <;> simp

/-- `good_step` for the frames of group 0 (`home`, `route`). -/
theorem good_step0 (N Δ : ℕ) (v : NView) (m : Mem) (f : Fr) (hf : grp f = 0)
    (hg : Good (f :: m.stk)) : Good (resMem (step1 N Δ v m f)).stk := by
  cases f <;> simp only [grp] at hf <;> (try exact absurd hf (by decide)) <;>
    simp only [Good, Ctx, HomeCtx, RouteCtx, IsW, IsT, IsC] at hg <;>
    (try casesm* _ ∨ _, _ ∧ _, Exists _) <;> subst_vars <;>
    simp only [step1] <;>
    repeat' split
  all_goals simp_all [resMem, push, Good, Ctx, HomeCtx, RouteCtx, IsW, IsX, IsT, IsC]

/-- `good_step` for the frames of group 1 (Grab-Token `grab0`–`grab3`, Wake-Up `wk0`, `wk1`). -/
theorem good_step1 (N Δ : ℕ) (v : NView) (m : Mem) (f : Fr) (hf : grp f = 1)
    (hg : Good (f :: m.stk)) : Good (resMem (step1 N Δ v m f)).stk := by
  cases f <;> simp only [grp] at hf <;> (try exact absurd hf (by decide)) <;>
    simp only [Good, Ctx, IsW, IsX, IsT, IsC] at hg <;>
    (try casesm* _ ∨ _, _ ∧ _, Exists _) <;> subst_vars <;>
    simp only [step1] <;>
    repeat' split
  all_goals simp_all [resMem, push, Good, Ctx, HomeCtx, RouteCtx, IsW, IsX, IsT, IsC]

/-- `good_step` for the frames of group 2 (cautious step, `scan`, Initialize, `mainLoop`, `r4fin`,
`exStart`, `bChk`). -/
theorem good_step2 (N Δ : ℕ) (v : NView) (m : Mem) (f : Fr) (hf : grp f = 2)
    (hg : Good (f :: m.stk)) : Good (resMem (step1 N Δ v m f)).stk := by
  cases f <;> simp only [grp] at hf <;> (try exact absurd hf (by decide)) <;>
    simp only [Good, Ctx, IsC, IsCi] at hg <;>
    (try casesm* _ ∨ _, _ ∧ _, Exists _) <;> subst_vars <;>
    simp only [step1, Bool.false_eq_true, ↓reduceIte] <;>
    repeat' split
  all_goals simp_all [resMem, push, Good, Ctx, HomeCtx, RouteCtx, IsW, IsT, IsC, IsCi]

/-- `good_step` for the remaining frames (group 3: Explore, β walk, Verify, Suspend, R4). -/
theorem good_step3 (N Δ : ℕ) (v : NView) (m : Mem) (f : Fr) (hf : grp f = 3)
    (hg : Good (f :: m.stk)) : Good (resMem (step1 N Δ v m f)).stk := by
  cases f <;> simp only [grp] at hf <;> (try exact absurd hf (by decide)) <;>
    simp only [Good, Ctx] at hg <;>
    (try casesm* _ ∨ _, _ ∧ _, Exists _) <;> subst_vars <;>
    simp only [step1, Bool.false_eq_true, ↓reduceIte] <;>
    repeat' split
  all_goals simp_all [resMem, push, Good, Ctx, HomeCtx, RouteCtx, IsW, IsX, IsT, IsC, IsCi, addNode,
    addQuasi]

/-- The stack invariant is kept by every frame, whatever the memory and the view. -/
theorem good_step (N Δ : ℕ) (v : NView) (m : Mem) (f : Fr) (hg : Good (f :: m.stk)) :
    Good (resMem (step1 N Δ v m f)).stk := by
  have : grp f = 0 ∨ grp f = 1 ∨ grp f = 2 ∨ grp f = 3 := by
    cases f <;> simp [grp]
  rcases this with h | h | h | h
  · exact good_step0 N Δ v m f h hg
  · exact good_step1 N Δ v m f h hg
  · exact good_step2 N Δ v m f h hg
  · exact good_step3 N Δ v m f h hg

/-! ## From the invariant to the interpreter -/

/-- `exec` with any fuel keeps the stack invariant (by `good_step` at every frame). -/
theorem good_exec (N Δ : ℕ) (v : NView) :
    ∀ (n : ℕ) (m : Mem), Good m.stk → Good (resMem (exec N Δ v n m)).stk
  | 0, m, hg => hg
  | n + 1, m, hg => by
    rw [exec]
    split
    · exact hg
    · rename_i fr rest hstk
      have hg' : Good (fr :: ({ m with stk := rest } : Mem).stk) := hstk ▸ hg
      have hstep := good_step N Δ v { m with stk := rest } fr hg'
      split
      · rename_i m' heq
        rw [heq] at hstep
        exact good_exec N Δ v n m' hstep
      · exact hstep

/-- From a good stack whose rank is below `n`, the interpreter stops within `n` frames: the rank
drops at each control step (`rank_ctl`) and `Good` excludes the empty stack. -/
theorem stops_of_rank (N Δ : ℕ) (v : NView) :
    ∀ (n : ℕ) (m : Mem), Good m.stk → rank v (bOf m) m.stk < n → ExecStops N Δ v n m :=
  Shared.StopsOfRank.stops_of_rank_gen N Δ v Good (ExecStops N Δ v) (fun h => h)
    (fun m m' f hg heq => by
      have h := good_step N Δ v m f hg
      rw [heq] at h
      exact h)
    (fun n m fr rest hstk h => by
      rw [ExecStops]
      split
      · rename_i hnil; rw [hstk] at hnil; exact absurd hnil (List.cons_ne_nil _ _)
      · rename_i fr' rest' hstk'
        rw [hstk] at hstk'
        obtain ⟨rfl, rfl⟩ := List.cons.inj hstk'
        split
        · rename_i m' heq; exact h m' heq
        · trivial)


/-- The automatic trigger of rule R4 (p. 35) keeps the stack invariant: it either keeps the stack or
replaces it by `[r4go _, r4fin]`. -/
theorem good_r4auto (v : NView) (m : Mem) (hg : Good m.stk) : Good (r4auto v m).stk := by
  unfold r4auto
  split
  · simp [Good, Ctx]
  · exact hg

/-- From a memory with a good stack, the interpreter stops within 256 frames. -/
theorem stops_of_good (N Δ : ℕ) (v : NView) (m : Mem) (hg : Good m.stk) :
    ExecStops N Δ v 256 (r4auto v (arrive v m)) := by
  have hg' : Good (r4auto v (arrive v m)).stk := good_r4auto v _ (by rw [arrive_stk]; exact hg)
  apply stops_of_rank N Δ v 256 _ hg'
  have h1 := rank_le v (bOf (r4auto v (arrive v m))) (r4auto v (arrive v m)).stk
  have h2 := good_length _ hg'
  omega

/-! ## The invariant on reachable configurations -/

/-- Every memory a state decodes to has a good stack. -/
def GoodState (s : ℕ) : Prop := ∀ m0 : Mem, Encodable.decode (α := Mem) s = some m0 → Good m0.stk

/-- The code of a memory with a good stack is a good state. -/
theorem goodState_encode (m : Mem) (hg : Good m.stk) : GoodState (Encodable.encode m) := by
  intro m0 h
  rw [Encodable.encodek] at h
  cases h
  exact hg

/-- One step of the core rule keeps good states (an undecodable state is returned unchanged). -/
theorem coreRule_good (N Δ s : ℕ) (u : NView) (hs : GoodState s) :
    GoodState (coreRule N Δ s u).state := by
  unfold coreRule
  split
  · exact hs
  · rename_i m0 hm0
    have hg : Good (r4auto u (arrive u m0)).stk :=
      good_r4auto u _ (by rw [arrive_stk]; exact hs m0 hm0)
    have he := good_exec N Δ u 256 _ hg
    split
    · rename_i o a wf m' heq
      rw [heq] at he
      split
      · exact goodState_encode _ he
      · split
        · exact goodState_encode _ he
        · exact goodState_encode _ he
    · rename_i g m' heq
      rw [heq] at he
      exact goodState_encode _ he
    · rename_i m' heq
      rw [heq] at he
      exact goodState_encode _ he

/-- The rule of `dobrevProtocol` keeps good states; when the legality guard fires the old state is
kept. -/
theorem dobrev_rule_good (w : GraphInst) (s : ℕ) (v : LocalView w.D) (hs : GoodState s) :
    GoodState ((dobrevProtocol w).rule s v).state := by
  change GoodState (genRule w.n (delta w) w.D s v).state
  unfold genRule TokensProtocolImplementation.guard
  split
  · exact coreRule_good w.n (delta w) s (forget v) hs
  · exact hs

/-- **The invariant on reachable configurations**: every agent state of a `Reachable`
configuration is good (induction on `Reachable`, as in `dobrev_states_coded`). -/
theorem dobrev_states_good (w : GraphInst) {k : ℕ} (b : Fin w.n) {c : Configuration w k}
    (h : Reachable b (dobrevProtocol w) c) : ∀ i, GoodState (c.agents.state i) := by
  induction h with
  | initial =>
    intro i
    exact goodState_encode mem0 (by simp [mem0, Good, Ctx])
  | @next c _ i _ _ hs ih =>
    cases hs with
    | delay => exact ih
    | node _ r en hc ht =>
      intro j
      rw [compute_state]
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact dobrev_rule_good w _ _ (ih j)
      · rw [Function.update_of_ne hj]; exact ih j
    | arrival _ p tail transit fifo safe r hc ht =>
      intro j
      rw [compute_state]
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]
        exact dobrev_rule_good w _ _ (by rw [delivered_state]; exact ih j)
      · rw [Function.update_of_ne hj, delivered_state]; exact ih j
    | death i p tail transit fifo black =>
      intro j
      show GoodState ((delivered c b i p).agents.state j)
      rw [delivered_state]; exact ih j

/-- **The interpreter stops within 256 frames** on every reachable configuration, at node steps
and at arrivals. -/
theorem dobrev_exec_stops (w : GraphInst) (b : Fin w.n) (_hb : b ≠ w.h)
    {c : Configuration w (delta w + 1)} (h : Reachable b (dobrevProtocol w) c) :
    (∀ i, Enabled c i → ∀ m0 : Mem,
      Encodable.decode (α := Mem) (c.agents.state i) = some m0 →
      ExecStops w.n (delta w) (forget (localView c i)) 256
        (r4auto (forget (localView c i)) (arrive (forget (localView c i)) m0))) ∧
    (∀ i p tail, c.agents.status i = .transit p → c.queue (c.agents.pos i, p) = i :: tail →
      w.G.nbr (c.agents.pos i) p ≠ b → ∀ m0 : Mem,
      Encodable.decode (α := Mem) ((delivered c b i p).agents.state i) = some m0 →
      ExecStops w.n (delta w) (forget (localView (delivered c b i p) i)) 256
        (r4auto (forget (localView (delivered c b i p) i))
          (arrive (forget (localView (delivered c b i p) i)) m0))) := by
  have hG := dobrev_states_good w b h
  refine ⟨fun i _ m0 hm0 => stops_of_good _ _ _ m0 (hG i m0 hm0), ?_⟩
  intro i p tail _ _ _ m0 hm0
  rw [delivered_state] at hm0
  exact stops_of_good _ _ _ m0 (hG i m0 hm0)

end MobilityMatters.Survey.BlackHoleSearch.TokensInterpreterGoodIni

namespace MobilityMatters.Survey.BlackHoleSearch.TokensInterpreterGoodIni
open TokensProtocolImplementation
/-! Strategy-17 checks: the strengthened grammar excludes the counterexample stacks. -/
-- #3232 (not_frameOK_cs2): cs2 0 true over [bChk 2, mainLoop]
example : ¬ Good [.cs2 0 true, .bChk 2, .mainLoop] := by simp [Good, Ctx, IsCi]
-- #3261 (not_stepPres_home, not_stepPres_home_cs0)
example : ¬ Good [.home] := by simp [Good, Ctx, HomeCtx]
example : ¬ Good [.home, .cs0 5 false, .mainLoop] := by simp [Good, Ctx, HomeCtx]
-- #3332 (step1_good_main_false): [scan 0 true false, r4fin]
example : ¬ Good [.scan 0 true false, .r4fin] := by simp [Good, Ctx]
-- #3337 (coreRule_explore_rank_false): [wk0, exCand, mainLoop]
example : ¬ Good [.wk0, .exCand, .mainLoop] := by simp [Good, Ctx, IsW, IsT]
end MobilityMatters.Survey.BlackHoleSearch.TokensInterpreterGoodIni

