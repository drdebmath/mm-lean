module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFaithful
public import MobilityMatters.Survey.BlackHoleSearch.TokensInterpreterGoodIni

@[expose] public section

/-!
# The R-G stack grammar for `dobrevProtocolF`: the interpreter `execF` always stops (hub #3364 split)

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013): computational step (p. 31), Alg. 1–7
(pp. 32–37), R4 (p. 35). Protocol `TokensProtocolFaithful.dobrevProtocolF` (accepted #3354).
The accepted grammar `TokensInterpreterGoodIni.Good` (#3352) for the accepted `step1`/`r4auto`,
re-proved for `step1F` (differs at `grab3`, `r4go`: R-A) and `r4autoF` (`inhibitF`: R-6').
Needed so that `abort` is never left set between steps (`TokensFMovesInv.AgOKB`).

Proof: `step1F` pushes exactly the frames of `step1` (R-A changes only the storeroom flags
`sr1`/`sr2`, which neither `Good` nor the rank of #3352 reads), so `good_step` and `rank_ctl`
of #3352 transfer frame by frame (`resMem_step1F_stk`, `ctl_of_step1F`); `r4autoF` pushes the
same R4 frames as `r4auto`.

| source | Lean name | status |
|---|---|---|
| `execF` stops before its fuel runs out | `ExecStopsF` | DEFINED |
| R-A touches only `sr1`/`sr2`: `step1F` has the stack of `step1`; its control steps are control steps of `step1` | `resMem_step1F_stk`, `ctl_of_step1F` | PROVED |
| `step1F` keeps the grammar; its control rank drops | `good_stepF`, `rank_ctlF` | PROVED |
| `execF` keeps the grammar for every fuel | `good_execF` | PROVED |
| rank below the fuel ⇒ `execF` stops | `stopsF_of_rank` | PROVED |
| R4 trigger keeps the grammar | `goodF_r4auto` | PROVED |
| a good stack stops within 256 frames | `execF_stops_of_good` | PROVED |
| the core rule and the guarded rule keep `GoodState` | `coreRuleF_good`, `dobrevF_rule_good` | PROVED |
| every reachable agent state has a good stack | `dobrevF_states_good` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensFGood
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolFaithful TokensInterpreterGoodIni

/-- `execF` with this fuel reaches an atomic step (`.act` or `.fin`) before the fuel runs out. -/
def ExecStopsF (N Δ : ℕ) (v : NView) : ℕ → Mem → Prop
  | 0, _ => False
  | f + 1, m =>
    match m.stk with
    | [] => False
    | fr :: rest =>
      match step1F N Δ v { m with stk := rest } fr with
      | .ctl m' => ExecStopsF N Δ v f m'
      | _ => True

/-- R-A changes only the storeroom flags: `step1F` leaves the stack of `step1`. -/
theorem resMem_step1F_stk (N Δ : ℕ) (v : NView) (m : Mem) (f : Fr) :
    (resMem (step1F N Δ v m f)).stk = (resMem (step1 N Δ v m f)).stk := by
  cases f
  case grab3 =>
    simp only [step1F, step1]
    split_ifs <;> rfl
  case r4go wake =>
    simp only [step1F, step1]
    split_ifs <;> rfl
  all_goals rfl

/-- A control step of `step1F` is a control step of `step1` with the same stack and Explore
record. -/
theorem ctl_of_step1F (N Δ : ℕ) (v : NView) (m m' : Mem) (f : Fr)
    (h : step1F N Δ v m f = .ctl m') :
    ∃ m1, step1 N Δ v m f = .ctl m1 ∧ m1.stk = m'.stk ∧ m1.ex = m'.ex := by
  cases f
  case grab3 =>
    revert h
    simp only [step1F]
    split_ifs <;> simp
  case r4go wake =>
    revert h
    simp only [step1F, step1]
    split_ifs <;> intro h <;> cases h <;> exact ⟨_, rfl, rfl, rfl⟩
  all_goals exact ⟨m', h, rfl, rfl⟩

/-- The grammar is kept by every frame of `step1F`. -/
theorem good_stepF (N Δ : ℕ) (v : NView) (m : Mem) (f : Fr) (hg : Good (f :: m.stk)) :
    Good (resMem (step1F N Δ v m f)).stk := by
  rw [resMem_step1F_stk]
  exact good_step N Δ v m f hg

/-- The control rank of #3352 drops at every control step of `step1F`. -/
theorem rank_ctlF (N Δ : ℕ) (v : NView) (m m' : Mem) (f : Fr) (h : step1F N Δ v m f = .ctl m') :
    rank v (bOf m') m'.stk < rank v (bOf m) (f :: m.stk) := by
  obtain ⟨m1, h1, hs, he⟩ := ctl_of_step1F N Δ v m m' f h
  have hlt := rank_ctl N Δ v m m1 f h1
  have hb : bOf m' = bOf m1 := by simp only [bOf, he]
  rw [hb, ← hs]
  exact hlt

/-- The grammar is kept by the whole interpreter: for every fuel `n` and every memory `m` with
`Good m.stk`, the memory of `execF N Δ v n m` again has a good stack. Induction on the fuel: fuel
0 and the empty stack return `m` itself; otherwise the top frame is run by `step1F` on the rest
(`good_stepF`), and a `.ctl` result recurses with one fuel less. The `execF` analogue of
`good_exec` of #3352; used by `coreRuleF_good`. -/
theorem good_execF (N Δ : ℕ) (v : NView) :
    ∀ (n : ℕ) (m : Mem), Good m.stk → Good (resMem (execF N Δ v n m)).stk
  | 0, m, hg => hg
  | n + 1, m, hg => by
    rw [execF]
    split
    · exact hg
    · rename_i fr rest hstk
      have hg' : Good (fr :: ({ m with stk := rest } : Mem).stk) := hstk ▸ hg
      have hstep := good_stepF N Δ v { m with stk := rest } fr hg'
      split
      · rename_i m' heq
        rw [heq] at hstep
        exact good_execF N Δ v n m' hstep
      · exact hstep

/-- Termination by rank: if `Good m.stk` and the control rank `rank v (bOf m) m.stk` is below the
fuel `n`, then `ExecStopsF N Δ v n m` (an `.act` or `.fin` result before the fuel runs out). The
empty stack is excluded by `Good`; at each `.ctl` step the stack stays good (`good_stepF`) and the
rank drops strictly (`rank_ctlF`; popping the top frame does not change `bOf`), so one unit of
fuel is spent per unit of rank. The `execF` analogue of `stops_of_rank` of #3352; used by
`execF_stops_of_good`. -/
theorem stopsF_of_rank (N Δ : ℕ) (v : NView) :
    ∀ (n : ℕ) (m : Mem), Good m.stk → rank v (bOf m) m.stk < n → ExecStopsF N Δ v n m
  | 0, _, _, hr => absurd hr (Nat.not_lt_zero _)
  | n + 1, m, hg, hr => by
    rw [ExecStopsF]
    split
    · rename_i hstk; rw [hstk] at hg; exact hg.elim
    · rename_i fr rest hstk
      have hg' : Good (fr :: ({ m with stk := rest } : Mem).stk) := hstk ▸ hg
      split
      · rename_i m' heq
        have hstep := good_stepF N Δ v { m with stk := rest } fr hg'
        rw [heq] at hstep
        have hlt := rank_ctlF N Δ v { m with stk := rest } m' fr heq
        have hb : bOf ({ m with stk := rest } : Mem) = bOf m := rfl
        rw [hb] at hlt
        rw [hstk] at hr
        exact stopsF_of_rank N Δ v n m' hstep (by simp only at hlt; omega)
      · trivial

/-- The automatic R4 trigger of `dobrevProtocolF` keeps the grammar. -/
theorem goodF_r4auto (v : NView) (m : Mem) (hg : Good m.stk) : Good (r4autoF v m).stk := by
  unfold r4autoF
  split
  · simp [Good, Ctx]
  · exact hg

/-- From a good stack, `execF` stops within 256 frames. -/
theorem execF_stops_of_good (N Δ : ℕ) (v : NView) (m : Mem) (hg : Good m.stk) :
    ExecStopsF N Δ v 256 m := by
  apply stopsF_of_rank N Δ v 256 m hg
  have h1 := rank_le v (bOf m) m.stk
  have h2 := good_length _ hg
  omega

/-- One application of the core rule keeps `GoodState`. If the state does not decode, the state is
returned unchanged; otherwise `arrive` keeps the stack (`arrive_stk`), the R4 trigger keeps the
grammar (`goodF_r4auto`), `execF` with fuel 256 keeps it (`good_execF`), and every reply branch
(`.wait`, a legal or illegal `.go p`, `.fin`, `.ctl`) encodes the result memory, at most with
`pending` changed, which leaves the stack (`goodState_encode`). -/
theorem coreRuleF_good (N Δ s : ℕ) (u : NView) (hs : GoodState s) :
    GoodState (coreRuleF N Δ s u).state := by
  unfold coreRuleF
  split
  · exact hs
  · rename_i m0 hm0
    have hg : Good (r4autoF u (arrive u m0)).stk :=
      goodF_r4auto u _ (by rw [arrive_stk]; exact hs m0 hm0)
    have he := good_execF N Δ u 256 _ hg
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

/-- The rule of `dobrevProtocolF` keeps `GoodState`: when the legality guard passes, the new state
is that of `coreRuleF` (`coreRuleF_good`); when it refuses, the agent keeps its old state `s`.
The step case of `dobrevF_states_good`. -/
theorem dobrevF_rule_good (w : GraphInst) (s : ℕ) (v : LocalView w.D) (hs : GoodState s) :
    GoodState ((dobrevProtocolF w).rule s v).state := by
  change GoodState (genRuleF w.n (delta w) w.D s v).state
  unfold genRuleF TokensProtocolImplementation.guard
  split
  · exact coreRuleF_good w.n (delta w) s (forget v) hs
  · exact hs

/-- Every agent state of a reachable configuration of `dobrevProtocolF` decodes only to memories
with a good stack. -/
theorem dobrevF_states_good (w : GraphInst) {k : ℕ} (b : Fin w.n) {c : Configuration w k}
    (h : Reachable b (dobrevProtocolF w) c) : ∀ i, GoodState (c.agents.state i) := by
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
      · subst hj; rw [Function.update_self]; exact dobrevF_rule_good w _ _ (ih j)
      · rw [Function.update_of_ne hj]; exact ih j
    | arrival _ p tail transit fifo safe r hc ht =>
      intro j
      rw [compute_state]
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]
        exact dobrevF_rule_good w _ _ (by rw [delivered_state]; exact ih j)
      · rw [Function.update_of_ne hj, delivered_state]; exact ih j
    | death i p tail transit fifo black =>
      intro j
      show GoodState ((delivered c b i p).agents.state j)
      rw [delivered_state]; exact ih j

end MobilityMatters.Survey.BlackHoleSearch.TokensFGood
