module

public import MobilityMatters.Survey.GatheringGraphs.FaultBudget.WeakKnown.Safety
public import MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows
public import MobilityMatters.Survey.GatheringGraphs.FaultBudget.SizeTestRun

@[expose] public section

/-!
# Weak Byzantine gathering, unknown size: Theorem 3.10 of [Dieudonne2014Mischief] (hub task #7075)

This file proves `dieudonne310StrictTime` of `Survey/GatheringGraphs/FaultBudgetRows.lean` as stated there.

**Source.** [Dieudonne2014Mischief] (D14), Theorem 3.10 (p. 1:14): in a graph of unknown size `n` with at most
`f` weakly Byzantine agents, `f` known, and at least `f + 2` good agents, one deterministic algorithm gathers
all good agents, which declare and stop, in a time polynomial in `n` and `|λ|`; `λ` is the largest label of a
good agent. The model is that of p. 1:3; a label has the length of its binary representation (p. 1:7).

**The algorithm is ours, not the source's** (contract approved on #7075, 25 Dec 2026). Claim 1 of the printed
proof (p. 1:14, fewer than `2n^2 + n` interruptions) is not proved by its argument: it repeats that of Lemma
3.4 (p. 1:9), which is false (`BlacklistCounterexample.lean`, #7079), and all time bounds of the printed
proof rest on it. The theorem is not refuted. The printed algorithm Weak-Byz-Unknown-Size (pp. 1:12-1:15) is
NOT FORMALISED.

**The rule** `dec f`. The agent works in stages `i = 0, 1, …` with the guess `N = guess i = 2 ^ 2 ^ i`.
* Stage `i` starts at own clock `Tm i`, wherever the agent is. In it the agent plays the gathering rule of
  `WeakKnown/Rule.lean` (#7076) with the parameters `par i`: size bound `N`, label length `N`, clock difference
  `D = Tm i + X(N)`, where `X(N)` is the length of EXPLO, and tails of `testLen N` rounds.
* In the tail of each phase the agents at a node play the size test of `SizeTestRun.lean` (#7087): the agents
  that begin it together are its members, and at least `f + 1` of them are the token of the one that explores.
* At the end of the test the agent stops if its gap decision at the end of the phase was true and at least
  `f + 1` members at its node show success (`StopNow`). It is then frozen.
* A state shows its test by `view`: only a test that fits the tail counter and ends before the stage does.

**Proof** (names U1 to U8 of the contract). `H` is the set of nonfaulty agents, `n` the size.
* U1 to U3 are in `SizeTestRun.lean`: `f + 1` success reports give `n ≤ N`, whatever the stages of the others.
* U4. In a stage with `n ≤ N` the first agent of `H` to wake up walks EXPLO(`N`), so the wake-ups of `H` are at
  most `D` rounds apart (`all_awake`, `stg_of`), and the stage is a `Setting` of the gathering rule
  (`Stg.setting`). Let `b` be the first agent of `H` that declares. Its test began in a round `t0` after the last
  slot of a phase (`backtest`, `born`). By L3 (`safetyStatement`) all of `H` ended this slot in the same round
  at the same node with the same gap decision (`tail_together`), so all of `H` are members of one test
  (`Stg.enter_all`). At its end all are at its node again and count the same reports (`test_end`): all
  declare in one round (`together`).
* U5. Let `N` be at least `n` and the label length of some `g` in `H`. In some phase the label of `g` is the
  only matching one (`iso_phase`), so the gap decision of `g` is true at its end. All of `H`, at least `f + 2`
  agents, enter the test, and the test is exact. So somebody declares before the stage ends (`progress`).
* U6. A stage multiplies the elapsed time by at most `N ^ e` (`nextT_le`), and the product of all earlier
  guesses is less than `N`, so the first sufficient stage ends by `(max n |λ| + 2) ^ E` (`stage_time`).
* U7. The next state reads the labels at the node and a few yes/no answers (`dec_capped`), and the common stop
  comes at an age that depends on the instance only, so the register is bounded.

**Points of the ruling on #7075.** At most `n` agents are in a test because the starts are distinct
(`weak_start_injective`, `team_le`). No common stage is assumed for `f + 1` reports to give `n ≤ N`. The gap
decision is taken at the start of the tail and stored; `Stg.enter_all` shows that it is common, and `test_end`
that all are together again at the end of the tail.

| Source | Lean name | Status, with every hypothesis |
| --- | --- | --- |
| D14 Thm 3.10 (p. 1:14), simultaneous stop, polynomial time | `dieudonne310_strictTime : dieudonne310StrictTime` | PROVED by another algorithm; no hypothesis |
| D14 Thm 3.10 (p. 1:14), time of the model | `dieudonne310_time : dieudonne310Time` | PROVED, from `dieudonne310_strictTime` |
| the algorithm (ours) | `Tm`, `par`, `Ust`, `view`, `StopNow`, `dec`, `progU` | DEFINED |
| the rule plays the gathering rule and hosts the size test (ours) | `dec_plays`, `dec_hosts` | PROVED |
| U4, common start of a stage (ours) | `all_awake`, `stg_of` | PROVED; `R`, `hc`, `n ≤ guess i`, a woken nonfaulty agent, nobody has declared up to `D` rounds after it starts the stage |
| U4, all enter one size test (ours) | `tail_together`, `Stg.enter_all` | PROVED; `tail_together`: `Close`, all nonfaulty agents `Live t`, `b` ends a phase with a true decision; `enter_all`: `Stg e F i`, `R`, `hc`, `hinj`, `n ≤ guess i`, team `≤ n`, nobody has declared, and the same for `b` in stage `i` |
| U3, U4, common stop (ours) | `test_end`, `together` | PROVED; `R`, `hinj`; `test_end`: the agent entered the test with a true gap decision; `together`: also `hc`, team `≤ n`, `b` is the first to declare |
| end of a phase, and `last = 0` in an isolating phase (ours) | `win_of_last`, `Phase.next_first`, `enter_mode_ne`, `Setting.own_last` | PROVED in `WeakKnown/Safety.lean`; shared with `WeakKnown.lean` (#7072) |
| L1 in one stage (ours) | `iso_phase` | PROVED; distinct labels, team `≤ N`, label length `≤ s₀`, `s₀ ≥ 1` |
| U5, progress (ours) | `tail_entry`, `progress` | PROVED; `tail_entry`: nonfaulty, `Live`; `progress`: `R`, `hc`, `hinj`, team `≤ n`, at least `f + 2` good agents, `n ≤ guess i`, label length of a nonfaulty `g` at most `guess i` |
| U4, U5 with the time (ours) | `common_stop` | PROVED; hypotheses of `progress` |
| U6, the length of the stages (ours) | `nextT_le`, `stage_time` | PROVED; `nextT_le`: guess at least `2` |
| U7, bounded register (ours) | `dec_capped`, and in `dieudonne310_strictTime` | PROVED |
| D14 Claims 1 and 2 (p. 1:14), Def. 3.9 (p. 1:13), printed algorithm (pp. 1:12-1:15) | none | NOT FORMALISED; Claim 1 is not proved by the printed argument |

`R`: `e` is an admitted wake run with at most `f` weakly Byzantine agents, set `F`. `hc`: the graph is connected.
`hinj`: the labels are distinct. In the last theorem all of them come from the model.

**Deviations** of the statement from the source are V2, V4 and V5 of `FaultBudgetRows.lean`: the register has to be
bounded (stronger), label `0` is admitted
(stronger), the agents know the port bound and see the arrival ports (weaker), and `f = 0` is outside. The
polynomial does not depend on `f`. **Not simulated**: the composed algorithm was not run; the simulations of
#7075 and #7076 are for its two parts.
-/

namespace MobilityMatters.Survey.GatheringGraphs.FaultBudget.WeakUnknown

open MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetModels
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows
open MobilityMatters.Survey.Rendezvous
open MobilityMatters.Survey.GatheringGraphs.FaultBudget.Shared
open MobilityMatters.Survey.GatheringGraphs.FaultBudget.WeakKnown
open SizeTest (guess two_le_guess turnLen turnLen_le total_time)
open SizeTestRun (Test testLen testStep reports Hosts Enters testSet lights)

/-! ## Preliminaries

Shared with `WeakKnown.lean`: `win_of_last`, `Phase.next_first`, `enter_mode_ne` and
`Setting.own_last` live in `WeakKnown/Safety.lean`, which this file already imports. -/

/-! ## A. The stages -/

/-- **The parameters of a stage** with guess `N` that starts at own clock `T`: the guess stands for the size
and for the label length, clocks differ by at most `T + X(N)`, and the tail of a phase holds one size test. -/
noncomputable def parOf (N T : ℕ) : Par := ⟨N, T + lenX N, testLen N, T, N, exploSeq N⟩

/-- the own clock at which the stage after `parOf N T` starts: the end of the last phase of the stage and
its size test, and some room -/
noncomputable def nextT (N T : ℕ) : ℕ :=
  (parOf N T).due (1 + stageLen N N) + N * (T + lenX N + 1) + testLen N + 2 * lenX N +
    2 * (T + lenX N) + 20

/-- **The own clock at which stage `i` starts.** -/
noncomputable def Tm : ℕ → ℕ
  | 0 => 0
  | i + 1 => nextT (guess i) (Tm i)

/-- the parameters of stage `i` -/
noncomputable def par (i : ℕ) : Par := parOf (guess i) (Tm i)

theorem Tm_succ (i : ℕ) : Tm (i + 1) = (par i).due (1 + stageLen (guess i) (guess i)) +
    guess i * ((par i).D + 1) + testLen (guess i) + 2 * (par i).X + 2 * (par i).D + 20 := rfl

theorem due_mono (P : Par) {σ σ' : ℕ} (h : σ ≤ σ') : P.due σ ≤ P.due σ' := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · have := P.due_le_due h; have := P.due_le_start σ; omega

/-- Every slot up to the end of the stage, with a size test after it, ends well before the next stage. -/
theorem room {i σ : ℕ} (h : σ ≤ 1 + stageLen (guess i) (guess i)) :
    (par i).due σ + guess i * ((par i).D + 1) + testLen (guess i) + 2 * (par i).X + 2 * (par i).D + 20 ≤
      Tm (i + 1) := by
  have := due_mono (par i) h
  rw [Tm_succ]; omega

theorem due_ge (P : Par) {σ : ℕ} (h : 1 ≤ σ) : P.T + P.L ≤ P.due σ := by
  have h1 := P.due_le_due (show 0 < σ by omega)
  have h2 := P.T_le_start 0
  omega

theorem Tm_lt (i : ℕ) : Tm i + (par i).L + (par i).D + (par i).X + 20 < Tm (i + 1) + 1 := by
  have h1 := room (i := i) (σ := 1) (Nat.le_add_right _ _)
  have h2 := due_ge (par i) le_rfl
  have h3 : (par i).T = Tm i := rfl
  omega

theorem D_eq (i : ℕ) : (par i).D = Tm i + (par i).X := rfl

theorem D_lt_L (P : Par) : P.D + 2 * P.X + 5 < P.L + 1 := by have := P.slot_fits; omega

theorem Tm_strictMono : StrictMono Tm := strictMono_nat_of_lt_succ fun i => by have := Tm_lt i; omega

/-- A clock value lies in one stage only. -/
theorem stage_unique {i j c : ℕ} (h1 : Tm i ≤ c) (h2 : c < Tm (i + 1)) (h3 : Tm j ≤ c)
    (h4 : c < Tm (j + 1)) : i = j := by
  have a := Tm_strictMono.lt_iff_lt.1 (h1.trans_lt h4)
  have b := Tm_strictMono.lt_iff_lt.1 (h3.trans_lt h2)
  omega

/-! ### The length of a stage is polynomial in the guess -/

/-- **One stage** multiplies the elapsed time by at most a power of its guess; the exponent depends on EXPLO
only. -/
theorem nextT_le : ∃ e, ∀ N T, 2 ≤ N → nextT N T + 1 ≤ N ^ e * (T + 1) := by
  refine ⟨35 + (exploC + 13), fun N T hN => ?_⟩
  have h1 : 1 ≤ N := by omega
  have pw : ∀ {a b : ℕ}, a ≤ b → N ^ a ≤ N ^ b := fun h => Nat.pow_le_pow_right h1 h
  have p2 : ∀ k, 2 ^ k ≤ N ^ k := fun k => Nat.pow_le_pow_left hN k
  have hN1 : N + 1 ≤ N ^ 2 := by nlinarith
  -- the length of EXPLO
  have hX : lenX N + 1 ≤ N ^ (exploC + 13) := by
    have a1 : lenX N = exploC * (N + 1) ^ 6 := exploSeq_isUXS.2.1 N
    have a2 : exploC ≤ N ^ exploC := Nat.lt_two_pow_self.le.trans (p2 _)
    have a3 : (N + 1) ^ 6 ≤ N ^ 12 := (Nat.pow_le_pow_left hN1 6).trans (by rw [← pow_mul])
    have a4 : lenX N ≤ N ^ (exploC + 12) := by rw [a1, pow_add]; exact Nat.mul_le_mul a2 a3
    have a5 : 1 ≤ N ^ (exploC + 12) := Nat.one_le_pow _ _ h1
    have a6 : N ^ (exploC + 13) = N ^ (exploC + 12) * N := pow_succ _ _
    have a7 := Nat.mul_le_mul_left (N ^ (exploC + 12)) hN
    omega
  set M := N ^ (exploC + 13) with hM
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ h1
  set B := (T + 1) * M with hB
  have hTB : T + 1 ≤ B := Nat.le_mul_of_pos_right _ hM1
  have hMB : M ≤ B := Nat.le_mul_of_pos_left _ (Nat.succ_pos T)
  have hD : T + lenX N + 1 ≤ B := by
    have : (T + 1) * (lenX N + 1) ≤ B := Nat.mul_le_mul_left _ hX
    nlinarith
  -- the length of a slot
  have hL : (parOf N T).L ≤ N ^ 4 * B := by
    have a1 : (parOf N T).L = N * (T + lenX N + 1) + (T + lenX N) + 3 * (lenX N + 1) + 5 := rfl
    have a2 := Nat.mul_le_mul_left N hD
    have a3 : N + 9 ≤ N ^ 4 := by
      have : 8 * N ≤ N ^ 4 := (Nat.mul_le_mul_right N (p2 3)).trans (pow_succ N 3).ge
      omega
    have a4 := Nat.mul_le_mul_right B a3
    rw [Nat.add_mul] at a4
    omega
  -- the number of slots
  have hS : stageLen N N ≤ N ^ 21 := by
    refine (stageLen_le (A := N + 1) le_rfl (Nat.le_succ N)).trans ?_
    calc 112 * (N + 1) ^ 7 ≤ N ^ 7 * (N ^ 2) ^ 7 :=
          Nat.mul_le_mul ((by norm_num : 112 ≤ 2 ^ 7).trans (p2 7)) (Nat.pow_le_pow_left hN1 7)
      _ = N ^ 21 := by ring
  have hS1 : 1 + stageLen N N ≤ N ^ 22 := by
    have a1 : N ^ 22 = N ^ 21 * N := pow_succ _ _
    have a2 := Nat.mul_le_mul_left (N ^ 21) hN
    have a3 : 1 ≤ N ^ 21 := Nat.one_le_pow _ _ h1
    omega
  -- the length of the size test
  have hE : testLen N ≤ N ^ 9 := by
    have a1 : N * turnLen N ≤ N * (8 * N ^ 4) := Nat.mul_le_mul_left N (turnLen_le N)
    have a2 : N * (8 * N ^ 4) ≤ N ^ 8 := by
      calc N * (8 * N ^ 4) = 2 ^ 3 * N ^ 5 := by ring
        _ ≤ N ^ 3 * N ^ 5 := Nat.mul_le_mul_right _ (p2 3)
        _ = N ^ 8 := by ring
    have a3 : N ^ 9 = N ^ 8 * N := pow_succ _ _
    have a4 := Nat.mul_le_mul_left (N ^ 8) hN
    have a5 : 1 ≤ N ^ 8 := Nat.one_le_pow _ _ h1
    unfold testLen; omega
  have hdue : (parOf N T).due (1 + stageLen N N) ≤
      T + (1 + stageLen N N) * (parOf N T).L + testLen N * stageLen N N := by
    refine (Par.due_stage (P := parOf N T) h1 h1 le_rfl).le.trans ?_
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))) _
  set Q := N ^ 30 * B with hQ
  have q0 : ∀ k ≤ 30, N ^ k * B ≤ Q := fun k hk => Nat.mul_le_mul_right B (pw hk)
  have qB : B ≤ Q := by have := q0 0 (by omega); rwa [pow_zero, Nat.one_mul] at this
  have b1 : (1 + stageLen N N) * (parOf N T).L ≤ Q := by
    refine (Nat.mul_le_mul hS1 hL).trans (le_trans (le_of_eq ?_) (q0 26 (by omega)))
    ring
  have hB1 : 1 ≤ B := by omega
  have b2 : testLen N * stageLen N N ≤ Q := by
    refine (Nat.mul_le_mul hE hS).trans ?_
    calc N ^ 9 * N ^ 21 = N ^ 30 * 1 := by ring
      _ ≤ Q := Nat.mul_le_mul_left _ hB1
  have b3 : N * (T + lenX N + 1) ≤ Q := by
    refine (Nat.mul_le_mul_left N hD).trans ?_
    have := q0 1 (by omega); rwa [pow_one] at this
  have b4 : testLen N ≤ Q := by
    refine hE.trans ?_
    calc N ^ 9 = N ^ 9 * 1 := (Nat.mul_one _).symm
      _ ≤ N ^ 9 * B := Nat.mul_le_mul_left _ hB1
      _ ≤ Q := q0 9 (by omega)
  have hfin : nextT N T + 1 ≤ 32 * Q := by unfold nextT; omega
  calc nextT N T + 1 ≤ 32 * Q := hfin
    _ ≤ N ^ 5 * Q := Nat.mul_le_mul_right _ ((by norm_num : 32 ≤ 2 ^ 5).trans (p2 5))
    _ = N ^ (35 + (exploC + 13)) * (T + 1) := by rw [hQ, hB, hM, pow_add]; ring

/-- **U6, the time**: some stage has a guess of at least `m` and ends by a polynomial in `m`. -/
theorem stage_time : ∃ e, ∀ m, ∃ i, m ≤ guess i ∧ Tm (i + 1) ≤ (m + 2) ^ e := by
  obtain ⟨e, he⟩ := nextT_le
  refine ⟨4 * e, fun m => ?_⟩
  obtain ⟨i, h1, -, h2⟩ := total_time (T := Tm) rfl (fun i => he _ _ (two_le_guess i)) m
  exact ⟨i, h1, h2⟩

/-! ## B. The state and the rule -/

/-- **The state**: the number of the stage, the state of the gathering rule, the size test, and whether the
agent has declared. -/
structure Ust where
  /-- the number of the stage -/
  stage : ℕ
  /-- the state of the rule of `WeakKnown/Rule.lean` -/
  st : St
  /-- the size test in the tail of a phase -/
  test : Option Test
  /-- the agent has declared and is frozen -/
  done : Bool

instance : Encodable Ust :=
  Encodable.ofLeftInverse (fun s => (s.stage, s.st, s.test, s.done))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩) fun _ => rfl

instance : Infinite Ust :=
  Infinite.of_injective (fun c : ℕ => (⟨c, St.init, none, false⟩ : Ust))
    fun _ _ h => congrArg Ust.stage h

instance : Denumerable Ust := Denumerable.ofEncodableOfInfinite Ust

/-- the state in which an agent starts stage `i` -/
noncomputable def startU (i : ℕ) : Ust := ⟨i, St.start (Tm i), none, false⟩

/-- the first state: the start of stage `0`, at own clock `0` -/
def initU : Ust := ⟨0, St.init, none, false⟩

theorem startU_zero : startU 0 = initU := rfl

/-- round `0` of the size test with guess `N` -/
def blank (N : ℕ) : Test := ⟨N, 0, 0, [], 0, SizeTest.init N⟩

/-- the test `u` is in progress in the state `s`: `s` is in round `u.r` of the tail of a phase of its stage,
and the test ends before the stage does -/
def Ok (s : Ust) (u : Test) : Prop :=
  s.done = false ∧ u.N = guess s.stage ∧ s.st.mode = .tail u.r ∧
    s.st.clock + (testLen u.N - u.r) < Tm (s.stage + 1) ∧ Tm s.stage + (par s.stage).L < s.st.clock ∧
    s.st.slot ≤ stageLen (guess s.stage) (guess s.stage)

open Classical in
/-- **The size test that a state shows.** -/
noncomputable def view (s : Ust) : Option Test :=
  match s.test with
  | none => none
  | some u => if Ok s u then some u else none

theorem view_iff {s : Ust} {u : Test} : view s = some u ↔ s.test = some u ∧ Ok s u := by
  unfold view
  rcases h : s.test with _ | x
  · simp
  · dsimp only
    split_ifs with h1
    · constructor
      · intro h2; cases h2; exact ⟨rfl, h1⟩
      · intro h2; exact h2.1
    · constructor
      · intro h2; cases h2
      · rintro ⟨h2, h3⟩; cases h2; exact absurd h3 h1

/-- outside a tail a state shows no test -/
theorem view_none {s : Ust} (h : ∀ k, s.st.mode ≠ .tail k) : view s = none := by
  rcases hv : view s with _ | u
  · rfl
  · exact absurd (view_iff.1 hv).2.2.2.1 (h _)

/-- **The stop condition**, read at the end of a size test: the gap decision at the end of the phase was
true, and at least `f + 1` agents of the test at the node show success. -/
def StopNow (f l : ℕ) (o : Multiset (Option ℕ × Ust)) (s : Ust) : Prop :=
  ∃ u, view s = some u ∧ u.r = testLen u.N ∧ s.st.agree = true ∧
    f + 1 ≤ reports u.S (((some l, s) ::ₘ o).map (Prod.map id view))

/-- the step of the gathering rule inside a state -/
noncomputable def inner (l D d : ℕ) (arr : Fin D → Fin D) (o : Multiset (Option ℕ × Ust)) (s : Ust) :
    St × AgentAct (Fin D) := rule (par s.stage) l D d arr (lift Ust.st o) s.st

open Classical in
/-- one round of a stage in which the agent does not stop: a test in progress is carried out, and a test
begins with the tail of a phase -/
noncomputable def goOn (f l D d : ℕ) (arr : Fin D → Fin D) (o : Multiset (Option ℕ × Ust)) (s : Ust) :
    Option Test × AgentAct (Fin D) :=
  match view s with
  | some u =>
    if u.r < testLen u.N then
      (some (testStep f l d arr (o.map (Prod.map id view)) u).1,
        (testStep f l d arr (o.map (Prod.map id view)) u).2)
    else (none, (inner l D d arr o s).2)
  | none => (if (inner l D d arr o s).1.mode = .tail 0 then some (blank (guess s.stage)) else none,
      (inner l D d arr o s).2)

open Classical in
/-- **The rule for unknown size.** In stage `i` the agent plays the gathering rule with the guess `guess i`
for the size and the label length; in the tail of every phase it takes part in a size test; it stops at the
end of a test if the gap decision was true and at least `f + 1` agents of the test show success. Stage
`i + 1` starts at own clock `Tm (i + 1)`, wherever the agent is. -/
noncomputable def dec (f : ℕ) : GroupRule Ust := fun l D d arr o s =>
  if s.done = true then (s, .stay)
  else if StopNow f l o s then (⟨s.stage, (inner l D d arr o s).1, none, true⟩, .stay)
  else if Tm (s.stage + 1) ≤ s.st.clock + 1 then (startU (s.stage + 1), .stay)
  else (⟨s.stage, (inner l D d arr o s).1, (goOn f l D d arr o s).1, false⟩, (goOn f l D d arr o s).2)

/-- **The program** for the fault budget `f`. -/
noncomputable def progU (f : ℕ) : GraphUniformProgram := groupProgram initU (dec f) Ust.done

section rule
variable {f l D d : ℕ} {arr : Fin D → Fin D} {o : Multiset (Option ℕ × Ust)} {s : Ust} {u : Test}

theorem dec_done (h : s.done = true) : dec f l D d arr o s = (s, .stay) := by
  unfold dec; exact ite_eq_left h

theorem dec_stop (h : s.done = false) (h1 : StopNow f l o s) :
    dec f l D d arr o s = (⟨s.stage, (inner l D d arr o s).1, none, true⟩, .stay) := by
  unfold dec; rw [ite_eq_right (by rw [h]; exact Bool.false_ne_true), ite_eq_left h1]

theorem dec_switch (h : s.done = false) (h1 : ¬ StopNow f l o s) (h2 : Tm (s.stage + 1) ≤ s.st.clock + 1) :
    dec f l D d arr o s = (startU (s.stage + 1), .stay) := by
  unfold dec; rw [ite_eq_right (by rw [h]; exact Bool.false_ne_true), ite_eq_right h1, ite_eq_left h2]

theorem dec_go (h : s.done = false) (h1 : ¬ StopNow f l o s) (h2 : s.st.clock + 1 < Tm (s.stage + 1)) :
    dec f l D d arr o s =
      (⟨s.stage, (inner l D d arr o s).1, (goOn f l D d arr o s).1, false⟩,
        (goOn f l D d arr o s).2) := by
  unfold dec
  rw [ite_eq_right (by rw [h]; exact Bool.false_ne_true), ite_eq_right h1, ite_eq_right (not_le.2 h2)]

theorem goOn_some (h : view s = some u) (h1 : u.r < testLen u.N) : goOn f l D d arr o s =
    (some (testStep f l d arr (o.map (Prod.map id view)) u).1,
      (testStep f l d arr (o.map (Prod.map id view)) u).2) := by
  unfold goOn; rw [h]; exact ite_eq_left h1

theorem goOn_none (h : view s = none) : goOn f l D d arr o s =
    (if (inner l D d arr o s).1.mode = .tail 0 then some (blank (guess s.stage)) else none,
      (inner l D d arr o s).2) := by
  unfold goOn; rw [h]

theorem not_stop (h : view s = none) : ¬ StopNow f l o s := by
  rintro ⟨u, h1, -⟩; rw [h] at h1; cases h1

/-- Before the end of its stage the gathering part changes by the gathering rule, even when it stops. -/
theorem dec_st (h : s.done = false) (h2 : s.st.clock + 1 < Tm (s.stage + 1)) :
    (dec f l D d arr o s).1.st = (inner l D d arr o s).1 ∧ (dec f l D d arr o s).1.stage = s.stage := by
  by_cases h1 : StopNow f l o s
  · rw [dec_stop h h1]; exact ⟨rfl, rfl⟩
  · rw [dec_go h h1 h2]; exact ⟨rfl, rfl⟩

/-- Outside a tail the agent acts by the gathering rule. -/
theorem dec_act (h : s.done = false) (h2 : s.st.clock + 1 < Tm (s.stage + 1))
    (hm : ∀ k, s.st.mode ≠ .tail k) : (dec f l D d arr o s).2 = (inner l D d arr o s).2 := by
  have hv := view_none hm
  rw [dec_go h (not_stop hv) h2, goOn_none hv]

theorem testStep_frame {a : ℕ} {o : Multiset (Option ℕ × Option Test)} :
    (testStep f a d arr o u).1.N = u.N ∧ (testStep f a d arr o u).1.r = u.r + 1 ∧
      (testStep f a d arr o u).1.key = u.key := by
  unfold testStep
  split_ifs with h
  · exact ⟨rfl, by rw [h], rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- In a tail that is not over the rule counts. -/
theorem inner_tail {k : ℕ} (hm : s.st.mode = .tail k) (hk : k < testLen (guess s.stage)) :
    inner l D d arr o s = ({ s.st with clock := s.st.clock + 1, mode := .tail (k + 1) }, .stay) := by
  unfold inner; rw [rule_tail hm]; exact ite_eq_left hk

/-- **The rule hosts the size test**, in every state. -/
theorem dec_hosts (f : ℕ) : Hosts f initU (dec f) view where
  init := rfl
  step := by
    intro l D d arr o s u hu hr
    obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := view_iff.1 hu
    have hns : ¬ StopNow f l o s := by
      rintro ⟨x, hx, hxr, -⟩
      rw [hu] at hx; cases hx; omega
    obtain ⟨a1, a2, -⟩ := testStep_frame (f := f) (a := l) (d := d) (arr := arr) (u := u)
      (o := o.map (Prod.map id view))
    rw [dec_go h1 hns (by omega), goOn_some hu hr]
    refine ⟨view_iff.2 ⟨rfl, rfl, a1.trans h2, ?_, ?_, ?_, ?_⟩, rfl⟩ <;> dsimp only <;>
      rw [inner_tail h3 (by rw [← h2]; exact hr)]
    · rw [a2]
    · rw [a1, a2]; dsimp only; omega
    · dsimp only; omega
    · exact h6

/-- A tail begins at the end of the last slot of a phase, and stores the stop decision. -/
theorem rule_tail_zero {P : Par} {o : Multiset (Option ℕ × St)} {s : St}
    (h : (rule P l D d arr o s).1.mode = .tail 0) :
    s.mode = .idle ∧ Starts P s o ∧ P.Tailed (s.slot + 1) ∧ (rule P l D d arr o s).1.slot = s.slot ∧
      (rule P l D d arr o s).1.agree = decide (Stops P.N s o) := by
  rcases hm : s.mode with _ | k | _ | k
  · rw [rule_idle hm] at h ⊢
    split_ifs at h ⊢ with h1 h2
    · exact ⟨rfl, h1, h2, look_slot, rfl⟩
    · exact absurd h (enter_mode_ne 0)
    · rw [look_mode, hm] at h; cases h
  · by_cases hk : k < P.U.length
    · rw [rule_walk_lt hm hk] at h; cases h
    · rw [rule_walk_end hm hk] at h; cases h
  · rw [rule_back hm] at h
    split_ifs at h
    · have h2 := look_mode.symm.trans h; rw [hm] at h2; cases h2
    · rw [settle_mode] at h; cases h
  · rw [rule_tail hm] at h
    split_ifs at h
    · cases h
    · exact absurd h (enter_mode_ne 0)

/-- **Where a test comes from**: it is the next round of a test, or it begins with a tail. -/
theorem view_dec (h : view (dec f l D d arr o s).1 = some u) :
    (∃ x, view s = some x ∧ u.r = x.r + 1 ∧ u.N = x.N ∧ (dec f l D d arr o s).1.stage = s.stage ∧
      (dec f l D d arr o s).1.st.agree = s.st.agree) ∨
    (u = blank (guess s.stage) ∧ (dec f l D d arr o s).1.stage = s.stage ∧
      s.done = false ∧ s.st.clock + 1 < Tm (s.stage + 1) ∧ s.st.mode = .idle ∧
      Starts (par s.stage) s.st (lift Ust.st o) ∧ (par s.stage).Tailed (s.st.slot + 1) ∧
      s.st.slot ≤ stageLen (guess s.stage) (guess s.stage) ∧
      (dec f l D d arr o s).1.st.agree = decide (Stops (guess s.stage) s.st (lift Ust.st o))) := by
  by_cases h0 : s.done = true
  · rw [dec_done h0] at h
    have := (view_iff.1 h).2.1; rw [h0] at this; cases this
  rw [Bool.not_eq_true] at h0
  by_cases h1 : StopNow f l o s
  · rw [dec_stop h0 h1] at h; have := (view_iff.1 h).1; cases this
  by_cases h2 : Tm (s.stage + 1) ≤ s.st.clock + 1
  · rw [dec_switch h0 h1 h2] at h; have := (view_iff.1 h).1; cases this
  rw [not_le] at h2
  rw [dec_go h0 h1 h2] at h ⊢
  obtain ⟨h3, h4⟩ := view_iff.1 h
  dsimp only at h3 ⊢
  rcases hv : view s with _ | x
  · right
    rw [goOn_none hv] at h3
    dsimp only at h3
    split_ifs at h3 with h5
    · obtain ⟨a1, a2, a3, a4, a5⟩ := rule_tail_zero h5
      refine ⟨(Option.some.inj h3).symm, rfl, h0, h2, a1, a2, a3, ?_, a5⟩
      have h6 : (inner l D d arr o s).1.slot ≤ stageLen (guess s.stage) (guess s.stage) :=
        h4.2.2.2.2.2
      exact a4 ▸ h6
  · left
    by_cases hr : x.r < testLen x.N
    · rw [goOn_some hv hr] at h3
      obtain rfl := (Option.some.inj h3).symm
      obtain ⟨a1, a2, -⟩ := testStep_frame (f := f) (a := l) (d := d) (arr := arr) (u := x)
        (o := o.map (Prod.map id view))
      obtain ⟨-, -, b2, b3, -⟩ := view_iff.1 hv
      refine ⟨x, rfl, a2, a1, rfl, ?_⟩
      rw [inner_tail b3 (by rw [← b2]; exact hr)]
    · unfold goOn at h3; rw [hv] at h3; dsimp only at h3
      rw [ite_eq_right hr] at h3; cases h3

/-- The end of the last slot of a phase: the tail and the size test begin. -/
theorem dec_tail (h0 : s.done = false) (h2 : s.st.clock + 1 < Tm (s.stage + 1)) (hm : s.st.mode = .idle)
    (h3 : Starts (par s.stage) s.st (lift Ust.st o)) (h4 : (par s.stage).Tailed (s.st.slot + 1)) :
    (dec f l D d arr o s).1.stage = s.stage ∧ (dec f l D d arr o s).1.done = false ∧
      (dec f l D d arr o s).1.test = some (blank (guess s.stage)) ∧
      (dec f l D d arr o s).1.st.mode = .tail 0 ∧
      (dec f l D d arr o s).1.st.slot = s.st.slot ∧ (dec f l D d arr o s).1.st.clock = s.st.clock + 1 ∧
      (dec f l D d arr o s).1.st.agree = decide (Stops (guess s.stage) s.st (lift Ust.st o)) ∧
      (dec f l D d arr o s).2 = .stay := by
  have hv : view s = none := view_none fun k hk => by rw [hm] at hk; cases hk
  have hi : (inner l D d arr o s).1.mode = .tail 0 := by
    unfold inner; rw [rule_idle hm, ite_eq_left h3, ite_eq_left h4]
  obtain ⟨-, -, -, a1, a2⟩ := rule_tail_zero hi
  rw [dec_go h0 (not_stop hv) h2, goOn_none hv]
  dsimp only
  rw [ite_eq_left hi]
  exact ⟨rfl, rfl, rfl, hi, a1, rule_clock, a2, rule_idle_stay hm⟩

/-- An agent declares in the round after a state exactly if the stop condition holds there. -/
theorem done_dec (h0 : s.done = false) : (dec f l D d arr o s).1.done = true ↔ StopNow f l o s := by
  by_cases h1 : StopNow f l o s
  · rw [dec_stop h0 h1]; exact ⟨fun _ => h1, fun _ => rfl⟩
  · refine ⟨fun h => ?_, fun h => absurd h h1⟩
    by_cases h2 : Tm (s.stage + 1) ≤ s.st.clock + 1
    · rw [dec_switch h0 h1 h2] at h; cases h
    · rw [dec_go h0 h1 (not_le.1 h2)] at h; cases h

/-- the gathering rule is played in stage `i` up to its end -/
theorem dec_plays (f i : ℕ) : Plays (par i) (dec f) Ust.st
    fun _ s => s.done = false ∧ s.stage = i ∧ s.st.clock + 1 < Tm (i + 1) where
  state l D d arr o s := by rintro ⟨h1, rfl, h2⟩; exact (dec_st h1 h2).1
  act l D d arr o s := by rintro ⟨h1, rfl, h2⟩ hm; exact dec_act h1 h2 hm

end rule

/-- **The cap** (U7): under weak faults one decision has finitely many next states over all views. -/
theorem dec_capped (f : ℕ) (w : GraphAgentInstance) : Capped (dec f) True w := by
  classical
  intro j d arr s
  have hmem : ∀ o ∈ Views Ust True w, ∀ x ∈ o, ∀ a, x.1 = some a → a ∈ Finset.univ.image w.labels := by
    intro o ho x hx a ha
    obtain ⟨m, hm⟩ := ho.2 trivial x hx
    rw [hm] at ha
    exact Finset.mem_image.2 ⟨m, Finset.mem_univ m, Option.some.inj ha⟩
  have hL : ((fun o => labelsOf (lift Ust.st o)) '' Views Ust True w).Finite := by
    refine ((Finset.univ.image w.labels).powerset.finite_toSet).subset ?_
    rintro _ ⟨o, ho, rfl⟩
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro x hx
    replace hx : x ∈ labelsOf (lift Ust.st o) := hx
    rw [labelsOf_lift] at hx
    unfold labelsOf at hx
    obtain ⟨y, hy, hyx⟩ := (Multiset.mem_filterMap _ _).1 (Multiset.mem_toFinset.1 hx)
    exact hmem o ho y hy x hyx
  -- the next states of the gathering rule and of the test
  have hA : ((fun o => (inner (w.labels j) w.D d arr o s).1) '' Views Ust True w).Finite := by
    refine (hL.biUnion fun L _ => Set.finite_range fun x : Bool × Bool =>
      ruleOf (par s.stage) (w.labels j) w.D d arr s.st L x.1 x.2).subset ?_
    rintro _ ⟨o, ho, rfl⟩
    dsimp only
    unfold inner
    rw [rule_view]
    exact Set.mem_biUnion (Set.mem_image_of_mem _ ho) ⟨(_, _), rfl⟩
  have hB : ((fun o => (goOn f (w.labels j) w.D d arr o s).1) '' Views Ust True w).Finite := by
    rcases hv : view s with _ | u
    · refine ((Set.finite_singleton none).insert (some (blank (guess s.stage)))).subset ?_
      rintro _ ⟨o, -, rfl⟩
      dsimp only
      rw [goOn_none hv]
      dsimp only
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    · refine (((SizeTestRun.testStep_finite f (w.labels j) d arr u
        (Finset.univ.image w.labels)).image some).insert none).subset ?_
      rintro _ ⟨o, ho, rfl⟩
      dsimp only
      by_cases hr : u.r < testLen u.N
      · rw [goOn_some hv hr]
        refine Or.inr (Set.mem_image_of_mem _ ⟨o.map (Prod.map id view), fun x hx a ha => ?_, rfl⟩)
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
        exact hmem o ho y hy a ha
      · left
        unfold goOn; rw [hv]; dsimp only; rw [ite_eq_right hr]
  refine (((Set.finite_singleton s).union (Set.finite_singleton (startU (s.stage + 1)))).union
    ((hA.prod (hB.insert none)).prod (Set.finite_univ (α := Bool)) |>.image
      fun x : (St × Option Test) × Bool => (⟨s.stage, x.1.1, x.1.2, x.2⟩ : Ust))).subset ?_
  rintro _ ⟨o, ho, rfl⟩
  dsimp only
  by_cases h0 : s.done = true
  · rw [dec_done h0]; exact Or.inl (Or.inl rfl)
  rw [Bool.not_eq_true] at h0
  by_cases h1 : StopNow f (w.labels j) o s
  · rw [dec_stop h0 h1]
    exact Or.inr ⟨((_, none), true), ⟨⟨Set.mem_image_of_mem _ ho, Or.inl rfl⟩, trivial⟩, rfl⟩
  by_cases h2 : Tm (s.stage + 1) ≤ s.st.clock + 1
  · rw [dec_switch h0 h1 h2]; exact Or.inl (Or.inr rfl)
  · rw [dec_go h0 h1 (not_le.1 h2)]
    exact Or.inr ⟨((_, _), false), ⟨⟨Set.mem_image_of_mem _ ho, Or.inr (Set.mem_image_of_mem _ ho)⟩,
      trivial⟩, rfl⟩

/-! ## C. Two facts about the gathering rule -/

section gather
variable {P : Par} {R : Setting P} {b g : R.Ag} {t u σ' : ℕ}

/-- **L4 for the gathering rule**: if the nonfaulty agent `b` ends the last slot of a phase in round `t` with
the stop decision true, every nonfaulty agent does so in this round, on the node of `b`. -/
theorem tail_together (hC : R.Close) (hl : ∀ y ∉ R.F, R.Live t y) (hb : b ∉ R.F)
    (hm : (R.st t b).mode = .idle) (hst : Starts P (R.st t b) (lift R.π (others R.e t b)))
    (htl : P.Tailed ((R.st t b).slot + 1)) (hsp : Stops P.N (R.st t b) (lift R.π (others R.e t b))) :
    ∀ y ∉ R.F, R.pos t y = R.pos t b ∧ (R.st t y).slot = (R.st t b).slot ∧ (R.st t y).mode = .idle ∧
      Starts P (R.st t y) (lift R.π (others R.e t y)) ∧
      Stops P.N (R.st t y) (lift R.π (others R.e t y)) := by
  intro y hy
  have hw := win_of_last (Setting.N_pos b) (by have := htl.1; omega) htl.2
  have hq := safety_applies hsp.le
  obtain ⟨⟨p1, p2, p3, -, -⟩, a1⟩ := safetyStatement P R hC b hb t hl
    (fun k => by rw [hm]; exact fun h => by cases h) (by rw [hw]; exact hq) y hy
  have a2 : (R.st t b).last ≤ (R.st t y).last + 4 * P.N := by
    by_contra hn
    refine hn (safetyStatement P R hC y hy t hl (fun k => ?_) ?_ b hb).2
    · rw [← p3, hm]; exact fun h => by cases h
    · rw [← p2, hw]; omega
  have h := congrArg (Multiset.map fun x : Option ℕ × R.S => (x.1, R.π x.2))
    (others_of_same_node (e := R.e) p1)
  rw [Multiset.map_cons, Multiset.map_cons] at h
  exact ⟨p1.symm, p2.symm, p3.symm.trans hm,
    (Setting.starts_iff hC hb hy (hl b hb) (hl y hy) p1 p2).1 hst,
    (stops_congr (N := P.N) h (quiet_le_of_last_le a1) (quiet_le_of_last_le a2)).1 hsp⟩

/-- **The end of the slot before a phase**: an agent that has reached slot `σ'`, the first one of a phase
that follows another phase, or the tail before it, was idle in slot `σ' - 1` and ended it there. -/
theorem tail_entry (hg : g ∉ R.F) (htl : P.Tailed σ') (hl : R.Live u g)
    (h : σ' ≤ (R.st u g).slot ∨ ((R.st u g).slot + 1 = σ' ∧ ∃ k, (R.st u g).mode = .tail k)) :
    ∃ v, R.enter g ≤ v ∧ v < u ∧ (R.st v g).mode = .idle ∧ (R.st v g).slot + 1 = σ' ∧
      Starts P (R.st v g) (lift R.π (others R.e v g)) := by
  have h0 := htl.1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl.1
  induction d with
  | zero =>
    have e : R.st (R.enter g + 0) g = St.start P.T := R.fresh g hg
    rw [e] at h
    have e2 : (St.start P.T).slot = 0 := rfl
    rw [e2] at h
    omega
  | succ d ih =>
    have hu : R.enter g ≤ R.enter g + d := Nat.le_add_right _ _
    have hl0 := hl.mono hu (by omega)
    rw [← Nat.add_assoc] at hl h ⊢
    set u := R.enter g + d
    have next : (σ' ≤ (R.st u g).slot ∨ ((R.st u g).slot + 1 = σ' ∧ ∃ k, (R.st u g).mode = .tail k)) →
        ∃ v, R.enter g ≤ v ∧ v < u + 1 ∧ (R.st v g).mode = .idle ∧ (R.st v g).slot + 1 = σ' ∧
          Starts P (R.st v g) (lift R.π (others R.e v g)) := fun h => by
      obtain ⟨v, a, b, c⟩ := ih hl0 h
      exact ⟨v, a, by omega, c⟩
    have hsame : ∀ s' : St, R.st (u + 1) g = s' → s'.slot = (R.st u g).slot →
        (∀ k, s'.mode ≠ .tail k) → σ' ≤ (R.st u g).slot := by
      rintro s' rfl e1 e2
      rcases h with h | ⟨-, k, hk⟩
      · omega
      · exact absurd hk (e2 k)
    have hst := R.st_succ hg hl hu
    rcases hm : (R.st u g).mode with _ | k | _ | k
    · rw [rule_idle hm] at hst
      split_ifs at hst with h2 h3
      · have hsl : (R.st (u + 1) g).slot = (R.st u g).slot := by rw [hst]; exact look_slot
        rcases h with h | ⟨h, -⟩
        · exact next (Or.inl (by omega))
        · exact ⟨u, hu, Nat.lt_succ_self u, hm, by omega, h2⟩
      · have hsl : (R.st (u + 1) g).slot = (R.st u g).slot + 1 := by
          rw [hst]; show (look _ _ _ _).slot + 1 = _; rw [look_slot]
        rcases h with h | ⟨-, k, hk⟩
        · refine next (Or.inl ?_)
          by_contra h4
          exact h3 (by rwa [show (R.st u g).slot + 1 = σ' by omega])
        · rw [hst] at hk; exact absurd hk (enter_mode_ne k)
      · exact next (Or.inl (hsame _ hst look_slot fun k hk => by
          rw [look_mode, hm] at hk; cases hk))
    · by_cases hk : k < P.U.length
      · rw [rule_walk_lt hm hk] at hst
        exact next (Or.inl (hsame _ hst (note_slot.trans look_slot) fun k hk => by cases hk))
      · rw [rule_walk_end hm hk] at hst
        exact next (Or.inl (hsame _ hst (note_slot.trans look_slot) fun k hk => by cases hk))
    · rw [rule_back hm] at hst
      split_ifs at hst
      · exact next (Or.inl (hsame _ hst look_slot fun k hk => by
          have := look_mode.symm.trans hk; rw [hm] at this; cases this))
      · exact next (Or.inl (hsame _ hst ((settle_slot _).trans look_slot) fun k hk => by
          rw [settle_mode] at hk; cases hk))
    · have hss := Setting.slot_step hg hl hu
      rcases h with h | ⟨h, k', hk'⟩
      · by_cases h4 : σ' ≤ (R.st u g).slot
        · exact next (Or.inl h4)
        · exact next (Or.inr ⟨by omega, k, hm⟩)
      · rw [rule_tail hm] at hst
        split_ifs at hst
        · have hsl : (R.st (u + 1) g).slot = (R.st u g).slot := by rw [hst]
          exact next (Or.inr ⟨by omega, k, hm⟩)
        · rw [hst] at hk'; exact absurd hk' (enter_mode_ne k')

end gather

/-- **L1 in one stage**: a phase of stage `s₀` in which a given label of length at most `s₀` is the only
matching one. -/
theorem iso_phase {P : Par} {m : ℕ} (hs : 1 ≤ P.s₀) (labels : Fin m → ℕ)
    (hinj : Function.Injective labels) (hm : m ≤ P.N) (i : Fin m) (hi : Nat.size (labels i) ≤ P.s₀) :
    ∃ σ₀ q r, Phase P σ₀ P.s₀ q r ∧ (∀ a, (P.coord σ₀).Matches (labels a) ↔ a = i) ∧
      σ₀ + 2 * P.s₀ * windows P.N ≤ 1 + stageLen P.N P.s₀ := by
  have hN : 1 ≤ P.N := by have := i.pos; omega
  obtain ⟨q, r, h1, h2, h3, h4⟩ := Par.exists_isolating hs labels hinj hm i hi
  have hK := windows_pos P.N
  have hc := Par.coord_slotOf (P := P) (side := false) hN h1 h2 h3 hK hs
  obtain ⟨σ₀, s', q', r', H, h6, h7⟩ := exists_phase (P := P) hN
    (show 1 ≤ P.slotOf q r 0 0 false from Nat.le_add_right _ _)
  have h8 := H.coord_eq h6 h7
  rw [hc] at h8
  simp only [Coord.mk.injEq] at h8
  obtain ⟨h9, -, -, -, -, -, h10⟩ := h8
  subst h9
  have h11 : P.slotOf q r 0 0 false = σ₀ := by
    have : P.slotOf q r 0 0 false - σ₀ = 0 := by simpa using h10
    omega
  refine ⟨σ₀, q', r', H, fun a => by rw [← h11]; exact h4 0 hK 0 hs false a, ?_⟩
  rw [← h11]
  have a1 : (q - 1) * (2 * P.s₀ * P.N) + r + 1 ≤ (2 * P.s₀ * P.N) ^ 2 := by
    have := Nat.mul_le_mul_right (2 * P.s₀ * P.N) (show q - 1 + 1 ≤ 2 * P.s₀ * P.N by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    rw [pow_two]; omega
  have a2 := Nat.mul_le_mul_right (2 * P.s₀ * windows P.N) a1
  have a3 : P.slotOf q r 0 0 false + 2 * P.s₀ * windows P.N =
      1 + ((q - 1) * (2 * P.s₀ * P.N) + r + 1) * (2 * P.s₀ * windows P.N) := by
    unfold Par.slotOf; simp only [Bool.toNat_false]; ring
  rw [a3]
  exact Nat.add_le_add_left a2 1

/-! ## D. One agent in the run -/

section run
variable {f k : ℕ} {w : GraphAgentInstance}
  {h : ((groupProgram initU (dec f) Ust.done).runAlgorithm k).program.agents = w.team}
  {e : GroupRun initU (dec f) Ust.done k w} {F : Set (Agent initU (dec f) Ust.done k)}
  {a b : Agent initU (dec f) Ust.done k} {t t0 : ℕ}

/-- the state of an agent at the start of round `t` -/
noncomputable def sta (e : GroupRun initU (dec f) Ust.done k w) (t : ℕ)
    (a : Agent initU (dec f) Ust.done k) : Ust := (shown e t a).2

/-- the first active round of an agent -/
noncomputable def wk (e : GroupRun initU (dec f) Ust.done k w) (a : Agent initU (dec f) Ust.done k) : ℕ :=
  sInf {t | a ∈ e.sched t}

/-- the label of an agent -/
noncomputable abbrev labU (h : ((groupProgram initU (dec f) Ust.done).runAlgorithm k).program.agents = w.team)
    (a : Agent initU (dec f) Ust.done k) : ℕ := w.labels (Fin.cast h a)

/-- one round of an active nonfaulty agent -/
theorem step (R : ByzRun True f h e F) (ha : a ∉ F) (hs : a ∈ e.sched t) :
    sta e (t + 1) a = (dec f (labU h a) w.D (w.G.degree (agentPosition e t a))
        ((PortGraph.mask w.G).rev (agentPosition e t a)) (others e t a) (sta e t a)).1 ∧
      agentPosition e (t + 1) a = RetraceWalk.actMove w.G (agentPosition e t a)
        (dec f (labU h a) w.D (w.G.degree (agentPosition e t a))
          ((PortGraph.mask w.G).rev (agentPosition e t a)) (others e t a) (sta e t a)).2 := by
  obtain ⟨h1, h2⟩ := step_awake (R.follows t a ha) hs
  unfold sta
  rw [h1, h2]
  unfold decision
  rw [R.label_true t ha]
  exact ⟨rfl, rfl⟩

/-- a round in which a nonfaulty agent is not active -/
theorem sleep (R : ByzRun True f h e F) (ha : a ∉ F) (hs : a ∉ e.sched t) :
    sta e (t + 1) a = sta e t a := by
  unfold sta shown; rw [step_dormant (R.follows t a ha) hs]

theorem wk_le (hs : a ∈ e.sched t) : wk e a ≤ t := Nat.sInf_le (s := {t | a ∈ e.sched t}) hs

theorem wk_mem (hs : a ∈ e.sched t) : a ∈ e.sched (wk e a) :=
  Nat.sInf_mem (s := {t | a ∈ e.sched t}) ⟨t, hs⟩

/-- up to its wake-up an agent is in the first state -/
theorem before (R : ByzRun True f h e F) (ha : a ∉ F) (ht : t ≤ wk e a) : sta e t a = initU := by
  have h1 : e.conf t a = e.conf 0 a := dormant_conf (fun s _ => R.follows s a ha) fun s hs hm =>
    absurd (wk_le hm) (not_le.2 (hs.trans_le ht))
  have h2 : shown e t a = shown e 0 a := by unfold shown reportedLabel; rw [h1]
  unfold sta; rw [h2, (R.start_facts a).2]

/-- an agent that has declared keeps its state and its node -/
theorem frozen (R : ByzRun True f h e F) (ha : a ∉ F) (h0 : (sta e t0 a).done = true) (ht : t0 ≤ t) :
    sta e t a = sta e t0 a ∧ agentPosition e t a = agentPosition e t0 a := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ t _ ih =>
    by_cases hs : a ∈ e.sched t
    · obtain ⟨h1, h2⟩ := step R ha hs
      rw [dec_done (by rw [ih.1]; exact h0)] at h1 h2
      exact ⟨h1.trans ih.1, h2.trans ih.2⟩
    · refine ⟨(sleep R ha hs).trans ih.1, ?_⟩
      rw [← ih.2]
      unfold agentPosition; rw [step_dormant (R.follows t a ha) hs]

/-- **The clock and the stage**: `c` rounds after its wake-up an agent that has not declared has own clock
`c`, is in the stage of `c`, and starts the stage if `c` is the first clock value of it. -/
theorem clock_inv (R : ByzRun True f h e F) (ha : a ∉ F) (hw : a ∈ e.sched (wk e a)) : ∀ c,
    (sta e (wk e a + c) a).done = false → (sta e (wk e a + c) a).st.clock = c ∧
      Tm (sta e (wk e a + c) a).stage ≤ c ∧ c < Tm ((sta e (wk e a + c) a).stage + 1) ∧
      (c = Tm (sta e (wk e a + c) a).stage →
        sta e (wk e a + c) a = startU (sta e (wk e a + c) a).stage) := by
  intro c
  induction c with
  | zero =>
    intro _
    rw [before R ha (Nat.add_zero _).le]
    refine ⟨rfl, le_rfl, ?_, fun _ => rfl⟩
    exact Tm_strictMono (Nat.lt_succ_self 0)
  | succ c ih =>
    intro hd
    have hs : a ∈ e.sched (wk e a + c) := R.wake.1.mono (Nat.le_add_right _ _) hw
    have h1 := (step R ha hs).1
    rw [← Nat.add_assoc] at hd ⊢
    rw [h1] at hd ⊢
    have h0 : (sta e (wk e a + c) a).done = false := by
      by_contra h0
      rw [Bool.not_eq_false] at h0
      rw [dec_done h0, h0] at hd; cases hd
    obtain ⟨i1, i2, i3, -⟩ := ih h0
    have hns : ¬ StopNow f (labU h a) (others e (wk e a + c) a) (sta e (wk e a + c) a) := fun hns => by
      rw [dec_stop h0 hns] at hd; cases hd
    by_cases h2 : Tm ((sta e (wk e a + c) a).stage + 1) ≤ (sta e (wk e a + c) a).st.clock + 1
    · rw [dec_switch h0 hns h2]
      have h3 : Tm ((sta e (wk e a + c) a).stage + 1) = c + 1 := by omega
      refine ⟨h3, h3.le, ?_, fun _ => rfl⟩
      rw [← h3]; exact Tm_strictMono (Nat.lt_succ_self _)
    · rw [not_le] at h2
      obtain ⟨h3, h4⟩ := dec_st (f := f) (l := labU h a) (D := w.D)
        (d := w.G.degree (agentPosition e (wk e a + c) a))
        (arr := (PortGraph.mask w.G).rev (agentPosition e (wk e a + c) a))
        (o := others e (wk e a + c) a) h0 h2
      rw [h3, h4]
      refine ⟨rule_clock.trans (by rw [i1]), by omega, by omega, fun h5 => by omega⟩

/-- an agent that is no longer in the first state was active in the round before -/
theorem awake_of_ne (R : ByzRun True f h e F) (ha : a ∉ F) (hne : sta e t a ≠ initU) :
    ∃ t', t = t' + 1 ∧ a ∈ e.sched t' := by
  rcases t with _ | t
  · exact absurd (before R ha (Nat.zero_le _)) hne
  · refine ⟨t, rfl, ?_⟩
    by_contra hs
    refine hne ?_
    have h1 : e.conf (t + 1) a = e.conf 0 a := dormant_conf (fun s _ => R.follows s a ha)
      fun s hs' hm => hs (R.wake.1.mono (Nat.lt_succ_iff.1 hs') hm)
    have h2 : shown e (t + 1) a = shown e 0 a := by unfold shown reportedLabel; rw [h1]
    unfold sta; rw [h2, (R.start_facts a).2]

theorem view_init : view initU = none := rfl

/-- **Back to the start of a test**: an agent in round `u.r` of a test was in round `0` of it `u.r` rounds
earlier, in the same stage and with the same gap decision. -/
theorem backtest (R : ByzRun True f h e F) (ha : a ∉ F) : ∀ (r t : ℕ) (u : Test),
    view (sta e t a) = some u → u.r = r → ∃ t0 x, t = t0 + r ∧ view (sta e t0 a) = some x ∧ x.r = 0 ∧
      x.N = u.N ∧ (sta e t0 a).st.agree = (sta e t a).st.agree := by
  intro r
  induction r with
  | zero => exact fun t u h1 h2 => ⟨t, u, rfl, h1, h2, rfl, rfl⟩
  | succ r ih =>
    intro t u h1 h2
    obtain ⟨t', rfl, hs⟩ := awake_of_ne R ha (t := t) fun h3 => by
      rw [h3, view_init] at h1; cases h1
    have h3 := (step R ha hs).1
    rw [h3] at h1
    rcases view_dec h1 with ⟨x, a1, a2, a3, -, a5⟩ | ⟨a1, -⟩
    · obtain ⟨t0, y, b1, b2, b3, b4, b5⟩ := ih t' x a1 (by omega)
      exact ⟨t0, y, by omega, b2, b3, b4.trans a3.symm, by rw [h3, a5]; exact b5⟩
    · rw [a1] at h2; cases h2

/-- **The round before a test**: the agent ended the last slot of a phase. -/
theorem born (R : ByzRun True f h e F) (ha : a ∉ F) {u : Test} (h1 : view (sta e t0 a) = some u)
    (h2 : u.r = 0) : ∃ t i, t0 = t + 1 ∧ a ∈ e.sched t ∧ u = blank (guess i) ∧ (sta e t a).stage = i ∧
      (sta e t a).done = false ∧ (sta e t a).st.mode = .idle ∧
      Starts (par i) (sta e t a).st (lift Ust.st (others e t a)) ∧
      (par i).Tailed ((sta e t a).st.slot + 1) ∧
      (sta e t a).st.slot ≤ stageLen (guess i) (guess i) ∧
      (sta e t0 a).st.agree = decide (Stops (guess i) (sta e t a).st (lift Ust.st (others e t a))) := by
  obtain ⟨t', rfl, hs⟩ := awake_of_ne R ha (t := t0) fun h3 => by
    rw [h3, view_init] at h1; cases h1
  have h3 := (step R ha hs).1
  rw [h3] at h1
  rcases view_dec h1 with ⟨x, -, a2, -⟩ | ⟨a1, -, a3, -, a5, a6, a7, a8, a9⟩
  · omega
  · exact ⟨t', _, rfl, hs, a1, rfl, a3, a5, a6, a7, a8, by rw [h3]; exact a9⟩

/-- no nonfaulty agent has declared up to round `τ` -/
def Quiet (e : GroupRun initU (dec f) Ust.done k w) (F : Set (Agent initU (dec f) Ust.done k)) (τ : ℕ) :
    Prop := ∀ t ≤ τ, ∀ y ∉ F, (sta e t y).done = false

/-- the stage of an agent that has not declared, from its clock -/
theorem stage_eq (R : ByzRun True f h e F) (ha : a ∉ F) (hw : a ∈ e.sched (wk e a)) {i t : ℕ}
    (hd : (sta e t a).done = false) (h1 : wk e a + Tm i ≤ t) (h2 : t < wk e a + Tm (i + 1)) :
    (sta e t a).stage = i ∧ (sta e t a).st.clock = t - wk e a := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (show wk e a ≤ t by omega)
  obtain ⟨a1, a2, a3, -⟩ := clock_inv R ha hw c hd
  exact ⟨stage_unique a2 a3 (by omega) (by omega), by omega⟩

/-- **The EXPLO at the start of a stage** (U4), in a stage with a guess of at least `n`: all nonfaulty agents
are active when it is over. -/
theorem all_awake (R : ByzRun True f h e F) (hc : w.H.Connected) {i : ℕ} (hn : w.n ≤ guess i) (ha : a ∉ F)
    (hw : a ∈ e.sched (wk e a)) (hQ : Quiet e F (wk e a + (par i).D)) :
    ∀ y ∉ F, y ∈ e.sched (wk e a + (par i).D) := by
  have hD := D_eq i
  have hlt := Tm_lt i
  have key : ∀ j ≤ lenX (guess i), (sta e (wk e a + Tm i + j) a).stage = i ∧
      (sta e (wk e a + Tm i + j) a).done = false ∧
      (sta e (wk e a + Tm i + j) a).st.clock = Tm i + j ∧
      (sta e (wk e a + Tm i + j) a).st.mode = .walk j := by
    intro j
    have hX : (par i).X = lenX (guess i) := rfl
    induction j with
    | zero =>
      intro _
      have hd := hQ (wk e a + Tm i) (by omega) a ha
      obtain ⟨a1, a2⟩ := stage_eq R ha hw (i := i) hd le_rfl
        (Nat.add_lt_add_left (Tm_strictMono (Nat.lt_succ_self i)) _)
      have h4 := (clock_inv R ha hw (Tm i) hd).2.2.2 (by rw [a1])
      rw [a1] at h4
      rw [Nat.add_zero, h4]
      exact ⟨rfl, rfl, rfl, rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨a1, a2, a3, a4⟩ := ih (by omega)
      have hd := hQ (wk e a + Tm i + (j + 1)) (by omega) a ha
      obtain ⟨b1, b2⟩ := stage_eq R ha hw (i := i) hd (by omega) (by omega)
      refine ⟨b1, hd, by omega, ?_⟩
      have hs := (step R ha (R.wake.1.mono (show wk e a ≤ wk e a + Tm i + j by omega) hw)).1
      rw [← Nat.add_assoc, hs, (dec_st a2 (by rw [a1, a3]; omega)).1]
      unfold inner
      rw [rule_walk_lt a4 (show j < (par _).U.length by rw [a1]; exact hj)]
  intro y hy
  have h1 : wk e a + (par i).D = wk e a + Tm i + lenX (guess i) := by rw [hD, ← Nat.add_assoc]; rfl
  have hX : (par i).X = lenX (guess i) := rfl
  rw [h1]
  refine R.all_awake (R.wake.1.mono (Nat.le_add_right _ _) hw) (fun v => ?_) hy
  refine explo_visits hc hn (fun t => R.follows t a ha)
    (fun m _ => R.wake.1.mono (show wk e a ≤ wk e a + Tm i + m by omega) hw) (fun m hm => ?_) v
  obtain ⟨a1, a2, a3, a4⟩ := key m hm.le
  have hm' : m < lenX (guess i) := hm
  have h2 : (decision e (wk e a + Tm i + m) a).2 = (dec f (labU h a) w.D
      (w.G.degree (agentPosition e (wk e a + Tm i + m) a))
      ((PortGraph.mask w.G).rev (agentPosition e (wk e a + Tm i + m) a))
      (others e (wk e a + Tm i + m) a) (sta e (wk e a + Tm i + m) a)).2 := by
    unfold decision; rw [R.label_true _ ha]; rfl
  rw [h2]
  refine (dec_act a2 (by rw [a1, a3]; omega)
    fun k hk => ?_).trans ?_
  · have := a4.symm.trans hk; cases this
  · unfold inner
    refine (congrArg Prod.snd (rule_walk_lt a4 (show m < (par _).U.length by
      rw [show (sta e (wk e a + Tm i + m) a).stage = i from a1]; exact hm))).trans ?_
    have h5 : ∀ j (hj : j = i) (hm' : m < (par j).U.length), portAct w.D
        (w.G.degree (agentPosition e (wk e a + Tm i + m) a)) (par j).U[m] = portAct w.D
        (w.G.degree (agentPosition e (wk e a + Tm i + m) a)) (exploSeq (guess i))[m] := by
      rintro j rfl hm'; rfl
    exact h5 _ a1 _

/-- **Stage `i` is played together** by the nonfaulty agents: all are woken, their wake-ups are at most `D`
rounds apart, and each starts the stage at own clock `Tm i`. -/
structure Stg (e : GroupRun initU (dec f) Ust.done k w) (F : Set (Agent initU (dec f) Ust.done k)) (i : ℕ) :
    Prop where
  woken : ∀ y ∉ F, y ∈ e.sched (wk e y)
  close : ∀ x ∉ F, ∀ y ∉ F, wk e x ≤ wk e y + (par i).D
  fresh : ∀ y ∉ F, sta e (wk e y + Tm i) y = startU i

theorem stg_of (R : ByzRun True f h e F) (hc : w.H.Connected) {i τ : ℕ} (hn : w.n ≤ guess i) (hb : b ∉ F)
    (hs : b ∈ e.sched t) (hQ : Quiet e F τ) (hτ : wk e b + Tm i + (par i).D ≤ τ) : Stg e F i := by
  obtain ⟨a0, ⟨ha0, hw0⟩, hmin⟩ := Set.exists_min_image
    {y : Agent initU (dec f) Ust.done k | y ∉ F ∧ y ∈ e.sched (wk e y)} (wk e)
    (Set.toFinite _) ⟨b, hb, wk_mem hs⟩
  have h1 := hmin b ⟨hb, wk_mem hs⟩
  have hall := all_awake R hc hn ha0 hw0 fun t ht => hQ t (by omega)
  have hwk : ∀ y ∉ F, y ∈ e.sched (wk e y) := fun y hy => wk_mem (hall y hy)
  have hcl : ∀ x ∉ F, ∀ y ∉ F, wk e x ≤ wk e y + (par i).D := fun x hx y hy =>
    (wk_le (hall x hx)).trans (Nat.add_le_add_right (hmin y ⟨hy, hwk y hy⟩) _)
  refine ⟨hwk, hcl, fun y hy => ?_⟩
  have hd := hQ (wk e y + Tm i) (by have := hcl y hy b hb; omega) y hy
  obtain ⟨a1, -⟩ := stage_eq R hy (hwk y hy) (i := i) hd le_rfl
    (Nat.add_lt_add_left (Tm_strictMono (Nat.lt_succ_self i)) _)
  have h4 := (clock_inv R hy (hwk y hy) (Tm i) hd).2.2.2 (by rw [a1])
  rwa [a1] at h4

/-- **The setting of the gathering rule in stage `i`.** -/
noncomputable def Stg.setting {i : ℕ} (G : Stg e F i) (R : ByzRun True f h e F) (hc : w.H.Connected)
    (hinj : Function.Injective w.labels) (hn : w.n ≤ guess i) (hteam : w.team ≤ w.n) :
    Setting (par i) where
  S := Ust
  init := initU
  dec := dec f
  stop := Ust.done
  k := k
  w := w
  f := f
  agents := h
  e := e
  F := F
  π := Ust.st
  On := fun _ s => s.done = false ∧ s.stage = i ∧ s.st.clock + 1 < Tm (i + 1)
  enter := fun a => wk e a + Tm i
  run := R
  plays := dec_plays f i
  explo := rfl
  size := hn
  connected := hc
  labels := hinj
  team := hteam.trans hn
  active := fun a ha _ ht => R.wake.1.mono ((Nat.le_add_right _ _).trans ht) (G.woken a ha)
  fresh := fun a ha => congrArg Ust.st (G.fresh a ha)

section stage
variable {i : ℕ} (G : Stg e F i) (R : ByzRun True f h e F) (hc : w.H.Connected)
  (hinj : Function.Injective w.labels) (hn : w.n ≤ guess i) (hteam : w.team ≤ w.n)
include G R hc hinj hn hteam

theorem Stg.closeS : (G.setting R hc hinj hn hteam).Close := fun x hx y hy => by
  show wk e x + Tm i ≤ wk e y + Tm i + (par i).D
  have := G.close x hx y hy
  omega

/-- an agent plays the gathering rule of stage `i` up to the end of the stage, if nobody has declared -/
theorem Stg.live {T : ℕ} (ha : a ∉ F) (hQ : ∀ t < T, (sta e t a).done = false) (h1 : wk e a + Tm i ≤ T)
    (h2 : T < wk e a + Tm (i + 1)) : (G.setting R hc hinj hn hteam).Live T a := by
  refine ⟨h1, fun u h3 h4 => ?_⟩
  have h3 : wk e a + Tm i ≤ u := h3
  obtain ⟨a1, a2⟩ := stage_eq R ha (G.woken a ha) (i := i) (hQ u h4) h3 (by omega)
  refine ⟨hQ u h4, a1, ?_⟩
  show (sta e u a).st.clock + 1 < _
  rw [a2]; omega

/-- **All nonfaulty agents enter the size test together** (with the open points of the ruling on #7075: the
common round and the common gap decision). If one of them ends the last slot of a phase with a true gap
decision, in stage `i` with a guess of at least `n`, all of them begin a size test at its node in the next
round, and all have a true gap decision. -/
theorem Stg.enter_all (hQ : Quiet e F t) (hb : b ∉ F) (hbs : (sta e t b).stage = i) (hbt : wk e b ≤ t)
    (hm : (sta e t b).st.mode = .idle) (hst : Starts (par i) (sta e t b).st (lift Ust.st (others e t b)))
    (htl : (par i).Tailed ((sta e t b).st.slot + 1))
    (hsl : (sta e t b).st.slot ≤ stageLen (guess i) (guess i))
    (hsp : Stops (guess i) (sta e t b).st (lift Ust.st (others e t b))) :
    ∀ y ∉ F, Enters e view (t + 1) (agentPosition e t b) (guess i) 0 y ∧
      (sta e (t + 1) y).st.agree = true ∧ y ∈ e.sched t := by
  have hd1 := room (i := i) (σ := (sta e t b).st.slot + 1) (by omega)
  have hd2 := due_ge (par i) (σ := (sta e t b).st.slot + 1) (by omega)
  have hd3 : (par i).T = Tm i := rfl
  have hd4 := D_lt_L (par i)
  have hd5 : (par i).N = guess i := rfl
  -- the clock of `b`
  obtain ⟨c, hcb⟩ := Nat.exists_eq_add_of_le hbt
  have hck : (sta e t b).st.clock = c ∧ Tm i ≤ c ∧ c < Tm (i + 1) := by
    have h1 := hQ t le_rfl b hb
    rw [hcb] at h1 hbs ⊢
    obtain ⟨a1, a2, a3, -⟩ := clock_inv R hb (G.woken b hb) c h1
    rw [hbs] at a2 a3
    exact ⟨a1, a2, a3⟩
  obtain ⟨c1, c2, c3⟩ := hck
  have hlb : (G.setting R hc hinj hn hteam).Live t b :=
    G.live R hc hinj hn hteam hb (fun u hu => hQ u hu.le b hb) (by omega) (by omega)
  have hsb := ((G.setting R hc hinj hn hteam).sound (i := b) hb hlb).1.2.2
  have hmb : ((G.setting R hc hinj hn hteam).st t b).mode = .idle := hm
  rw [hmb] at hsb
  have hb1 : (sta e t b).st.clock ≤ (par i).due ((sta e t b).st.slot + 1) +
    (par i).N * ((par i).D + 1) := hsb.2.2
  have hb2 := hst.due_le
  rw [hd5] at hb1
  have hrange : ∀ y ∉ F, wk e y + Tm i ≤ t ∧ t + 1 + testLen (guess i) < wk e y + Tm (i + 1) := by
    intro y hy
    have h1 := G.close y hy b hb
    have h2 := G.close b hb y hy
    omega
  have hlive : ∀ y ∉ F, (G.setting R hc hinj hn hteam).Live t y := fun y hy =>
    G.live R hc hinj hn hteam hy (fun u hu => hQ u hu.le y hy) (hrange y hy).1
      (by have := (hrange y hy).2; omega)
  intro y hy
  obtain ⟨p1, p2, p3, p4, p5⟩ := tail_together (R := G.setting R hc hinj hn hteam) (b := b)
    (G.closeS R hc hinj hn hteam) hlive hb hm hst htl hsp y hy
  replace p2 : (sta e t y).st.slot = (sta e t b).st.slot := p2
  obtain ⟨r1, r2⟩ := hrange y hy
  obtain ⟨q1, q2⟩ := stage_eq R hy (G.woken y hy) (i := i) (hQ t le_rfl y hy) r1 (by omega)
  have hsy : y ∈ e.sched t := R.wake.1.mono (by omega) (G.woken y hy)
  obtain ⟨s1, s2⟩ := step R hy hsy
  have hs := dec_tail (f := f) (l := labU h y) (o := others e t y) (s := sta e t y)
    (d := w.G.degree (agentPosition e t y))
    (arr := (PortGraph.mask w.G).rev (agentPosition e t y)) (hQ t le_rfl y hy)
    (by rw [q1, q2]; omega) p3 (by rw [q1]; exact p4) (by rw [q1, p2]; exact htl)
  rw [q1] at hs
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := hs
  rw [t8] at s2
  rw [← s1] at t1 t2 t3 t4 t5 t6 t7
  have hb3 : (par i).due ((sta e t y).st.slot + 1) ≤ (sta e t y).st.clock := Starts.due_le p4
  rw [p2] at hb3
  have hv : view (sta e (t + 1) y) = some (blank (guess i)) := by
    refine view_iff.2 ⟨t3, t2, by rw [t1]; rfl, t4, ?_, ?_, ?_⟩
    · rw [t1, t6, q2]
      show t - wk e y + 1 + (testLen (guess i) - 0) < _
      omega
    · rw [t1, t6]; omega
    · rw [t1, t5, p2]; exact hsl
  refine ⟨⟨s2.trans p1, ?_⟩, t7.trans (decide_eq_true p5), hsy⟩
  have hv' : view (shown e (t + 1) y).2 = some (blank (guess i)) := hv
  rw [hv']; simp [SizeTestRun.fresh, blank]

end stage

/-- **The end of a size test** (U3 and U5 meet the stop condition here): an agent with a true gap decision
at the start of the test stops at its end iff at least `f + 1` agents of the test at the node show success.
This number is the same for all agents of the test. -/
theorem test_end (R : ByzRun True f h e F) (hinj : Function.Injective w.labels) (ha : a ∉ F) {v : Fin w.n}
    {N : ℕ} (hE : Enters e view t0 v N 0 a) (hag : (sta e t0 a).st.agree = true) :
    (sta e (t0 + testLen N) a).done = false ∧ a ∈ e.sched (t0 + testLen N) ∧
      (StopNow f (labU h a) (others e (t0 + testLen N) a) (sta e (t0 + testLen N) a) ↔
        f + 1 ≤ reports (testSet e view t0 v N 0) (lights e view (t0 + testLen N) v)) := by
  have hL : 1 ≤ testLen N := Nat.le_add_right _ _
  have hu := SizeTestRun.frame' R (dec_hosts f) ha hE hL le_rfl
  have hu' : view (sta e (t0 + testLen N) a) = some _ := hu
  obtain ⟨t', x, b1, b2, b3, b4, b5⟩ := backtest R ha _ _ _ hu' rfl
  have ht : t' = t0 := by dsimp only at b1; omega
  rw [ht] at b5
  have hr := SizeTestRun.reports_own R (dec_hosts f) hinj ha hE
  have hsh : (some (labU h a), sta e (t0 + testLen N) a) = shown e (t0 + testLen N) a :=
    Prod.ext (R.label_true _ ha).symm rfl
  refine ⟨(view_iff.1 hu').2.1, SizeTestRun.active R (dec_hosts f) ha hu, ?_⟩
  rw [← hr]
  have hS : (SizeTestRun.testAt e view (t0 + testLen N) a).S = testSet e view t0 v N 0 := by
    unfold SizeTestRun.testAt; rw [hu]; rfl
  rw [hS]
  unfold StopNow
  rw [hsh]
  constructor
  · rintro ⟨u, c1, -, -, c4⟩
    rw [hu'] at c1; cases c1; exact c4
  · intro h1
    exact ⟨_, hu', rfl, b5.symm.trans hag, h1⟩

/-- **U4, the common stop**: if a nonfaulty agent declares first after round `t`, then all nonfaulty agents
declare after this round, on one node. -/
theorem together (R : ByzRun True f h e F) (hc : w.H.Connected) (hinj : Function.Injective w.labels)
    (hteam : w.team ≤ w.n) (hQ : Quiet e F t) (hb : b ∉ F) (hd : (sta e (t + 1) b).done = true) :
    ∃ v, ∀ y ∉ F, (sta e (t + 1) y).done = true ∧ y ∈ e.sched t ∧ agentPosition e (t + 1) y = v := by
  have h0 := hQ t le_rfl b hb
  have hs : b ∈ e.sched t := by
    by_contra hs
    rw [sleep R hb hs, h0] at hd; cases hd
  have hstop := hd
  rw [(step R hb hs).1, done_dec h0] at hstop
  obtain ⟨u, u1, u2, u3, -⟩ := id hstop
  obtain ⟨t0, x, b1, b2, b3, b4, b5⟩ := backtest R hb _ _ _ u1 rfl
  obtain ⟨t1, i, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := born R hb b2 b3
  have hxN : x.N = guess i := by rw [c3]; rfl
  have hNu : u.N = guess i := b4.symm.trans hxN
  rw [u2, hNu] at b1
  subst c1
  have hsp := of_decide_eq_true (c10.symm.trans (b5.trans u3))
  -- `n` is at most the guess
  have hE : Enters e view (t1 + 1) (agentPosition e (t1 + 1) b) (guess i) 0 b := by
    refine ⟨rfl, ?_⟩
    have : view (shown e (t1 + 1) b).2 = some x := b2
    rw [this, c3]; simp [SizeTestRun.fresh, blank]
  have hag : (sta e (t1 + 1) b).st.agree = true := b5.trans u3
  have hL : 1 ≤ testLen (guess i) := Nat.le_add_right _ _
  subst b1
  have hn : w.n ≤ guess i := SizeTestRun.size_le_of_reports R (dec_hosts f) hinj hc hL le_rfl _
    ((test_end R hinj hb hE hag).2.2.1 hstop)
  -- all nonfaulty agents play stage `i`
  have hw := wk_mem hs
  have hbt : wk e b ≤ t1 := wk_le c2
  have hck : Tm i + (par i).D ≤ t1 - wk e b := by
    obtain ⟨c, hcb⟩ := Nat.exists_eq_add_of_le hbt
    have h1 := c5
    rw [hcb] at h1
    have h2 := (clock_inv R hb hw c h1).1
    rw [← hcb] at h2
    have h3 := c7.due_le
    have h4 := due_ge (par i) (σ := (sta e t1 b).st.slot + 1) (by omega)
    have h5 := D_lt_L (par i)
    have h6 : (par i).T = Tm i := rfl
    omega
  have G := stg_of R hc hn hb hs hQ (by omega)
  have hall := G.enter_all R hc hinj hn hteam (fun s hs => hQ s (by omega)) hb c4 hbt c6 c7 c8 c9 hsp
  refine ⟨agentPosition e t1 b, fun y hy => ?_⟩
  obtain ⟨d1, d2, -⟩ := hall y hy
  obtain ⟨e1, e2, e3⟩ := test_end R hinj hy d1 d2
  have hsy := e3.2 ((test_end R hinj hb (hall b hb).1 (hall b hb).2.1).2.2.1 hstop)
  obtain ⟨s1, s2⟩ := step R hy e2
  rw [dec_stop e1 hsy] at s1 s2
  refine ⟨by rw [s1], e2, s2.trans ?_⟩
  exact SizeTestRun.at_node_end R (dec_hosts f) hinj hy d1

/-- **U5, progress**: in a stage whose guess is at least `n` and at least the label length of some nonfaulty
agent `g`, somebody declares before the stage of any given woken agent `b` ends. -/
theorem progress (R : ByzRun True f h e F) (hc : w.H.Connected) (hinj : Function.Injective w.labels)
    (hteam : w.team ≤ w.n) (hgood : f + 2 ≤ w.goodCount) {g : Agent initU (dec f) Ust.done k} (hg : g ∉ F)
    {i : ℕ} (hn : w.n ≤ guess i) (hgl : Nat.size (labU h g) ≤ guess i) (hb : b ∉ F) (hs : b ∈ e.sched t) :
    ¬ Quiet e F (wk e b + Tm (i + 1)) := by
  classical
  intro hQ
  have hTL := Tm_lt i
  have hDL := D_lt_L (par i)
  have G := stg_of R hc hn hb hs hQ (by omega)
  have h2 := two_le_guess i
  obtain ⟨σ₀, q, r, H, honly, hend⟩ := iso_phase (P := par i) (show 1 ≤ guess i by omega) w.labels hinj
    (hteam.trans hn) (Fin.cast h g) hgl
  have hB : 2 ≤ 2 * (par i).s₀ * windows (par i).N := by
    have := Nat.mul_le_mul (show 2 ≤ 2 * (par i).s₀ from by have := H.s1; omega) (windows_pos (par i).N)
    omega
  have hσ := H.one
  set σ' := σ₀ + 2 * (par i).s₀ * windows (par i).N with hσ'
  have htl : (par i).Tailed σ' := ⟨by omega, H.next_first (show 1 ≤ guess i by omega)⟩
  have hrm := room (i := i) (σ := σ') hend
  have hgb := G.close g hg b hb
  let S := G.setting R hc hinj hn hteam
  -- `g` reaches the end of the phase
  have hhome : (par i).home σ' = (par i).due σ' + testLen (guess i) + guess i * ((par i).D + 1) +
      2 * (par i).X + 4 := by
    have h1 : (par i).start σ' = (par i).due σ' + testLen (guess i) := by
      unfold Par.start; rw [ite_eq_left htl]; rfl
    show (par i).start σ' + guess i * ((par i).D + 1) + 2 * (par i).X + 4 = _
    rw [h1]
  have hdue := due_ge (par i) (σ := σ') (by omega)
  have hT : (par i).T = Tm i := rfl
  have hlu : S.Live (wk e g + (par i).home σ') g :=
    G.live R hc hinj hn hteam hg (fun u hu => hQ u (by omega) g hg) (by omega) (by omega)
  have hcu : (S.st (wk e g + (par i).home σ') g).clock = (par i).T + (wk e g + (par i).home σ' -
      (wk e g + Tm i)) := Setting.clock_eq (R := S) hg hlu
  have hslot : σ' ≤ (S.st (wk e g + (par i).home σ') g).slot :=
    Setting.slot_ge (R := S) hg hlu (by rw [hcu]; omega)
  obtain ⟨v, v1, v2, v3, v4, v5⟩ := tail_entry (R := S) hg htl hlu (Or.inl hslot)
  replace v1 : wk e g + Tm i ≤ v := v1
  have hlv : S.Live v g := hlu.mono v1 v2.le
  have honly' : ∀ a : S.Ag, ((par i).coord σ₀).Matches (S.lab a) ↔ a = g := fun a =>
    (honly _).trans ⟨fun q => Fin.cast_injective h q, fun q => by subst q; rfl⟩
  have hlast := Setting.own_last (R := S) H hg honly' hlv (by omega) (by omega)
  have hsp := stops_of_last_zero (S.card_others v g) hlast
  -- the clock of `g` in this round
  have hsd := (S.sound hg hlv).1.2.2
  rw [v3] at hsd
  have hcv : (S.st v g).clock = (par i).T + (v - (wk e g + Tm i)) := Setting.clock_eq (R := S) hg hlv
  have hle : (S.st v g).clock ≤ (par i).due ((S.st v g).slot + 1) + guess i * ((par i).D + 1) := hsd.2.2
  rw [v4] at hle
  have hvτ : v + 1 + testLen (guess i) + 1 ≤ wk e b + Tm (i + 1) := by omega
  have hstage := (stage_eq R hg (G.woken g hg) (i := i) (hQ v (by omega) g hg) v1 (by omega)).1
  have hall := G.enter_all R hc hinj hn hteam (fun s hs => hQ s (by omega)) hg hstage (by omega) v3 v5
    (by rw [show (sta e v g).st.slot + 1 = σ' from v4]; exact htl)
    (by have : (sta e v g).st.slot + 1 = σ' := v4
        have hend' : σ' ≤ 1 + stageLen (guess i) (guess i) := hend
        omega) hsp
  -- the size test succeeds
  have hcard : f + 2 ≤ (Finset.univ.filter fun a : Agent initU (dec f) Ust.done k => a ∉ F).card := by
    refine hgood.trans ?_
    have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin w.goodCount)))
      (t := Finset.univ.filter fun a : Agent initU (dec f) Ust.done k => a ∉ F)
      (fun j => ⟨j.val, (j.isLt.trans_le w.hgoodCount).trans_eq h.symm⟩)
      (fun j _ => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hF =>
        R.good _ hF (Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩)⟩))
      (fun j _ j' _ hj => Fin.ext
        (congrArg (fun x : Agent initU (dec f) Ust.done k => x.val) hj))
    simpa using this
  have hrep := SizeTestRun.exact_reports R (dec_hosts f) hinj hc hn (hteam.trans hn)
    (P := Finset.univ.filter fun a : Agent initU (dec f) Ust.done k => a ∉ F)
    (fun j hj => ⟨(Finset.mem_filter.1 hj).2, (hall j (Finset.mem_filter.1 hj).2).1⟩) hcard
  obtain ⟨d1, d2, -⟩ := hall g hg
  obtain ⟨e1, e2, e3⟩ := test_end R hinj hg d1 d2
  have hdone := hQ (v + 1 + testLen (guess i) + 1) hvτ g hg
  rw [(step R hg e2).1, dec_stop e1 (e3.2 (by omega))] at hdone
  cases hdone

/-- **U4 and U5 with the time**: all nonfaulty agents declare after one round, on one node, and none
before; the own clock of any woken nonfaulty agent `b` is then at most `Tm (i + 1)`. -/
theorem common_stop (R : ByzRun True f h e F) (hc : w.H.Connected) (hinj : Function.Injective w.labels)
    (hteam : w.team ≤ w.n) (hgood : f + 2 ≤ w.goodCount) {g : Agent initU (dec f) Ust.done k} (hg : g ∉ F)
    {i : ℕ} (hn : w.n ≤ guess i) (hgl : Nat.size (labU h g) ≤ guess i) (hb : b ∉ F) (hs : b ∈ e.sched t) :
    ∃ S v, S ≤ wk e b + Tm (i + 1) ∧
      (∀ y ∉ F, y ∈ e.sched S ∧ (sta e S y).done = true ∧ agentPosition e S y = v) ∧
      ∀ t < S, ∀ y ∉ F, (sta e t y).done = false := by
  classical
  have hex : ∃ t, t ≤ wk e b + Tm (i + 1) ∧ ∃ y ∉ F, (sta e t y).done = true := by
    by_contra hno
    refine progress R hc hinj hteam hgood hg hn hgl hb hs fun t ht y hy => ?_
    by_contra h1
    exact hno ⟨t, ht, y, hy, by simpa using h1⟩
  obtain ⟨hle, y0, hy0, hd0⟩ := Nat.find_spec hex
  have hbef : ∀ t < Nat.find hex, ∀ y ∉ F, (sta e t y).done = false := fun t ht y hy => by
    by_contra h1
    exact Nat.find_min hex ht ⟨by omega, y, hy, by simpa using h1⟩
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    rw [h0, before R hy0 (Nat.zero_le _)] at hd0; cases hd0
  rw [hm] at hle hd0 hbef
  obtain ⟨v, hv⟩ := together R hc hinj hteam (fun t ht => hbef t (by omega)) hy0 hd0
  exact ⟨m + 1, v, hle, fun y hy =>
    ⟨R.wake.1 _ _ (hv y hy).2.1, (hv y hy).1, (hv y hy).2.2⟩, hbef⟩

end run

/-! ## E. The theorem -/

/-- **[Dieudonne2014Mischief], Theorem 3.10 (p. 1:14)**: the size is unknown, at most `f` weakly Byzantine
agents, `f` known, at least `f + 2` good agents: all good agents stop together on one node, in a time
polynomial in `n` and the length of the largest good label, counted from the first wake-up of a good agent.
The polynomial does not depend on `f`. PROVED by another algorithm than the source's. -/
theorem dieudonne310_strictTime : dieudonne310StrictTime := by
  obtain ⟨E, hE⟩ := stage_time
  refine ⟨2 ^ E, E, fun f hf => ?_⟩
  let alg : (FwUW.model f).Algo := ⟨progU f, groupProgram_admissible _ _ _ rfl⟩
  refine ⟨alg, coversEvery_FwUW f (f + 2) (Nat.succ_pos _) alg, ?_⟩
  rintro w ⟨hag, hok⟩ ⟨hg, ht, -⟩
  have hinj : Function.Injective w.labels := hok.2.1
  have hc : w.H.Connected := hok.2.2.2.2.2.2.1 trivial
  have hteam : w.team ≤ w.n := SizeTestRun.team_le (weak_start_injective f w hok)
  have hstop : SimultaneousStopWithin parts_weakU (axes_weakU f)
      ((progU f).runAlgorithm w.team) w ((time310 (2 ^ E) E w : ℕ) : ℕ∞) := by
    intro h e h1 h2 h3
    obtain ⟨F, R⟩ := (weak_iff f h).1 ⟨h1, h2, h3⟩
    have hgF : ∀ i ∈ goodTeamOf (p := ((progU f).runAlgorithm w.team).program) (w := w), i ∉ F :=
      fun i hi hiF => R.good i hiF hi
    obtain ⟨⟨i0, hi0, hw0⟩, -⟩ := firstGoodWake_spec h1
    obtain ⟨i, hi1, hi2⟩ := hE (max w.n (goodLabelLen w))
    have hlen : Nat.size (labU h i0) ≤ goodLabelLen w := Nat.size_le_size
      (Finset.le_sup (f := w.labels) (Finset.mem_filter.2
        ⟨Finset.mem_univ (Fin.cast h i0), (Finset.mem_filter.1 hi0).2⟩))
    obtain ⟨S, v, hS, hall, hbef⟩ := common_stop R hc hinj hteam hg (hgF i0 hi0)
      ((le_max_left _ _).trans hi1) (hlen.trans ((le_max_right _ _).trans hi1)) (hgF i0 hi0) hw0
    refine ⟨S, ?_, ⟨v, fun t ht i hi => ?_⟩, fun i hi => ⟨(hall i (hgF i hi)).1, ?_⟩,
      fun t ht i hi _ => ?_⟩
    · have a1 : wk e i0 ≤ firstGoodWake e := wk_le hw0
      have a2 : Tm (i + 1) ≤ time310 (2 ^ E) E w := by
        refine hi2.trans ?_
        unfold time310
        rw [← Nat.mul_pow]
        refine Nat.pow_le_pow_left ?_ E
        have : instanceSize w = w.n := rfl
        rw [this]
        rcases max_cases w.n (goodLabelLen w) with ⟨h4, -⟩ | ⟨h4, -⟩ <;> rw [h4] <;> omega
      have a3 : S ≤ firstGoodWake e + time310 (2 ^ E) E w := by omega
      exact_mod_cast a3
    · exact (frozen R (hgF i hi) (hall i (hgF i hi)).2.1 ht).2.trans (hall i (hgF i hi)).2.2
    · exact (hall i (hgF i hi)).2.1
    · exact hbef t ht i (hgF i hi)
  have hreg : parts_weakU.RegBoundedOnW (axes_weakU f) w ((progU f).runAlgorithm w.team).program := by
    obtain ⟨i, hi1, -⟩ := hE (max w.n (Finset.univ.sup fun j => Nat.size (w.labels j)))
    refine regBounded_weak initU (dec f) Ust.done w f w.team (Tm (i + 1)) (dec_capped f w) ?_
    intro h e F R y hy t
    obtain ⟨t', g, hg1, hg2⟩ := R.wake.2.2
    have hgF : g ∉ F := fun hF => R.good g hF hg1
    have hlen : ∀ a, Nat.size (labU h a) ≤ guess i := fun a =>
      (Finset.le_sup (f := fun j => Nat.size (w.labels j)) (Finset.mem_univ (Fin.cast h a))).trans
        ((le_max_right _ _).trans hi1)
    have hn : w.n ≤ guess i := (le_max_left _ _).trans hi1
    obtain ⟨S₀, v₀, -, hall₀, -⟩ := common_stop R hc hinj hteam hg hgF hn (hlen g) hgF hg2
    obtain ⟨S, v, hS, hall, -⟩ := common_stop R hc hinj hteam hg hgF hn (hlen g) hy (hall₀ y hy).1
    have hage : ∀ s, age e s y = s - wk e y := fun s =>
      age_eq_sub R.wake.1 (wk_mem (hall₀ y hy).1) (fun r hr hm => absurd (wk_le hm) (not_le.2 hr)) s
    rcases le_total t S with hle | hle
    · exact ⟨t, le_rfl, by rw [hage]; omega, rfl⟩
    · exact ⟨S, hle, by rw [hage]; omega, (frozen R hy (hall y hy).2.1 hle).1⟩
  refine ⟨⟨?_, ⟨(fun h => by cases h), hreg⟩, (fun h => by cases h), (fun h => by cases h),
    fun h e h1 h2 h3 => ?_⟩, hstop⟩
  · exact hag.symm ▸ rfl
  · obtain ⟨S, -, hS⟩ := hstop h e h1 h2 h3
    exact ⟨S, holdsAt_weakU e S hS⟩

/-- [Dieudonne2014Mischief], Theorem 3.10 (p. 1:14), with the time of the model. PROVED. -/
theorem dieudonne310_time : dieudonne310Time := dieudonne310Time_of_strict dieudonne310_strictTime

end MobilityMatters.Survey.GatheringGraphs.FaultBudget.WeakUnknown
