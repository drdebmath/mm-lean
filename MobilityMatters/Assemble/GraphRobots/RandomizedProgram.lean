module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.Ring.Base

@[expose] public section

/-!
# Randomized programs for the graph-robot engine on the ring (hub task #798, graphrobots finding 13)

**The finding (GR-random, `engine_findings.json:468`; ruling of hub task #298, 22 Nov 2026).**
The programs of the graph-robot engine (`GraphRobotProgram`, `Assumptions/Model/Topology/Ring/Base.lean`)
have no random source: `compute` is a function of the state and the φ-hop view, and
`scripts/generate_models.py` skips `algorithm = randomized` (`UNIMPLEMENTED_VALUES`).  The only
variant this skips on this engine is `oblivious-exploration/ring-randomized-ssync` (the affected
variant builder): it has **no generated model**, and its rows are definitions over an arbitrary
`M` tied to the survey only by the label equality `M.assumptions = …`.  **A proof over a
hand-chosen `M` does not count**; FAITHFUL can only mean the shape of the statement.

**The source reading** (only the theorems the finding affects).

| Source | Statement and quantifiers | Lean here | Status |
|---|---|---|---|
| S1 [Devismes2013Probabilistic] (report RR-6838, 2009) Thm 3, p.23 | ∀ n > 8, every towerless start, every computation under a fair distributed (SSYNC, atomic) scheduler (§2 pp.5-7) of Algorithm 1 with 4 robots terminates with probability 1 and visits every node | none (row R1) | WITHHELD (STATED ONLY in the claims file) |
| S2 same report, Cor 2, p.15 | ∀ k < 4, ∀ n > k: no (even probabilistic) exploration protocol for k robots on an n-ring | none (row R3) | WITHHELD; FAITHFUL in shape only |
| S3 [Devismes2010Small] Thm 5, p.5 | Algorithm 1 explores with probability 1 with 4 robots on rings with 4 < n ≤ 8 (§2 p.2: SSYNC, weak multiplicity, no overcrowded start) | none (row R2) | WITHHELD (STATED ONLY) |
| robots' coins (§2 of both sources) | each activated robot draws one fresh random bit | `GraphRobotRandomizedProgram.compute` (one `Bool` per activation) | DEFINITION |

Rows of `ring-randomized-ssync`: R1 (S1, `8 < size`) and R2 (S3, `4 < size ≤ 8`) WITHHELD / STATED
ONLY; R3 (S2) WITHHELD, FAITHFUL in shape only (uniform reading, weaker than the per-`n` Cor 2);
R4 (`AgentComplexityIsOn (4 < size) 4`) WITHHELD (its upper half combines two algorithms by case on
`n` and carries the R1 flag); R5 (time `unknown`) no declaration; R6 (open question) text only,
counted as VACUOUS, never as proved.  **Flag (#298 ruling):** possible gap in the report's proof
of Lemma 7, case 4(c), printed p.21 (see the trap of `Theorems/RingProbabilisticTime.lean`).
No row is proved in this file.

**What this file adds (a component, no model).**
* `GraphRobotRandomizedProgram`: a `GraphRobotProgram` whose *Compute* also reads one fresh coin
  per activation; `step` is its *Compute* as a `Graphs.RandomizedStep`.
* `RingAdversary`: the adversary (activated set and frames) of a round is a function of the round,
  the current configuration and the earlier configurations only; it never reads a coin.
* `roundStep`, `history`, `randomizedRun`: the SSYNC round run of `Common/Round` in which the
  activated robot `i` of round `t` reads the coin `coins t i`.
* `ofDeterministic`: a deterministic program ignores its coin.

**Theorems (PROVED, standard axioms only).**
* T1 (the older reading recovered on its subcase `algorithm = deterministic`):
  `roundStep_ofDeterministic` (the round is `Common.step` of `p.toAlgorithm`),
  `run_ofDeterministic` (every randomized run of `ofDeterministic p` is an `Execution` of
  `p.toAlgorithm`), `execution_eq_randomizedRun` (every `Execution` of `p.toAlgorithm` is such a
  run), `randomizedRun_coinBlind` (the run of a coin-blind program does not depend on the coins),
  `coinBlind_iff` (coin-blind programs are exactly the deterministic ones).
* T2 (one separating execution): `coinStep_separating` on the ring of `3` nodes, one robot, all
  activated, identity frames: coins `true` and `false` give different positions after one round;
  hence `coinStep_not_coinBlind` and `not_deterministic_coinStep`.
* T3 (bridge of rule 4(c) of `Theorems/RingProbabilisticTime.lean` to `Conf.step`): split off as a
  sibling subtask (HopView-to-Gaps translation), not in this file.

**Not done here.**  No generated model reads this component; removing the `UNIMPLEMENTED_VALUES`
entry and teaching the graphrobots assembler about it needs coordinated generator scope (patch text
posted on #798).  Almost-sure success (`SolvesAS`) and expected time are NOT STATED here (ruling of
8 Dec 2026).  Ring only: grid and triangular programs are other types.
-/

namespace MobilityMatters.Assemble.GraphRobots

open MobilityMatters.Common
open MobilityMatters.Graphs

/-- A **randomized program** of the robots on a ring, with `c` colours and `K` states: the fields
of `GraphRobotProgram`, whose *Compute* also reads one fresh private coin (`Bool`) per activation
([Devismes2013Probabilistic] §2, [Devismes2010Small] §2).  A stopped robot stays and keeps its
state whatever its coin. -/
structure GraphRobotRandomizedProgram (c K : ℕ) where
  /-- the number of robots the program uses -- the measure `k` -/
  robots : ℕ
  /-- the initial configuration the program prescribes (read under a designated start) -/
  initPos : ∀ (n : ℕ), 2 ≤ n → Fin robots → Fin n
  /-- the internal state before the first round -/
  init : Fin K
  /-- the colour a robot shows before its first Compute -/
  initLight : Fin c
  /-- the *Compute* phase: state, φ-hop view and the fresh coin of the activation -/
  compute : ∀ (n : ℕ), Fin K → HopView (Fin n) (Fin c) → Bool →
    Fin K × Fin c × RobotAct (Fin n)
  /-- the states of a robot that has stopped for good -/
  stopped : Fin K → Prop
  /-- a stopped robot does not move and keeps its state, at both coin values -/
  staysWhenStopped : ∀ (n : ℕ) (s : Fin K) (v : HopView (Fin n) (Fin c)) (coin : Bool),
    stopped s → (compute n s v coin).1 = s ∧ (compute n s v coin).2.2 = .stay

/-- The configurations of `k` robots with `c` colours and `K` states on the ring of `n` nodes. -/
abbrev RingConfig (n : ℕ) (hn : 2 ≤ n) (φ c K k : ℕ) : Type :=
  Configuration (graphSystem n hn φ (Fin c) k) (Fin K)

/-- The **adversary** of a randomized run: in round `t` it chooses the activated robots and the
frames as a function of `t`, of the current configuration and of the list of the earlier
configurations (most recent first) only.  It is never given a coin: it cannot read the coins of
the current round or of a future round, only their past effect on the configurations. -/
structure RingAdversary (n : ℕ) (hn : 2 ≤ n) (φ c K k : ℕ) where
  /-- the activated set and the frames of round `t` -/
  choose : ℕ → RingConfig n hn φ c K k → List (RingConfig n hn φ c K k) →
    Set (Fin k) × (graphSystem n hn φ (Fin c) k).Adv

namespace GraphRobotRandomizedProgram

variable {c K : ℕ}

/-- **The bridge to `Graphs.RandomizedStep`**: the *Compute* of a randomized program as the
randomized step of `Graphs/Agents.lean` (state, observation, coin). -/
def step (r : GraphRobotRandomizedProgram c K) (n : ℕ) :
    Graphs.RandomizedStep (Fin K) (HopView (Fin n) (Fin c)) (Fin c × RobotAct (Fin n)) :=
  fun s v b => ((r.compute n s v b).1, (r.compute n s v b).2)

/-- The program run with the coin fixed to `b`: a deterministic program of the engine. -/
def atCoin (r : GraphRobotRandomizedProgram c K) (b : Bool) : GraphRobotProgram c K where
  robots := r.robots
  initPos := r.initPos
  init := r.init
  initLight := r.initLight
  compute := fun n s v => r.compute n s v b
  stopped := r.stopped
  staysWhenStopped := fun n s v h => r.staysWhenStopped n s v b h

/-- The program **ignores its coin**: the value `deterministic` of the axis `algorithm`. -/
def CoinBlind (r : GraphRobotRandomizedProgram c K) : Prop :=
  ∀ n s v, r.compute n s v true = r.compute n s v false

/-- A coin-blind program computes the same at every coin. -/
theorem CoinBlind.compute_eq {r : GraphRobotRandomizedProgram c K} (h : r.CoinBlind)
    (n : ℕ) (s : Fin K) (v : HopView (Fin n) (Fin c)) (b b' : Bool) :
    r.compute n s v b = r.compute n s v b' := by
  cases b <;> cases b' <;> first | rfl | exact h n s v | exact (h n s v).symm

/-- **One SSYNC round with coins**: every robot of `active` performs one atomic
Look–Compute–Move cycle, reading its coin `coins i`; the others are left as they were.  This is
`Common.step` with a per-robot coin. -/
noncomputable def roundStep (r : GraphRobotRandomizedProgram c K) (n : ℕ) (hn : 2 ≤ n) (φ : ℕ)
    (active : Set (Fin r.robots)) (adv : (graphSystem n hn φ (Fin c) r.robots).Adv)
    (coins : Fin r.robots → Bool) (cf : RingConfig n hn φ c K r.robots) :
    RingConfig n hn φ c K r.robots :=
  open Classical in
  fun i =>
    if i ∈ active then
      let out := r.compute n (cf i).2
        ((graphSystem n hn φ (Fin c) r.robots).look adv (fun j => (cf j).1) i) (coins i)
      (((graphSystem n hn φ (Fin c) r.robots).move adv (fun j => (cf j).1) i out.2.2, out.2.1),
        out.1)
    else
      cf i

/-- An activated robot moves to the node its *Move* returns, read with its coin. -/
theorem roundStep_active_position (r : GraphRobotRandomizedProgram c K) (n : ℕ) (hn : 2 ≤ n)
    (φ : ℕ) (active : Set (Fin r.robots)) (adv : (graphSystem n hn φ (Fin c) r.robots).Adv)
    (coins : Fin r.robots → Bool) (cf : RingConfig n hn φ c K r.robots) {i : Fin r.robots}
    (hi : i ∈ active) :
    (r.roundStep n hn φ active adv coins cf i).1.1 =
      (graphSystem n hn φ (Fin c) r.robots).move adv (fun j => (cf j).1) i
        (r.compute n (cf i).2
          ((graphSystem n hn φ (Fin c) r.robots).look adv (fun j => (cf j).1) i) (coins i)).2.2 := by
  simp only [roundStep, ite_eq_left hi]

/-- The **history** of a randomized run: the configuration at the beginning of round `t` and the
list of the earlier configurations (most recent first).  Round `t` reads the coins `coins t`. -/
noncomputable def history (r : GraphRobotRandomizedProgram c K) (n : ℕ) (hn : 2 ≤ n) (φ : ℕ)
    (A : RingAdversary n hn φ c K r.robots) (c0 : RingConfig n hn φ c K r.robots)
    (coins : ℕ → Fin r.robots → Bool) :
    ℕ → RingConfig n hn φ c K r.robots × List (RingConfig n hn φ c K r.robots)
  | 0 => (c0, [])
  | t + 1 =>
      let h := history r n hn φ A c0 coins t
      let ch := A.choose t h.1 h.2
      (r.roundStep n hn φ ch.1 ch.2 (coins t) h.1, h.1 :: h.2)

/-- The **randomized run**: the configuration at the beginning of round `t`. -/
noncomputable def randomizedRun (r : GraphRobotRandomizedProgram c K) (n : ℕ) (hn : 2 ≤ n)
    (φ : ℕ) (A : RingAdversary n hn φ c K r.robots) (c0 : RingConfig n hn φ c K r.robots)
    (coins : ℕ → Fin r.robots → Bool) (t : ℕ) : RingConfig n hn φ c K r.robots :=
  (r.history n hn φ A c0 coins t).1

/-- The randomized run at round `0` is the initial configuration `c0`, for every program, adversary and coin stream (holds by `rfl`). -/
theorem randomizedRun_zero (r : GraphRobotRandomizedProgram c K) (n : ℕ) (hn : 2 ≤ n)
    (φ : ℕ) (A : RingAdversary n hn φ c K r.robots) (c0 : RingConfig n hn φ c K r.robots)
    (coins : ℕ → Fin r.robots → Bool) : r.randomizedRun n hn φ A c0 coins 0 = c0 := rfl

/-- One step of the randomized run: the configuration at round `t + 1` is `roundStep` applied to the configuration of round `t`, with the activated set and frames that the adversary `A` chose in round `t` from the history, and the coins `coins t` (holds by `rfl`). -/
theorem randomizedRun_succ (r : GraphRobotRandomizedProgram c K) (n : ℕ) (hn : 2 ≤ n)
    (φ : ℕ) (A : RingAdversary n hn φ c K r.robots) (c0 : RingConfig n hn φ c K r.robots)
    (coins : ℕ → Fin r.robots → Bool) (t : ℕ) :
    r.randomizedRun n hn φ A c0 coins (t + 1) =
      r.roundStep n hn φ
        (A.choose t (r.history n hn φ A c0 coins t).1 (r.history n hn φ A c0 coins t).2).1
        (A.choose t (r.history n hn φ A c0 coins t).1 (r.history n hn φ A c0 coins t).2).2
        (coins t) (r.randomizedRun n hn φ A c0 coins t) := rfl

/-- The round of a coin-blind program does not depend on the coins. -/
theorem roundStep_coinBlind {r : GraphRobotRandomizedProgram c K} (h : r.CoinBlind)
    (n : ℕ) (hn : 2 ≤ n) (φ : ℕ) (active : Set (Fin r.robots))
    (adv : (graphSystem n hn φ (Fin c) r.robots).Adv) (κ κ' : Fin r.robots → Bool)
    (cf : RingConfig n hn φ c K r.robots) :
    r.roundStep n hn φ active adv κ cf = r.roundStep n hn φ active adv κ' cf := by
  funext i
  unfold roundStep
  split_ifs
  · exact congrArg (fun out : Fin K × Fin c × RobotAct (Fin n) =>
      (((graphSystem n hn φ (Fin c) r.robots).move adv (fun j => (cf j).1) i out.2.2, out.2.1),
        out.1))
      (h.compute_eq n (cf i).2
        ((graphSystem n hn φ (Fin c) r.robots).look adv (fun j => (cf j).1) i) (κ i) (κ' i))
  · rfl

/-- **The run of a coin-blind program does not depend on the coins.** -/
theorem history_coinBlind {r : GraphRobotRandomizedProgram c K} (h : r.CoinBlind)
    (n : ℕ) (hn : 2 ≤ n) (φ : ℕ) (A : RingAdversary n hn φ c K r.robots)
    (c0 : RingConfig n hn φ c K r.robots) (coins coins' : ℕ → Fin r.robots → Bool) :
    ∀ t, r.history n hn φ A c0 coins t = r.history n hn φ A c0 coins' t
  | 0 => rfl
  | t + 1 => by
      have ih := history_coinBlind h n hn φ A c0 coins coins' t
      show (r.roundStep n hn φ _ _ (coins t) (r.history n hn φ A c0 coins t).1,
          (r.history n hn φ A c0 coins t).1 :: (r.history n hn φ A c0 coins t).2) =
        (r.roundStep n hn φ _ _ (coins' t) (r.history n hn φ A c0 coins' t).1,
          (r.history n hn φ A c0 coins' t).1 :: (r.history n hn φ A c0 coins' t).2)
      rw [ih, roundStep_coinBlind h n hn φ _ _ (coins t) (coins' t)]

/-- **The randomized run of a coin-blind program does not depend on the coins.** -/
theorem randomizedRun_coinBlind {r : GraphRobotRandomizedProgram c K} (h : r.CoinBlind)
    (n : ℕ) (hn : 2 ≤ n) (φ : ℕ) (A : RingAdversary n hn φ c K r.robots)
    (c0 : RingConfig n hn φ c K r.robots) (coins coins' : ℕ → Fin r.robots → Bool) (t : ℕ) :
    r.randomizedRun n hn φ A c0 coins t = r.randomizedRun n hn φ A c0 coins' t := by
  unfold randomizedRun
  rw [history_coinBlind h n hn φ A c0 coins coins' t]

/-- A **deterministic program read as a randomized one**: it ignores its coin. -/
def ofDeterministic (p : GraphRobotProgram c K) : GraphRobotRandomizedProgram c K where
  robots := p.robots
  initPos := p.initPos
  init := p.init
  initLight := p.initLight
  compute := fun n s v _ => p.compute n s v
  stopped := p.stopped
  staysWhenStopped := fun n s v _ h => p.staysWhenStopped n s v h

/-! ## T1: the older reading recovered on the deterministic subcase -/

/-- The randomized step of a deterministic program is `DeterministicStep.toRandomized`. -/
theorem ofDeterministic_step (p : GraphRobotProgram c K) (n : ℕ) :
    (ofDeterministic p).step n =
      Graphs.DeterministicStep.toRandomized
        (fun s v => ((p.compute n s v).1, (p.compute n s v).2)) := rfl

/-- A deterministic program read as randomized ignores its coin. -/
theorem ofDeterministic_coinBlind (p : GraphRobotProgram c K) :
    (ofDeterministic p).CoinBlind := fun _ _ _ => rfl

/-- A deterministic program read as randomized, run at any coin, is the program itself. -/
theorem atCoin_ofDeterministic (p : GraphRobotProgram c K) (b : Bool) :
    (ofDeterministic p).atCoin b = p := by
  cases p; rfl

/-- **The deterministic subcase is exactly the coin-blind programs.** -/
theorem coinBlind_iff (r : GraphRobotRandomizedProgram c K) :
    r.CoinBlind ↔ ∃ p : GraphRobotProgram c K, ofDeterministic p = r := by
  constructor
  · intro h
    refine ⟨r.atCoin false, ?_⟩
    cases r with
    | mk robots initPos init initLight compute stopped stays =>
      show GraphRobotRandomizedProgram.mk _ _ _ _ _ _ _ =
        GraphRobotRandomizedProgram.mk _ _ _ _ _ _ _
      congr 1
      funext n s v b
      cases b
      · rfl
      · exact (h n s v).symm
  · rintro ⟨p, rfl⟩
    exact ofDeterministic_coinBlind p

/-- **T1, the round**: a round of a deterministic program read as randomized is the round
`Common.step` of `p.toAlgorithm`, whatever the coins. -/
theorem roundStep_ofDeterministic (p : GraphRobotProgram c K) (n : ℕ) (hn : 2 ≤ n) (φ : ℕ)
    (active : Set (Fin p.robots)) (adv : (graphSystem n hn φ (Fin c) p.robots).Adv)
    (coins : Fin p.robots → Bool) (cf : RingConfig n hn φ c K p.robots) :
    (ofDeterministic p).roundStep n hn φ active adv coins cf =
      Common.step (graphSystem n hn φ (Fin c) p.robots) (p.toAlgorithm n hn φ) active adv cf :=
  rfl

/-- **T1 (`run_ofDeterministic`)**: for every adversary, start and coin stream, the randomized
run of a deterministic program read as randomized is an execution (`Common.Execution`) of the
deterministic algorithm `p.toAlgorithm`, with the schedule and the frames the adversary chose. -/
theorem run_ofDeterministic (p : GraphRobotProgram c K) (n : ℕ) (hn : 2 ≤ n) (φ : ℕ)
    (A : RingAdversary n hn φ c K p.robots) (c0 : RingConfig n hn φ c K p.robots)
    (coins : ℕ → Fin p.robots → Bool) :
    ∃ e : p.Execution n hn φ,
      (∀ t, e.conf t = (ofDeterministic p).randomizedRun n hn φ A c0 coins t) ∧
      ∀ t, (e.sched t, e.adv t) =
        A.choose t ((ofDeterministic p).history n hn φ A c0 coins t).1
          ((ofDeterministic p).history n hn φ A c0 coins t).2 :=
  ⟨{ conf := (ofDeterministic p).randomizedRun n hn φ A c0 coins
     sched := fun t => (A.choose t ((ofDeterministic p).history n hn φ A c0 coins t).1
          ((ofDeterministic p).history n hn φ A c0 coins t).2).1
     adv := fun t => (A.choose t ((ofDeterministic p).history n hn φ A c0 coins t).1
          ((ofDeterministic p).history n hn φ A c0 coins t).2).2
     step_eq := fun t => roundStep_ofDeterministic p n hn φ _ _ (coins t) _ },
   fun _ => rfl, fun _ => rfl⟩

/-- The oblivious adversary that replays the schedule and the frames of an execution. -/
def replay {p : GraphRobotProgram c K} {n : ℕ} {hn : 2 ≤ n} {φ : ℕ}
    (e : p.Execution n hn φ) : RingAdversary n hn φ c K p.robots :=
  ⟨fun t _ _ => (e.sched t, e.adv t)⟩

/-- **T1, converse**: every execution of `p.toAlgorithm` is the randomized run of
`ofDeterministic p`, from its initial configuration, under the adversary that replays its
schedule and frames, for every coin stream. -/
theorem execution_eq_randomizedRun (p : GraphRobotProgram c K) (n : ℕ) (hn : 2 ≤ n) (φ : ℕ)
    (e : p.Execution n hn φ) (coins : ℕ → Fin p.robots → Bool) :
    ∀ t, e.conf t = (ofDeterministic p).randomizedRun n hn φ (replay e) (e.conf 0) coins t
  | 0 => rfl
  | t + 1 => by
      rw [e.step_eq t, execution_eq_randomizedRun p n hn φ e coins t]
      exact (roundStep_ofDeterministic p n hn φ _ _ (coins t) _).symm

/-! ## T2: one separating execution -/

/-- The **coin step**: one robot, one colour, one state; on a coin `true` it steps to the next
node of its frame (`origin + 1`), on a coin `false` it stays.  It never stops. -/
def coinStep : GraphRobotRandomizedProgram 1 1 where
  robots := 1
  initPos := fun _ _ _ => ⟨0, by omega⟩
  init := 0
  initLight := 0
  compute := fun n s v b =>
    (s, 0, if b then .step ⟨(v.origin.val + 1) % n, Nat.mod_lt _ v.origin.pos⟩ else .stay)
  stopped := fun _ => False
  staysWhenStopped := fun _ _ _ _ h => h.elim

/-- The adversary of the separating execution on the ring of `3` nodes: every robot is activated
in every round, and every frame is the identity. -/
def allIdentity (φ : ℕ) : RingAdversary 3 (by decide) φ 1 1 coinStep.robots :=
  ⟨fun _ _ _ => (Set.univ, fun _ => Frame.identity _)⟩

/-- The start of the separating execution: the robot on node `0`. -/
def coinStart (φ : ℕ) : RingConfig 3 (by decide) φ 1 1 coinStep.robots :=
  fun _ => (((0 : Fin 3), (0 : Fin 1)), (0 : Fin 1))

/-- **T2, the separating execution.**  On the ring of `3` nodes, with the robot of `coinStep` on
node `0`, activated with the identity frame: after one round the robot is on node `1` when its
coin is `true`, and on node `0` when its coin is `false`. -/
theorem coinStep_separating (φ : ℕ) :
    (coinStep.randomizedRun 3 (by decide) φ (allIdentity φ) (coinStart φ)
        (fun _ _ => true) 1 ⟨0, Nat.one_pos⟩).1.1 = (1 : Fin 3) ∧
    (coinStep.randomizedRun 3 (by decide) φ (allIdentity φ) (coinStart φ)
        (fun _ _ => false) 1 ⟨0, Nat.one_pos⟩).1.1 = (0 : Fin 3) := by
  constructor
  · refine (roundStep_active_position _ _ _ _ _ _ _ _ (Set.mem_univ _)).trans ?_
    simp only [graphSystem, robotSystem, hopView, allIdentity, coinStart, history, coinStep,
      Frame.identity, ite_true, id]
    split_ifs with hadj
    · rfl
    · exact absurd (by decide : (RobotRing 3).Adj (0 : Fin 3) (1 : Fin 3)) hadj
  · exact (roundStep_active_position _ _ _ _ _ _ _ _ (Set.mem_univ _)).trans rfl

/-- The coin step is **not** coin-blind (its run depends on the coins). -/
theorem coinStep_not_coinBlind : ¬ coinStep.CoinBlind := by
  intro h
  have h1 := (coinStep_separating 0).1
  rw [randomizedRun_coinBlind h 3 (by decide) 0 (allIdentity 0) (coinStart 0)
    (fun _ _ => true) (fun _ _ => false) 1] at h1
  have h2 := (coinStep_separating 0).2
  rw [h1] at h2
  exact absurd h2 (by decide : (1 : Fin 3) ≠ 0)

/-- **T2 (`not_deterministic_coinStep`)**: no deterministic program of the engine, read as a
randomized one, is the coin step. -/
theorem not_deterministic_coinStep :
    ¬ ∃ p : GraphRobotProgram 1 1, ofDeterministic p = coinStep := fun h =>
  coinStep_not_coinBlind ((coinBlind_iff coinStep).2 h)

end GraphRobotRandomizedProgram

end MobilityMatters.Assemble.GraphRobots
