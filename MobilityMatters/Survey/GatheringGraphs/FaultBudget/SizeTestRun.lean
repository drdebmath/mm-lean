module

public import MobilityMatters.Survey.GatheringGraphs.FaultBudget.Shared
public import MobilityMatters.Survey.GatheringGraphs.FaultBudget.SizeTest
public import MobilityMatters.Assemble.GraphAgents.Execution
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# The size test, played by a group of agents in the engine

Under weak Byzantine faults, the agents that show round `0` of one test at a node `v` in one round
form the **test set** `S`, a list of labels. The test then has one turn of `turnLen N` rounds for each
label of `S`, in increasing order: the agent whose turn it is explores by the rule of `SizeTest.lean`,
the others of `S` stay at `v`. The token bit of the explorer is "at least `f + 1` labels of `S` other
than mine are here". A test takes `testLen N = 1 + N * turnLen N` rounds. If `S` has fewer than `f + 2`
or more than `N` labels, nobody explores and nobody succeeds.

`testStep` is one round of an agent. A rule `dec` with a projection `view : St → Option Test` carries
out tests if `Hosts f init dec view`; nothing else is asked of `dec`. So a test can follow any window of
any phase, and nonfaulty agents may be in different tests, stages or phases at the same time.

**Sources.** The test is ours: points (b), (c) and U1, U2, U3, U5 of the contract of hub task #7075
(25 Dec 2026), for an algorithm that replaces the one of [Dieudonne2014Mischief], Theorem 3.10
(p. 1:14; weakly Byzantine agents and local views p. 1:3). The printed algorithm is not formalised.

**Status.** `R`: `e` is an admitted wake run with at most `f` weakly Byzantine agents, set `F`. `H`: the
rule hosts the test (`Hosts`). `hinj`: the labels are distinct. `hc`: the graph is connected. `he`: agent
`i` shows round `0` of the test `(N, key)` at `v` in round `t0` (`Enters`). `hi`: `i` is nonfaulty.

| source | Lean name | status |
|---|---|---|
| #7075 (b), (c): the rule and its interface | `Test`, `testStep`, `Hosts`, `reports` | DEFINED |
| #7075 U1: labels of `S` = agents that entered | `mem_testSet`, `length_testSet_le` | PROVED; `R`, for the first also `hinj` |
| #7075 U1: same `S`, same round of the test | `frame` | PROVED; `R`, `H`, `hi`, `he` |
| #7075 U1: at `v` outside the own turn, and at the end | `at_node`, `at_node_end` | PROVED; `R`, `H`, `hinj`, `hi`, `he` |
| #7075 U1: the token proves the node | `token_sound` | PROVED; `R`, `H`, `hinj`, and it is the turn of `i` |
| #7075 (c): one agent through one test | `journey` | PROVED; `R`, `H`, `hinj`, `hi`, `he`, `S` has a valid size |
| #7075 U2: success gives `n ≤ N` | `size_le_of_success` | PROVED; `R`, `H`, `hinj`, `hc`, `hi`, `he` |
| #7075 U3: `f + 1` reports give `n ≤ N` | `size_le_of_reports` | PROVED; `R`, `H`, `hinj`, `hc`; at any node, in rounds `1` to `testLen N` |
| #7075 U5: exactness | `exact_success`, `exact_reports` | PROVED; `R`, `H`, `hinj`, `hc`, `n ≤ N`, team at most `N`, at least `f + 2` nonfaulty agents entered; `exact_success` also `hi`, `he` |
| ours: all nonfaulty agents of the test count the same reports at its end | `reports_own` | PROVED; `R`, `H`, `hinj`, `hi`, `he` |
| ours: distinct starts give a team of at most `n` | `team_le` | PROVED; `w.start` injective |
| ours: finitely many next states, for the register bound | `testStep_finite` | PROVED; labels of the others in a finite set |
| ours: the interface can be met | `soloRule_hosts` | PROVED |
| ours: U5 is not vacuous | `pair_run`, `pair_success` | PROVED; for every `f`, one run on two nodes, no faulty agent, all `f + 2` agents start at one node |
| #7075 U4; the common gap bit of rule 4(d) at the start of the tail; U6 to U8 | none | NOT STATED here, left to #7075 |
| [Dieudonne2014Mischief], Theorem 3.10 (p. 1:14) | none | NOT STATED here |

**Hypotheses to supply.** `n ≤ N` and `w.team ≤ N` are hypotheses of U5 only; `team_le` gives the second
from the first if the starts are distinct. No theorem assumes synchronised clocks, but the test set holds
only agents that show round `0` of the same `(N, key)` at the same node in the same engine round `t0`. An
agent that enters in another round, or with another `N` or `key`, is not in `S`. So the host (#7075) must
supply the common start round of the agents that are to be tested together.

**Limits.** The token reads labels, not shown states. It is sound for weak faults only, where labels
cannot be forged; it is not sound for strongly Byzantine agents. The test was not simulated in the engine:
the proofs here are its only check. The run of `pair_run` has no faulty agent and its agents share their
start node, so it shows that the hypotheses of U5 can hold together, not that a gathering algorithm
reaches them from distinct starts.
-/

namespace MobilityMatters.Survey.GatheringGraphs.FaultBudget.SizeTestRun

open MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetModels
open MobilityMatters.Survey.Rendezvous
open Shared
open SizeTest (turnLen checkLen Walk MoveTo)

/-! ## A. The rule -/

/-- What an agent carries, and shows, in one test. -/
structure Test where
  /-- the guess of the number of nodes -/
  N : ℕ
  /-- the name of the test (the host puts the stage and the phase in it) -/
  key : ℕ
  /-- the round of the test -/
  r : ℕ
  /-- the labels of the test set, in increasing order; set in round `0` -/
  S : List ℕ
  /-- the port of arrival of the last move -/
  arr : ℕ
  /-- the own explorer -/
  ex : SizeTest.State

/-- the number of rounds of a test: one round for the test set and `N` turns -/
def testLen (N : ℕ) : ℕ := 1 + N * turnLen N

/-- the light shows round `0` of the test `(N, key)` -/
def fresh (N key : ℕ) : Option Test → Bool
  | none => false
  | some u => decide (u.N = N ∧ u.key = key ∧ u.r = 0)

/-- the test set: the labels at the node that show round `0` of the test `(N, key)` -/
def entrants (N key : ℕ) (m : Multiset (Option ℕ × Option Test)) : List ℕ :=
  (m.filterMap fun x => if fresh N key x.2 = true then x.1 else none).toFinset.sort (· ≤ ·)

/-- the test set has a size with which the test runs -/
abbrev Valid (f N : ℕ) (S : List ℕ) : Prop := f + 2 ≤ S.length ∧ S.length ≤ N

/-- in round `r` it is the turn of the label `l` -/
abbrev OnTurn (f N : ℕ) (S : List ℕ) (l r : ℕ) : Prop :=
  Valid f N S ∧ S[(r - 1) / turnLen N]? = some l

/-- the token bit of label `l`: at least `f + 1` other labels of the test set are at the node -/
def tokenBit (f l : ℕ) (S : List ℕ) (o : Multiset (Option ℕ)) : Bool :=
  decide (f + 1 ≤ (S.filter fun a => decide (a ≠ l ∧ some a ∈ o)).length)

/-- the action of a move of the explorer -/
def moveOf (D : ℕ) : Option ℕ → AgentAct (Fin D)
  | none => .stay
  | some p => if h : p < D then .leave ⟨p, h⟩ else .stay

/-- the port of arrival of a move of the explorer -/
def arrOf {D : ℕ} (arr : Fin D → Fin D) : Option ℕ → ℕ
  | none => 0
  | some p => if h : p < D then (arr ⟨p, h⟩).val else 0

/-- **One round of the test** for the label `l` at a node of degree `d` with arrival ports `arr` and the
others `o`. -/
def testStep (f l : ℕ) {D : ℕ} (d : ℕ) (arr : Fin D → Fin D) (o : Multiset (Option ℕ × Option Test))
    (u : Test) : Test × AgentAct (Fin D) :=
  if u.r = 0 then
    (⟨u.N, u.key, 1, entrants u.N u.key ((some l, some u) ::ₘ o), 0, SizeTest.init u.N⟩, .stay)
  else if OnTurn f u.N u.S l u.r then
    (⟨u.N, u.key, u.r + 1, u.S,
      arrOf arr (SizeTest.step u.N u.ex ⟨d, u.arr, tokenBit f l u.S (o.map Prod.fst)⟩).2,
      (SizeTest.step u.N u.ex ⟨d, u.arr, tokenBit f l u.S (o.map Prod.fst)⟩).1⟩,
      moveOf D (SizeTest.step u.N u.ex ⟨d, u.arr, tokenBit f l u.S (o.map Prod.fst)⟩).2)
  else (⟨u.N, u.key, u.r + 1, u.S, u.arr, u.ex⟩, .stay)

/-- the light shows success -/
def success : Option Test → Bool
  | none => false
  | some u => decide (u.ex.res = some true)

/-- the number of agents in `m` that have a label of `S` and show success -/
def reports (S : List ℕ) (m : Multiset (Option ℕ × Option Test)) : ℕ :=
  (m.filter fun x => (∃ l ∈ S, x.1 = some l) ∧ success x.2 = true).card

/-- **The interface.** The rule `dec` runs the test that `view` finds in its state: a start state has no
test, and while a test is in progress its part of the state and the action are those of `testStep`.
Nothing is asked of the rest of the state, of the start of a test, or of the rounds after it. -/
structure Hosts {St : Type} (f : ℕ) (init : St) (dec : GroupRule St) (view : St → Option Test) :
    Prop where
  /-- no test at the start -/
  init : view init = none
  /-- the test is carried out -/
  step : ∀ l D d arr o s u, view s = some u → u.r < testLen u.N →
    view (dec l D d arr o s).1 = some (testStep f l d arr (o.map (Prod.map id view)) u).1 ∧
      (dec l D d arr o s).2 = (testStep f l d arr (o.map (Prod.map id view)) u).2

/-! ### The state is a register value -/

instance : Encodable SizeTest.Probe :=
  Encodable.ofLeftInverse (fun s => (s.todo, s.due, s.trail, s.fin, s.ok, s.deg, s.port, s.hit))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
      x.2.2.2.2.2.2.2⟩) fun _ => rfl

instance : Encodable SizeTest.State :=
  Encodable.ofLeftInverse (fun s => (s.paths, s.i, s.a, s.k, s.res, s.clk, s.probe))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2⟩)
    fun _ => rfl

instance : Encodable Test :=
  Encodable.ofLeftInverse (fun s => (s.N, s.key, s.r, s.S, s.arr, s.ex))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) fun _ => rfl

instance : Infinite Test :=
  Infinite.of_injective (fun n : ℕ => (⟨n, 0, 0, [], 0, SizeTest.init 0⟩ : Test))
    fun _ _ h => congrArg Test.N h

/-- a host whose state holds a `Test` can be coded in the register -/
instance : Denumerable Test := Denumerable.ofEncodableOfInfinite Test

/-! ### Small facts about the rule -/

theorem mem_entrants {N key l : ℕ} {m : Multiset (Option ℕ × Option Test)} :
    l ∈ entrants N key m ↔ ∃ x ∈ m, fresh N key x.2 = true ∧ x.1 = some l := by
  unfold entrants
  rw [Finset.mem_sort, Multiset.mem_toFinset, Multiset.mem_filterMap]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  by_cases h : fresh N key x.2 = true <;> simp [h]

theorem nodup_entrants (N key : ℕ) (m : Multiset (Option ℕ × Option Test)) :
    (entrants N key m).Nodup := Finset.sort_nodup _ _

/-- a round of the own turn -/
theorem testStep_turn {St : Type} {f l D d N key r : ℕ} {arr : Fin D → Fin D}
    {o : Multiset (Option ℕ × St)} {view : St → Option Test} {S : List ℕ} {a : ℕ} {x : SizeTest.State}
    (h0 : r ≠ 0) (h : OnTurn f N S l r) :
    testStep f l d arr (o.map (Prod.map id view)) ⟨N, key, r, S, a, x⟩ =
      (⟨N, key, r + 1, S,
        arrOf arr (SizeTest.step N x ⟨d, a, tokenBit f l S (o.map Prod.fst)⟩).2,
        (SizeTest.step N x ⟨d, a, tokenBit f l S (o.map Prod.fst)⟩).1⟩,
        moveOf D (SizeTest.step N x ⟨d, a, tokenBit f l S (o.map Prod.fst)⟩).2) := by
  have hm : (o.map (Prod.map id view)).map Prod.fst = o.map Prod.fst := by
    rw [Multiset.map_map]; rfl
  unfold testStep
  rw [ite_eq_right h0, ite_eq_left h, hm]

/-- a round outside the own turn -/
theorem testStep_idle {f l D d N key r : ℕ} {arr : Fin D → Fin D}
    {o : Multiset (Option ℕ × Option Test)} {S : List ℕ} {a : ℕ} {x : SizeTest.State}
    (h0 : r ≠ 0) (h : ¬ OnTurn f N S l r) :
    testStep f l d arr o ⟨N, key, r, S, a, x⟩ = (⟨N, key, r + 1, S, a, x⟩, .stay) := by
  unfold testStep
  rw [ite_eq_right h0, ite_eq_right h]

/-- On a fixed instance the next test state takes finitely many values: the labels of the others are the
only unbounded input, and under weak faults they are labels of the instance. -/
theorem testStep_finite (f l : ℕ) {D : ℕ} (d : ℕ) (arr : Fin D → Fin D) (u : Test) (L : Finset ℕ) :
    {v | ∃ o : Multiset (Option ℕ × Option Test), (∀ x ∈ o, ∀ a, x.1 = some a → a ∈ L) ∧
      v = (testStep f l d arr o u).1}.Finite := by
  classical
  refine ((((insert l L).powerset.image fun A =>
      (⟨u.N, u.key, 1, A.sort (· ≤ ·), 0, SizeTest.init u.N⟩ : Test)) ∪
    ((Finset.univ : Finset Bool).image fun b => (⟨u.N, u.key, u.r + 1, u.S,
      arrOf arr (SizeTest.step u.N u.ex ⟨d, u.arr, b⟩).2,
      (SizeTest.step u.N u.ex ⟨d, u.arr, b⟩).1⟩ : Test)) ∪
    {⟨u.N, u.key, u.r + 1, u.S, u.arr, u.ex⟩}).finite_toSet).subset ?_
  rintro _ ⟨o, ho, rfl⟩
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image, Finset.mem_powerset,
    Finset.mem_univ, true_and, Finset.mem_singleton]
  unfold testStep
  split_ifs
  · refine .inl (.inl ⟨_, fun a ha => ?_, rfl⟩)
    obtain ⟨x, hx, -, h⟩ := mem_entrants.1 ((Finset.mem_sort (· ≤ ·)).2 ha)
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · cases h; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (ho x hx a h)
  · exact .inl (.inr ⟨_, rfl⟩)
  · exact .inr rfl

/-! ## B. The run of one test -/

section run
variable {St : Type} [Denumerable St] {init : St} {dec : GroupRule St} {stop : St → Bool}
  {w : GraphAgentInstance} {k f : ℕ} {e : GroupRun init dec stop k w}
  {h : ((groupProgram init dec stop).runAlgorithm k).program.agents = w.team}
  {F : Set (Agent init dec stop k)} {view : St → Option Test}

/-- the label of an agent -/
noncomputable abbrev lab (h : ((groupProgram init dec stop).runAlgorithm k).program.agents = w.team)
    (i : Agent init dec stop k) : ℕ := w.labels (Fin.cast h i)

/-- all agents at a node, with their tests -/
noncomputable def lights (e : GroupRun init dec stop k w) (view : St → Option Test) (t : ℕ)
    (x : Fin w.n) : Multiset (Option ℕ × Option Test) := (here e t x).map (Prod.map id view)

/-- agent `i` shows round `0` of the test `(N, key)` at `v` in round `t0` -/
def Enters (e : GroupRun init dec stop k w) (view : St → Option Test) (t0 : ℕ) (v : Fin w.n)
    (N key : ℕ) (i : Agent init dec stop k) : Prop :=
  agentPosition e t0 i = v ∧ fresh N key (view (shown e t0 i).2) = true

/-- the test set of the test `(N, key)` that starts at `v` in round `t0` -/
noncomputable def testSet (e : GroupRun init dec stop k w) (view : St → Option Test) (t0 : ℕ)
    (v : Fin w.n) (N key : ℕ) : List ℕ := entrants N key (lights e view t0 v)

/-- the test that an agent shows (a blank one if there is none) -/
noncomputable def testAt (e : GroupRun init dec stop k w) (view : St → Option Test) (t : ℕ)
    (i : Agent init dec stop k) : Test :=
  (view (shown e t i).2).getD ⟨0, 0, 0, [], 0, SizeTest.init 0⟩

variable {t0 : ℕ} {v : Fin w.n} {N key : ℕ} {i : Agent init dec stop k}

/-- a nonfaulty agent that shows a test is active -/
theorem active (R : ByzRun True f h e F) (H : Hosts f init dec view) (hi : i ∉ F) {t : ℕ} {u : Test}
    (hu : view (shown e t i).2 = some u) : i ∈ e.sched t := by
  by_contra hn
  have hd : e.conf t i = e.conf 0 i := dormant_conf (fun s _ => R.follows s i hi)
    fun s hs hs' => hn (R.wake.1.mono hs.le hs')
  have h1 : shown e t i = shown e 0 i := by unfold shown reportedLabel; rw [hd]
  rw [h1, (R.start_facts i).2] at hu
  rw [H.init] at hu
  cases hu

/-- one round of a nonfaulty agent in a test -/
theorem round (R : ByzRun True f h e F) (H : Hosts f init dec view) (hi : i ∉ F) {t : ℕ} {u : Test}
    (hu : view (shown e t i).2 = some u) (hr : u.r < testLen u.N) :
    view (shown e (t + 1) i).2 = some (testStep f (lab h i) (w.G.degree (agentPosition e t i))
        ((PortGraph.mask w.G).rev (agentPosition e t i)) ((others e t i).map (Prod.map id view)) u).1 ∧
      agentPosition e (t + 1) i = RetraceWalk.actMove w.G (agentPosition e t i)
        (testStep f (lab h i) (w.G.degree (agentPosition e t i))
          ((PortGraph.mask w.G).rev (agentPosition e t i))
          ((others e t i).map (Prod.map id view)) u).2 := by
  obtain ⟨h1, h2⟩ := step_awake (R.follows t i hi) (active R H hi hu)
  have hl : (reportedLabel e t i).getD 0 = lab h i := by rw [R.label_true t hi]; rfl
  have h3 := H.step (lab h i) w.D (w.G.degree (agentPosition e t i))
    ((PortGraph.mask w.G).rev (agentPosition e t i)) (others e t i) _ u hu hr
  unfold decision at h1 h2
  rw [hl] at h1 h2
  rw [h1, h2]
  exact ⟨h3.1, congrArg _ h3.2⟩

theorem fresh_iff {o : Option Test} :
    fresh N key o = true ↔ ∃ u, o = some u ∧ u.N = N ∧ u.key = key ∧ u.r = 0 := by
  cases o <;> simp [fresh]

/-- **U1, the test set**: its labels are the labels of the agents that show round `0`. -/
theorem mem_testSet (R : ByzRun True f h e F) (hinj : Function.Injective w.labels) :
    lab h i ∈ testSet e view t0 v N key ↔ Enters e view t0 v N key i := by
  classical
  unfold testSet lights here
  rw [mem_entrants]
  constructor
  · rintro ⟨x, hx, h1, h2⟩
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
    have h3 : some (lab h a) = some (lab h i) := (R.labels trivial t0 a).symm.trans h2
    obtain rfl : a = i := Fin.cast_injective h (hinj (Option.some.inj h3))
    exact ⟨(Finset.mem_filter.1 (Finset.mem_def.2 ha)).2, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _
      (Finset.mem_def.1 (Finset.mem_filter.2 ⟨Finset.mem_univ i, h1⟩))), h2, R.labels trivial t0 i⟩

/-- a label of the test set belongs to an agent that entered -/
theorem exists_of_mem (R : ByzRun True f h e F) {l : ℕ} (hl : l ∈ testSet e view t0 v N key) :
    ∃ a, lab h a = l ∧ Enters e view t0 v N key a := by
  classical
  unfold testSet lights here at hl
  obtain ⟨x, hx, h1, h2⟩ := mem_entrants.1 hl
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
  exact ⟨a, Option.some.inj ((R.labels trivial t0 a).symm.trans h2),
    (Finset.mem_filter.1 (Finset.mem_def.2 ha)).2, h1⟩

theorem nodup_testSet : (testSet e view t0 v N key).Nodup := nodup_entrants _ _ _

/-- the test set has at most as many labels as there are agents -/
theorem length_testSet_le (R : ByzRun True f h e F) : (testSet e view t0 v N key).length ≤ w.team := by
  classical
  rw [← List.toFinset_card_of_nodup nodup_testSet]
  refine (Finset.card_le_card (t := Finset.univ.image fun a : Fin w.team => w.labels a) ?_).trans
    (Finset.card_image_le.trans (by simp))
  intro l hl
  obtain ⟨a, rfl, -⟩ := exists_of_mem R (List.mem_toFinset.1 hl)
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- after round `0`: the common test set, a new explorer, and still at `v` -/
theorem first (R : ByzRun True f h e F) (H : Hosts f init dec view) (hi : i ∉ F)
    (he : Enters e view t0 v N key i) :
    view (shown e (t0 + 1) i).2 =
        some ⟨N, key, 1, testSet e view t0 v N key, 0, SizeTest.init N⟩ ∧
      agentPosition e (t0 + 1) i = v := by
  obtain ⟨hp, hf⟩ := he
  obtain ⟨u, hu, rfl, rfl, hr⟩ := fresh_iff.1 hf
  have h1 := round R H hi hu (by unfold testLen; omega)
  have hm : (some (lab h i), some u) ::ₘ (others e t0 i).map (Prod.map id view) =
      lights e view t0 v := by
    unfold lights
    rw [← hp, ← cons_others, Multiset.map_cons, ← hu]
    exact congrArg (fun x => (x, view (shown e t0 i).2) ::ₘ (others e t0 i).map (Prod.map id view))
      (R.label_true t0 hi).symm
  simp only [testStep, hr, ite_true, hm] at h1
  exact ⟨h1.1, h1.2.trans hp⟩

/-- **U1, lockstep of the test data**: in round `r ≥ 1` of the test a nonfaulty agent that entered shows
this test, round `r` and the common test set. -/
theorem frame (R : ByzRun True f h e F) (H : Hosts f init dec view) (hi : i ∉ F)
    (he : Enters e view t0 v N key i) {r : ℕ} (h1 : 1 ≤ r) (hr : r ≤ testLen N) :
    ∃ arr ex, view (shown e (t0 + r) i).2 =
      some ⟨N, key, r, testSet e view t0 v N key, arr, ex⟩ := by
  induction r, h1 using Nat.le_induction with
  | base => exact ⟨_, _, (first R H hi he).1⟩
  | succ r h1 ih =>
    obtain ⟨arr, ex, hu⟩ := ih (by omega)
    have h2 := (round R H hi hu (show r < testLen N by omega)).1
    rw [← Nat.add_assoc, h2]
    unfold testStep
    rw [ite_eq_right (show ¬ r = 0 by omega)]
    split_ifs <;> exact ⟨_, _, rfl⟩

theorem frame' (R : ByzRun True f h e F) (H : Hosts f init dec view) (hi : i ∉ F)
    (he : Enters e view t0 v N key i) {r : ℕ} (h1 : 1 ≤ r) (hr : r ≤ testLen N) :
    view (shown e (t0 + r) i).2 = some ⟨N, key, r, testSet e view t0 v N key,
      (testAt e view (t0 + r) i).arr, (testAt e view (t0 + r) i).ex⟩ := by
  obtain ⟨arr, ex, hu⟩ := frame R H hi he h1 hr
  unfold testAt
  rw [hu]; rfl

/-- outside its turn an agent keeps its node and its explorer -/
theorem idle_step (R : ByzRun True f h e F) (H : Hosts f init dec view) (hi : i ∉ F)
    (he : Enters e view t0 v N key i) {r : ℕ} (h1 : 1 ≤ r) (hr : r < testLen N)
    (hn : ¬ OnTurn f N (testSet e view t0 v N key) (lab h i) r) :
    agentPosition e (t0 + (r + 1)) i = agentPosition e (t0 + r) i ∧
      (testAt e view (t0 + (r + 1)) i).ex = (testAt e view (t0 + r) i).ex := by
  have h2 := round R H hi (frame' R H hi he h1 hr.le) hr
  rw [testStep_idle (by omega) hn] at h2
  rw [← Nat.add_assoc]
  refine ⟨h2.2, ?_⟩
  conv_lhs => unfold testAt
  rw [h2.1]; rfl

theorem idle (R : ByzRun True f h e F) (H : Hosts f init dec view) (hi : i ∉ F)
    (he : Enters e view t0 v N key i) {r : ℕ} (h1 : 1 ≤ r) {r' : ℕ} (hrr : r ≤ r')
    (hr : r' ≤ testLen N)
    (hn : ∀ s, r ≤ s → s < r' → ¬ OnTurn f N (testSet e view t0 v N key) (lab h i) s) :
    agentPosition e (t0 + r') i = agentPosition e (t0 + r) i ∧
      (testAt e view (t0 + r') i).ex = (testAt e view (t0 + r) i).ex := by
  induction r', hrr using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ s hs ih =>
    obtain ⟨h2, h3⟩ := ih (by omega) fun x hx hx' => hn x hx (by omega)
    obtain ⟨h4, h5⟩ := idle_step R H hi he (by omega) (by omega) (hn s hs (by omega))
    exact ⟨h4.trans h2, h5.trans h3⟩

theorem first_ex (R : ByzRun True f h e F) (H : Hosts f init dec view) (hi : i ∉ F)
    (he : Enters e view t0 v N key i) : (testAt e view (t0 + 1) i).ex = SizeTest.init N := by
  unfold testAt; rw [(first R H hi he).1]; rfl

theorem moveTo_move {x : Fin w.n} {m : Option ℕ} (hm : ∀ p, m = some p → p < w.G.degree x) :
    MoveTo w.G x m (RetraceWalk.actMove w.G x (moveOf w.D m))
      (arrOf ((PortGraph.mask w.G).rev x) m) := by
  cases m with
  | none => rfl
  | some p =>
    have hp := hm p rfl
    have hD : p < w.D := hp.trans_le (w.G.degree_le _)
    refine ⟨hD, ?_, ?_⟩
    · simp only [moveOf, hD, dite_true, RetraceWalk.actMove, hp, ite_true]
    · simp only [arrOf, hD, dite_true]
      rw [PortGraph.mask_rev _ _ _ hp]

/-- **One test, one agent.** In a valid test a nonfaulty agent `i` that entered waits at `v`, explores
for `turnLen N` rounds from round `b` on by the rule of `SizeTest`, and then waits. -/
theorem journey (R : ByzRun True f h e F) (H : Hosts f init dec view)
    (hinj : Function.Injective w.labels) (hi : i ∉ F) (he : Enters e view t0 v N key i)
    (hV : Valid f N (testSet e view t0 v N key)) :
    ∃ b, 1 ≤ b ∧ b + turnLen N ≤ testLen N ∧
      (∀ r, 1 ≤ r → (OnTurn f N (testSet e view t0 v N key) (lab h i) r ↔ b ≤ r ∧ r < b + turnLen N)) ∧
      Walk w.G N (turnLen N) v (fun c => agentPosition e (t0 + (b + c)) i)
        (fun c => (testAt e view (t0 + (b + c)) i).arr)
        (fun c => tokenBit f (lab h i) (testSet e view t0 v N key)
          ((others e (t0 + (b + c)) i).map Prod.fst))
        (fun c => (testAt e view (t0 + (b + c)) i).ex) ∧
      (∀ r, 1 ≤ r → r ≤ b → agentPosition e (t0 + r) i = v ∧
        (testAt e view (t0 + r) i).ex = SizeTest.init N) ∧
      ∀ r, b + turnLen N ≤ r → r ≤ testLen N →
        agentPosition e (t0 + r) i = agentPosition e (t0 + (b + turnLen N)) i ∧
        (testAt e view (t0 + r) i).ex = (testAt e view (t0 + (b + turnLen N)) i).ex := by
  obtain ⟨a, ha, hal⟩ := List.getElem_of_mem ((mem_testSet R hinj).2 he)
  have hN : 0 < N := by have := hV.1; have := hV.2; omega
  have hL : 0 < turnLen N := Nat.mul_pos (pow_pos hN 3) (by unfold checkLen; omega)
  have hturn : ∀ r, 1 ≤ r → (OnTurn f N (testSet e view t0 v N key) (lab h i) r ↔
      1 + a * turnLen N ≤ r ∧ r < 1 + a * turnLen N + turnLen N) := by
    intro r hr
    have h1 : (testSet e view t0 v N key)[(r - 1) / turnLen N]? = some (lab h i) ↔
        (r - 1) / turnLen N = a := by
      rw [← hal, ← List.getElem?_eq_getElem ha]
      exact ⟨fun hh => (((nodup_entrants _ _ _).getElem?_inj ha).1 hh.symm).symm, fun hh => by rw [hh]⟩
    unfold OnTurn
    rw [h1, Nat.div_eq_iff hL]
    constructor
    · rintro ⟨-, h2, h3⟩; omega
    · rintro ⟨h2, h3⟩; exact ⟨hV, by omega, by omega⟩
  have hend : 1 + a * turnLen N + turnLen N ≤ testLen N := by
    have := Nat.mul_le_mul_right (turnLen N) (show a + 1 ≤ N by have := hV.2; omega)
    rw [Nat.succ_mul] at this
    unfold testLen; omega
  have hbefore : ∀ r, 1 ≤ r → r ≤ 1 + a * turnLen N → agentPosition e (t0 + r) i = v ∧
      (testAt e view (t0 + r) i).ex = SizeTest.init N := by
    intro r h1 h2
    obtain ⟨h3, h4⟩ := idle R H hi he le_rfl h1 (by omega)
      fun s hs hs' hh => by have := (hturn s hs).1 hh; omega
    exact ⟨h3.trans (first R H hi he).2, h4.trans (first_ex R H hi he)⟩
  have hstep : ∀ c < turnLen N, _ := fun c hc =>
    round R H hi (frame' R H hi he (show 1 ≤ 1 + a * turnLen N + c by omega) (by omega))
      (show 1 + a * turnLen N + c < testLen N by omega)
  refine ⟨1 + a * turnLen N, by omega, hend, hturn, ⟨(hbefore _ (by omega) le_rfl).1,
    (hbefore _ (by omega) le_rfl).2, fun c hc => ?_, fun c hc => ?_⟩, hbefore, fun r h1 h2 => ?_⟩
  · have h1 := (hstep c hc).1
    have h2 := (hturn (1 + a * turnLen N + c) (by omega)).2 ⟨by omega, by omega⟩
    rw [testStep_turn (by omega) h2] at h1
    conv_lhs => unfold testAt
    rw [← Nat.add_assoc (1 + a * turnLen N) c 1, ← Nat.add_assoc t0, h1]
    rfl
  · obtain ⟨h1, h3⟩ := hstep c hc
    have h2 := (hturn (1 + a * turnLen N + c) (by omega)).2 ⟨by omega, by omega⟩
    rw [testStep_turn (by omega) h2] at h1 h3
    have h4 : (testAt e view (t0 + (1 + a * turnLen N + (c + 1))) i).arr = _ :=
      congrArg (fun o : Option Test => (o.getD ⟨0, 0, 0, [], 0, SizeTest.init 0⟩).arr) h1
    have h5 : agentPosition e (t0 + (1 + a * turnLen N + (c + 1))) i = _ := h3
    simp only [h4, h5]
    exact moveTo_move fun p hp => SizeTest.step_port_lt hp
  · exact idle R H hi he (by omega) h1 h2 fun s hs _ hh => by
      have := (hturn s (by omega)).1 hh; omega

/-- **U1, waiting**: outside its own turn a nonfaulty agent of the test is at `v`, whatever the
Byzantine agents do and whether or not `n ≤ N`. -/
theorem at_node (R : ByzRun True f h e F) (H : Hosts f init dec view)
    (hinj : Function.Injective w.labels) (hi : i ∉ F) (he : Enters e view t0 v N key i) {r : ℕ}
    (hr : r ≤ testLen N) (hn : 1 ≤ r → ¬ OnTurn f N (testSet e view t0 v N key) (lab h i) r) :
    agentPosition e (t0 + r) i = v := by
  rcases Nat.eq_zero_or_pos r with rfl | h1
  · exact he.1
  by_cases hV : Valid f N (testSet e view t0 v N key)
  · obtain ⟨b, hb, hbt, hturn, hw, hbef, haft⟩ := journey R H hinj hi he hV
    have h2 : ¬ (b ≤ r ∧ r < b + turnLen N) := fun hh => hn h1 ((hturn r h1).2 hh)
    by_cases h3 : r ≤ b
    · exact (hbef r h1 h3).1
    · exact (haft r (by omega) hr).1.trans (hw.back_home (N ^ 3) le_rfl)
  · exact (idle R H hi he le_rfl h1 hr fun _ _ _ hh => hV hh.1).1.trans (first R H hi he).2

/-- at the end of the test every nonfaulty agent of the test is at `v` again -/
theorem at_node_end (R : ByzRun True f h e F) (H : Hosts f init dec view)
    (hinj : Function.Injective w.labels) (hi : i ∉ F) (he : Enters e view t0 v N key i) :
    agentPosition e (t0 + testLen N) i = v := by
  refine at_node R H hinj hi he le_rfl fun h1 hh => ?_
  obtain ⟨b, -, hbt, hturn, -⟩ := journey R H hinj hi he hh.1
  have := (hturn _ h1).1 hh
  omega

/-- **U1, the token**: if the agent whose turn it is sees at least `f + 1` other labels of the test set,
it is at `v`. Clocks are not compared, and `n ≤ N` is not assumed. -/
theorem token_sound (R : ByzRun True f h e F) (H : Hosts f init dec view)
    (hinj : Function.Injective w.labels) {r : ℕ} (hr : r ≤ testLen N)
    (hT : OnTurn f N (testSet e view t0 v N key) (lab h i) r)
    (hb : tokenBit f (lab h i) (testSet e view t0 v N key) ((others e (t0 + r) i).map Prod.fst) = true) :
    agentPosition e (t0 + r) i = v := by
  classical
  have hb := of_decide_eq_true hb
  rw [← List.toFinset_card_of_nodup (nodup_testSet.filter _)] at hb
  let A : Finset (Agent init dec stop k) := Finset.univ.filter fun a =>
    a ≠ i ∧ Enters e view t0 v N key a ∧ agentPosition e (t0 + r) a = agentPosition e (t0 + r) i
  have hA : f + 1 ≤ A.card := by
    refine hb.trans ((Finset.card_le_card (t := A.image (lab h)) fun l hl => ?_).trans
      Finset.card_image_le)
    obtain ⟨h1, h2⟩ := List.mem_filter.1 (List.mem_toFinset.1 hl)
    obtain ⟨h3, h4⟩ := of_decide_eq_true h2
    obtain ⟨y, hy, h5⟩ := Multiset.mem_map.1 h4
    unfold others at hy
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
    have ha := (Finset.mem_filter.1 (Finset.mem_def.2 ha)).2
    obtain rfl : lab h a = l := Option.some.inj ((R.labels trivial _ a).symm.trans h5)
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha.1,
      (mem_testSet R hinj).1 h1, ha.2⟩)
  obtain ⟨a, haA, haF⟩ : ∃ a ∈ A, a ∉ F := by
    by_contra hno
    push Not at hno
    have h1 := Set.ncard_le_ncard (s := (A : Set (Agent init dec stop k))) hno R.small.1
    rw [Set.ncard_coe_finset] at h1
    have := R.small.2
    omega
  obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 haA
  rw [← h3]
  refine at_node R H hinj haF h2 hr fun _ hh => h1 ?_
  exact Fin.cast_injective h (hinj (Option.some.inj (hh.2.symm.trans hT.2)))

/-- **U2**: success of a nonfaulty agent of the test, in any round of it, gives `n ≤ N`. -/
theorem size_le_of_success (R : ByzRun True f h e F) (H : Hosts f init dec view)
    (hinj : Function.Injective w.labels) (hc : w.H.Connected) (hi : i ∉ F)
    (he : Enters e view t0 v N key i) {r : ℕ} (h1 : 1 ≤ r) (hr : r ≤ testLen N)
    (hs : success (view (shown e (t0 + r) i).2) = true) : w.n ≤ N := by
  rw [frame' R H hi he h1 hr] at hs
  have hs : (testAt e view (t0 + r) i).ex.res = some true := of_decide_eq_true hs
  have h0 : (SizeTest.init N).res ≠ some true := by
    unfold SizeTest.init; split_ifs <;> simp [SizeTest.stop, SizeTest.begin']
  by_cases hV : Valid f N (testSet e view t0 v N key)
  · obtain ⟨b, hb, hbt, hturn, hw, hbef, haft⟩ := journey R H hinj hi he hV
    have hsound := fun c (hc' : c ≤ turnLen N) hres => hw.sound w.compat hc (fun c hc' htok =>
      token_sound R H hinj (by omega) ((hturn (b + c) (by omega)).2 ⟨by omega, by omega⟩) htok)
      hc' hres
    by_cases h2 : r ≤ b
    · exact absurd ((hbef r h1 h2).2 ▸ hs) h0
    by_cases h3 : r ≤ b + turnLen N
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le h2)
      have := hsound c (by omega) hs
      exact this.1.trans this.2
    · rw [(haft r (by omega) hr).2] at hs
      have := hsound _ le_rfl hs
      exact this.1.trans this.2
  · rw [(idle R H hi he le_rfl h1 hr fun _ _ _ hh => hV hh.1).2, first_ex R H hi he] at hs
    exact absurd hs h0

/-- **U3**: at least `f + 1` success reports with labels of the test set, seen at any node in any round
of the test, give `n ≤ N`. -/
theorem size_le_of_reports (R : ByzRun True f h e F) (H : Hosts f init dec view)
    (hinj : Function.Injective w.labels) (hc : w.H.Connected) {r : ℕ} (h1 : 1 ≤ r)
    (hr : r ≤ testLen N) (x : Fin w.n)
    (hs : f + 1 ≤ reports (testSet e view t0 v N key) (lights e view (t0 + r) x)) : w.n ≤ N := by
  classical
  unfold reports lights at hs
  rw [Multiset.filter_map, Multiset.card_map] at hs
  obtain ⟨j, hj, -, ⟨l, hl, hlj⟩, h3⟩ := R.exists_nonfaulty (t0 + r) x _ hs
  obtain rfl : lab h j = l := Option.some.inj hlj
  exact size_le_of_success R H hinj hc hj ((mem_testSet R hinj).1 hl) h1 hr h3

/-- **U5, exactness**: if at least `f + 2` nonfaulty agents enter one test, the team has at most `N`
agents and `n ≤ N`, then at the end of the test all nonfaulty agents of it are at `v` and show
success. -/
theorem exact_success (R : ByzRun True f h e F) (H : Hosts f init dec view)
    (hinj : Function.Injective w.labels) (hc : w.H.Connected) (hn : w.n ≤ N) (hteam : w.team ≤ N)
    {P : Finset (Agent init dec stop k)} (hP : ∀ j ∈ P, j ∉ F ∧ Enters e view t0 v N key j)
    (hcard : f + 2 ≤ P.card) (hi : i ∉ F) (he : Enters e view t0 v N key i) :
    agentPosition e (t0 + testLen N) i = v ∧
      success (view (shown e (t0 + testLen N) i).2) = true := by
  classical
  have hli : Function.Injective (lab h) := fun a b hab => Fin.cast_injective h (hinj hab)
  have hV : Valid f N (testSet e view t0 v N key) := by
    refine ⟨?_, (length_testSet_le R).trans hteam⟩
    rw [← List.toFinset_card_of_nodup nodup_testSet]
    refine hcard.trans ((Finset.card_image_of_injective P hli).symm.le.trans
      (Finset.card_le_card fun l hl => ?_))
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hl
    exact List.mem_toFinset.2 ((mem_testSet R hinj).2 (hP j hj).2)
  refine ⟨at_node_end R H hinj hi he, ?_⟩
  rw [frame' R H hi he (by unfold testLen; omega) le_rfl]
  obtain ⟨b, hb, hbt, hturn, hw, hbef, haft⟩ := journey R H hinj hi he hV
  have hT : ∀ c < turnLen N, OnTurn f N (testSet e view t0 v N key) (lab h i) (b + c) :=
    fun c hc' => (hturn (b + c) (by omega)).2 ⟨by omega, by omega⟩
  have hex := (hw.exact w.compat hc
    (fun c hc' htok => token_sound R H hinj (by omega) (hT c hc') htok) (fun c hc' hpos => ?_)
    hn le_rfl).1
  · exact decide_eq_true ((congrArg SizeTest.State.res (haft _ hbt le_rfl).2).trans hex)
  · refine decide_eq_true ?_
    rw [← List.toFinset_card_of_nodup (nodup_testSet.filter _)]
    have h1 : f + 1 ≤ (P.erase i).card := by have := Finset.pred_card_le_card_erase (s := P) (a := i); omega
    refine h1.trans ((Finset.card_image_of_injective _ hli).symm.le.trans
      (Finset.card_le_card fun l hl => ?_))
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hl
    obtain ⟨hji, hj⟩ := Finset.mem_erase.1 hj
    obtain ⟨hjF, hje⟩ := hP j hj
    have hjp : agentPosition e (t0 + (b + c)) j = v := at_node R H hinj hjF hje (by omega)
      fun _ hh => hji (hli (Option.some.inj (hh.2.symm.trans (hT c hc').2)))
    refine List.mem_toFinset.2 (List.mem_filter.2 ⟨(mem_testSet R hinj).2 hje,
      decide_eq_true ⟨fun hh => hji (hli hh), ?_⟩⟩)
    refine Multiset.mem_map.2 ⟨shown e (t0 + (b + c)) j, ?_, R.label_true _ hjF⟩
    unfold others
    exact Multiset.mem_map_of_mem _ (Finset.mem_def.1 (Finset.mem_filter.2
      ⟨Finset.mem_univ _, hji, hjp.trans hpos.symm⟩))

/-- **U5, the reports**: under the hypotheses of `exact_success` at least `f + 2` success reports are
seen at `v` at the end of the test. -/
theorem exact_reports (R : ByzRun True f h e F) (H : Hosts f init dec view)
    (hinj : Function.Injective w.labels) (hc : w.H.Connected) (hn : w.n ≤ N) (hteam : w.team ≤ N)
    {P : Finset (Agent init dec stop k)} (hP : ∀ j ∈ P, j ∉ F ∧ Enters e view t0 v N key j)
    (hcard : f + 2 ≤ P.card) :
    f + 2 ≤ reports (testSet e view t0 v N key) (lights e view (t0 + testLen N) v) := by
  classical
  unfold reports lights here
  rw [Multiset.filter_map, Multiset.card_map, Multiset.filter_map, Multiset.card_map,
    ← Finset.filter_val, Finset.card_val]
  refine hcard.trans (Finset.card_le_card fun j hj => ?_)
  obtain ⟨hjF, hje⟩ := hP j hj
  obtain ⟨h1, h2⟩ := exact_success R H hinj hc hn hteam hP hcard hjF hje
  exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩,
    ⟨lab h j, (mem_testSet R hinj).2 hje, R.label_true _ hjF⟩, h2⟩

/-- the number that an agent counts from its own view is the number of the node, so all nonfaulty agents
of the test decide alike at its end -/
theorem reports_own (R : ByzRun True f h e F) (H : Hosts f init dec view)
    (hinj : Function.Injective w.labels) (hi : i ∉ F) (he : Enters e view t0 v N key i) :
    reports (testAt e view (t0 + testLen N) i).S (((shown e (t0 + testLen N) i) ::ₘ
        others e (t0 + testLen N) i).map (Prod.map id view)) =
      reports (testSet e view t0 v N key) (lights e view (t0 + testLen N) v) := by
  rw [cons_others, at_node_end R H hinj hi he]
  congr 1
  unfold testAt
  rw [frame' R H hi he (by unfold testLen; omega) le_rfl]; rfl

/-- with distinct starts the team has at most `n` agents -/
theorem team_le (hs : Function.Injective w.start) : w.team ≤ w.n := by
  simpa using Fintype.card_le_of_injective _ hs

end run

/-! ## C. The interface can be met -/

/-- a host that does nothing but one test with guess `N` -/
def soloRule (f N : ℕ) : GroupRule (Option Test) := fun l _ d arr o s =>
  match s with
  | none => (some ⟨N, 0, 0, [], 0, SizeTest.init N⟩, .stay)
  | some u => if u.r < testLen u.N then
      (some (testStep f l d arr (o.map (Prod.map id id)) u).1,
        (testStep f l d arr (o.map (Prod.map id id)) u).2) else (some u, .stay)

theorem soloRule_hosts (f N : ℕ) : Hosts f none (soloRule f N) id where
  init := rfl
  step := by
    rintro l D d arr o s u hu hr
    obtain rfl : s = some u := hu
    simp only [soloRule, hr, ite_true]
    exact ⟨rfl, trivial⟩

/-! ### A run in which `f + 2` nonfaulty agents enter one test -/

/-- two nodes joined by an edge, with `f + 2` good agents, all at node `0`, labelled `0` to `f + 1` -/
def pairInst (f : ℕ) : GraphAgentInstance where
  n := 2
  D := 1
  G :=
    { degree := fun _ => 1
      degree_le := fun _ => le_rfl
      nbr := fun v _ => 1 - v
      nbr_inj := fun _ p q _ _ h => absurd (Subsingleton.elim p q) h
      rev := fun _ _ => 0
      rev_valid := fun _ _ _ => Nat.one_pos
      rev_spec := fun v _ _ => by revert v; decide }
  H := ⊤
  hAdj := inferInstance
  compat := by decide
  team := f + 2
  hteam := by omega
  start := fun _ => 0
  labels := fun i => i.val
  blackHole := 0
  goodCount := f + 2
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

/-- **The hypotheses of U5 can hold together**, for every `f`: an admitted run without faulty agents in
which all `f + 2` agents enter one test with guess `f + 2` in round `1`. -/
theorem pair_run (f : ℕ) :
    ∃ (h : ((groupProgram none (soloRule f (f + 2)) fun _ => false).runAlgorithm (f + 2)).program.agents =
        (pairInst f).team)
      (e : GroupRun none (soloRule f (f + 2)) (fun _ => false) (f + 2) (pairInst f)),
      ByzRun True f h e ∅ ∧ ∀ i, Enters e id 1 (0 : Fin 2) (f + 2) 0 i := by
  have h : ((groupProgram none (soloRule f (f + 2)) fun _ => false).runAlgorithm (f + 2)).program.agents =
      (pairInst f).team := rfl
  let e : GroupRun none (soloRule f (f + 2)) (fun _ => false) (f + 2) (pairInst f) :=
    (graphAgentExecution (pairInst f) _ (parts_weakU.initialConf (pairInst f) _ h)).toRelaxed
  have hf : ∀ t i, e.FollowsStep t i := fun _ _ => rfl
  have R : ByzRun True f h e ∅ :=
    { small := AtMostFaulty.empty f
      follows := fun t i _ => hf t i
      good := fun _ hi => hi.elim
      walks := fun _ _ hi => hi.elim
      labels := fun _ t i => label_const fun s _ => hf s i
      wake := (wakeRun_of_FSync e (fun _ => rfl) (show 1 ≤ f + 2 by omega)).1
      board := fun _ _ => rfl
      start := rfl }
  refine ⟨h, e, R, fun i => ?_⟩
  obtain ⟨h1, h2⟩ := step_awake (hf 0 i) (Set.mem_univ i)
  have hd : decision e 0 i = (some ⟨f + 2, 0, 0, [], 0, SizeTest.init (f + 2)⟩, .stay) := by
    unfold decision
    rw [(R.start_facts i).2]
    rfl
  rw [hd] at h1 h2
  refine ⟨h1.trans (R.start_facts i).1, ?_⟩
  rw [h2]
  simp [fresh]

/-- **U5 on that run**: all `f + 2` agents are at node `0` and show success at the end of the test. -/
theorem pair_success (f : ℕ) :
    ∃ e : GroupRun none (soloRule f (f + 2)) (fun _ => false) (f + 2) (pairInst f),
      ∀ i, agentPosition e (1 + testLen (f + 2)) i = (0 : Fin 2) ∧
        success (shown e (1 + testLen (f + 2)) i).2 = true := by
  obtain ⟨h, e, R, he⟩ := pair_run f
  refine ⟨e, fun i => exact_success R (soloRule_hosts f (f + 2)) (fun _ _ hh => Fin.ext hh)
    (show (⊤ : SimpleGraph (Fin 2)).Connected from SimpleGraph.connected_top)
    (show 2 ≤ f + 2 by omega) le_rfl (P := Finset.univ) (fun j _ => ⟨fun hh => hh, he j⟩) ?_
    (fun hh => hh) (he i)⟩
  rw [Finset.card_univ, Fintype.card_fin, h]
  exact le_rfl

end MobilityMatters.Survey.GatheringGraphs.FaultBudget.SizeTestRun
