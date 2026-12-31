module

public import MobilityMatters.Basic

@[expose] public section

/-!
# Temporal goals

Every goal of the survey is a statement about a **run**: a sequence of configurations
`c : ℕ → C`, one configuration per round.  This file fixes the temporal vocabulary in
which those goals are written, at the level where it means the same thing in every model:
no geometry, no graph, no scheduler.

| goal | meaning |
| --- | --- |
| `EventuallyForever c P` | from some round on, `P` holds in every round of the run |
| `InfinitelyOften c P` | `P` holds in arbitrarily late rounds |
| `Exploration c visited` | every node is visited at least once |
| `PerpetualExploration c visited` | every node is visited infinitely often |
| `Terminating c stopped final` | from some round on every entity is stopped, and the final configuration satisfies `final` |
| `FirstTime c P h` | the round at which `P` holds for the first time |

A run `c : ℕ → C` is what the Look–Compute–Move engine of `Common/Round.lean` produces; the
goals below do not depend on that engine, and are stated for any run.

The exploration goals are the ones of the family `exploration-luminous` and of the family
`oblivious-exploration`.  In the notation of [Ooshita2022Ring] (§2.3, Definition 1)
*perpetual exploration* asks that every node be visited infinitely many times by some robot
in the execution, and (Definition 2) *terminating exploration* asks that every node be
visited at least once and that there be a suffix of the execution in which no robot is
enabled.  Terminating exploration of rings was posed by Flocchini, Ilcinkas, Pelc and
Santoro [Flocchini2013Ring], and the two goals are surveyed side by side by Ilcinkas
[Ilcinkas2019Exploration].  The two goals do not imply each other -- which is why the
survey puts them side by side on the `goal` axis of those families, with the value `both`
above them -- and the last section of this file checks that formally.

[Ooshita2022Ring]: https://arxiv.org/abs/1805.03965
[Flocchini2013Ring]: https://hal.science/hal-00912499
[Ilcinkas2019Exploration]: https://hal.science/hal-02127691
-/

namespace MobilityMatters.Goals

open Classical

variable {C : Type*}

/-! ## The temporal operators -/

/-- **Eventually forever**: from some round `t₀` on, the predicate `P` holds in every
configuration of the run `c`.  This is the temporal form of a property that is *reached and
then kept*: a robot that has seen a node keeps seeing it, a task that is finished stays
finished. -/
def EventuallyForever (c : ℕ → C) (P : C → Prop) : Prop :=
  ∃ t₀, ∀ t ≥ t₀, P (c t)

/-- **Infinitely often**: the predicate `P` holds in arbitrarily late rounds of the run `c`:
for every round `t` there is a round `t' ≥ t` at which `P` holds. -/
def InfinitelyOften (c : ℕ → C) (P : C → Prop) : Prop :=
  ∀ t, ∃ t' ≥ t, P (c t')

/-- **Eventually**: the predicate `P` holds in at least one round of the run `c`. -/
def Eventually (c : ℕ → C) (P : C → Prop) : Prop :=
  ∃ t, P (c t)

/-- A run satisfies `P` eventually forever, so it satisfies it eventually. -/
theorem EventuallyForever.eventually {c : ℕ → C} {P : C → Prop}
    (h : EventuallyForever c P) : Eventually c P := by
  obtain ⟨t₀, ht⟩ := h
  exact ⟨t₀, ht t₀ le_rfl⟩

/-- **Eventually forever implies infinitely often**: a property that holds from some round
on holds again in every later round, and so it holds in arbitrarily late rounds. -/
theorem EventuallyForever.infinitelyOften {c : ℕ → C} {P : C → Prop}
    (h : EventuallyForever c P) : InfinitelyOften c P := by
  obtain ⟨t₀, ht⟩ := h
  intro t
  exact ⟨t₀ + t, Nat.le_add_left t t₀, ht (t₀ + t) (Nat.le_add_right t₀ t)⟩

/-- `Infinitely often` is the same as holding in arbitrarily late rounds. -/
theorem InfinitelyOften.arbitrarilyLate {c : ℕ → C} {P : C → Prop}
    (h : InfinitelyOften c P) : ∀ T, ∃ t > T, P (c t) := by
  intro T
  obtain ⟨t, ht, hp⟩ := h (T + 1)
  exact ⟨t, by omega, hp⟩

/-- Conversely, holding in arbitrarily late rounds is infinitely often. -/
theorem InfinitelyOften.of_arbitrarilyLate {c : ℕ → C} {P : C → Prop}
    (h : ∀ T, ∃ t > T, P (c t)) : InfinitelyOften c P := by
  intro t
  obtain ⟨t', ht', hp⟩ := h t
  exact ⟨t', le_of_lt ht', hp⟩

/-! ## Monotonicity of the temporal operators -/

/-- **Monotonicity**: a stronger predicate is harder to hold forever, so if `P` implies `Q`
then "eventually forever `P`" implies "eventually forever `Q`". -/
theorem EventuallyForever.mono {c : ℕ → C} {P Q : C → Prop}
    (hPQ : ∀ cfg, P cfg → Q cfg) (h : EventuallyForever c P) : EventuallyForever c Q := by
  obtain ⟨t₀, ht⟩ := h
  exact ⟨t₀, fun t ht' => hPQ (c t) (ht t ht')⟩

/-- **Monotonicity**: likewise for "infinitely often". -/
theorem InfinitelyOften.mono {c : ℕ → C} {P Q : C → Prop}
    (hPQ : ∀ cfg, P cfg → Q cfg) (h : InfinitelyOften c P) : InfinitelyOften c Q := by
  intro t
  obtain ⟨t', ht', hp⟩ := h t
  exact ⟨t', ht', hPQ (c t') hp⟩

/-- Two properties that are both kept from some round on are kept together from that round
on. -/
theorem EventuallyForever.and {c : ℕ → C} {P Q : C → Prop}
    (hP : EventuallyForever c P) (hQ : EventuallyForever c Q) :
    EventuallyForever c (fun cfg => P cfg ∧ Q cfg) := by
  obtain ⟨t₁, h₁⟩ := hP
  obtain ⟨t₂, h₂⟩ := hQ
  exact ⟨max t₁ t₂, fun t ht =>
    ⟨h₁ t (le_trans (le_max_left t₁ t₂) ht), h₂ t (le_trans (le_max_right t₁ t₂) ht)⟩⟩

/-- The run `c` with its first `k` rounds dropped: `delay c k t = c (t + k)`. -/
def delay (c : ℕ → C) (k : ℕ) : ℕ → C := fun t => c (t + k)

/-- **Monotonicity under a shorter run**: a property that is kept from some round on is
still kept when the first rounds of the run are dropped. -/
theorem EventuallyForever.delay {c : ℕ → C} {P : C → Prop} {k : ℕ}
    (h : EventuallyForever c P) : EventuallyForever (delay c k) P := by
  obtain ⟨t₀, ht⟩ := h
  refine ⟨t₀, fun t ht' => ?_⟩
  exact ht (t + k) (by omega)

/-- Two runs that agree from some round on. -/
def EventuallyEq (c c' : ℕ → C) : Prop := ∃ k, ∀ t ≥ k, c t = c' t

/-- **Monotonicity under a longer run**: if the run is prolonged, and the two runs agree
from some round on, then a property that is kept forever is kept forever in the longer run
as well. -/
theorem EventuallyForever.of_eventuallyEq {c c' : ℕ → C} {P : C → Prop}
    (h : EventuallyForever c P) (heq : EventuallyEq c c') : EventuallyForever c' P := by
  obtain ⟨t₀, ht⟩ := h
  obtain ⟨k, hk⟩ := heq
  refine ⟨max t₀ k, fun t ht' => ?_⟩
  rw [← hk t (le_trans (le_max_right t₀ k) ht')]
  exact ht t (le_trans (le_max_left t₀ k) ht')

/-- **Monotonicity under a longer run**, for "infinitely often". -/
theorem InfinitelyOften.of_eventuallyEq {c c' : ℕ → C} {P : C → Prop}
    (h : InfinitelyOften c P) (heq : EventuallyEq c c') : InfinitelyOften c' P := by
  obtain ⟨k, hk⟩ := heq
  intro t
  obtain ⟨t', ht', hp⟩ := h (max t k)
  refine ⟨t', le_trans (le_max_left t k) ht', ?_⟩
  rw [← hk t' (le_trans (le_max_right t k) ht')]
  exact hp

/-! ## The exploration goals -/

/-- **Exploration**: every node is visited at least once during the run.  The relation
`visited cfg v` says that the node `v` is visited in the configuration `cfg` -- for robots,
that some robot is on `v`; for agents, that some agent is on `v`. -/
def Exploration {V : Type*} (c : ℕ → C) (visited : C → V → Prop) : Prop :=
  ∀ v, ∃ t, visited (c t) v

/-- **Perpetual exploration**: every node is visited infinitely often during the run.
([Ooshita2022Ring], Definition 1: "every node is infinitely many times visited by some
robot in `E`".) -/
def PerpetualExploration {V : Type*} (c : ℕ → C) (visited : C → V → Prop) : Prop :=
  ∀ v, InfinitelyOften c (fun cfg => visited cfg v)

/-- Perpetual exploration visits every node at least once. -/
theorem PerpetualExploration.exploration {c : ℕ → C} {V : Type*}
    {visited : C → V → Prop} (h : PerpetualExploration c visited) : Exploration c visited := by
  intro v
  obtain ⟨t, -, ht⟩ := h v 0
  exact ⟨t, ht⟩

/-- The perpetual goal of a single node. -/
theorem PerpetualExploration.infinitelyOften {c : ℕ → C} {V : Type*}
    {visited : C → V → Prop} (h : PerpetualExploration c visited) (v : V) :
    InfinitelyOften c (fun cfg => visited cfg v) := h v

/-- **Exclusive perpetual exploration** (the `exclusive-perpetual` value of the goal axis
of `oblivious-exploration`): every robot visits every node infinitely often, and the
robots are never on the same node.  The third condition of the survey -- that no two
robots cross the same edge in opposite directions -- is a property of the moves of the
model, not of the temporal goal, and is not stated here; `Excl` is whatever exclusivity
condition the model imposes. -/
def ExclusivePerpetualExploration {V R : Type*} (c : ℕ → C)
    (visited : C → R → V → Prop) (Excl : Prop) : Prop :=
  (∀ r v, InfinitelyOften c (fun cfg => visited cfg r v)) ∧ Excl

/-! ## The terminating goals -/

/-- **Terminating**: from some round `T` on, every entity is stopped -- it never changes its
position or its colour again -- and the final configuration `c T` satisfies the final
predicate `final`.  ([Ooshita2022Ring], Definition 2, second condition: "there exists a
suffix of `E` such that no robots are enabled".) -/
def Terminating {R : Type*} (c : ℕ → C) (stopped : C → R → Prop) (final : C → Prop) : Prop :=
  ∃ T, (∀ t ≥ T, ∀ r, stopped (c t) r) ∧ final (c T)

/-- **Terminating exploration**: every node is visited at least once, and from some round on
every robot is stopped forever.  ([Ooshita2022Ring], Definition 2.) -/
def TerminatingExploration {V R : Type*} (c : ℕ → C) (visited : C → V → Prop)
    (stopped : C → R → Prop) : Prop :=
  Exploration c visited ∧ Terminating c stopped (fun _ => True)

/-- The terminating goal of `exploration-luminous` visits every node. -/
theorem TerminatingExploration.exploration {c : ℕ → C} {V R : Type*}
    {visited : C → V → Prop} {stopped : C → R → Prop}
    (h : TerminatingExploration c visited stopped) : Exploration c visited := h.1

/-- The terminating goal of `exploration-luminous` stops every robot for good. -/
theorem TerminatingExploration.terminating {c : ℕ → C} {V R : Type*}
    {visited : C → V → Prop} {stopped : C → R → Prop}
    (h : TerminatingExploration c visited stopped) : Terminating c stopped (fun _ => True) := h.2

/-- From the final round on, every entity is stopped. -/
theorem Terminating.stopped_after {c : ℕ → C} {R : Type*} {stopped : C → R → Prop}
    {final : C → Prop} (h : Terminating c stopped final) :
    ∃ T, ∀ t ≥ T, ∀ r, stopped (c t) r := by
  obtain ⟨T, hT, _⟩ := h
  exact ⟨T, hT⟩

/-- The final configuration satisfies the final predicate. -/
theorem Terminating.final_at {c : ℕ → C} {R : Type*} {stopped : C → R → Prop}
    {final : C → Prop} (h : Terminating c stopped final) : ∃ T, final (c T) := by
  obtain ⟨T, _, hf⟩ := h
  exact ⟨T, hf⟩

/-- If the entities that are stopped never change the configuration, then a terminating run
is eventually constant: from the final round on the configuration does not change.  This is
the formal content of "the robots stop forever". -/
theorem Terminating.eventuallyConstant {c : ℕ → C} {R : Type*} {stopped : C → R → Prop}
    {final : C → Prop} (hstable : ∀ t, (∀ r, stopped (c t) r) → c (t + 1) = c t)
    (h : Terminating c stopped final) : ∃ T, ∀ t ≥ T, c t = c T := by
  obtain ⟨T, hT, _⟩ := h
  have key : ∀ d, c (T + d) = c T := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
        calc c (T + Nat.succ d) = c (Nat.succ (T + d)) := by rw [Nat.add_succ]
          _ = c (T + d) := hstable (T + d) (fun r => hT (T + d) (Nat.le_add_right T d) r)
          _ = c T := ih
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht
  rw [hd]
  exact key d

/-- **Both goals**: the `both` value of the goal axis of `exploration-luminous` and of
`oblivious-exploration`: the two goals are to be met, possibly by two different
algorithms.  The same conjunction is written `Problems.BothGoals` for the exploration
family, where the two goals are spelled out for that family. -/
def BothGoals (Term Perp : Prop) : Prop := Term ∧ Perp

/-! ## Time measures -/

/-- The **time of first success**: the least round at which the predicate `P` holds.  The
hypothesis `h : ∃ t, P (c t)` is the promise that the predicate holds in some round; without
it there is no first success, and the time measure is undefined. -/
noncomputable def FirstTime (c : ℕ → C) (P : C → Prop) (h : ∃ t, P (c t)) : ℕ :=
  Nat.find (p := fun t => P (c t)) h

/-- The predicate holds in the round of the first success. -/
theorem FirstTime_spec {c : ℕ → C} {P : C → Prop} {h : ∃ t, P (c t)} :
    P (c (FirstTime c P h)) := by
  exact Nat.find_spec (p := fun t => P (c t)) (H := h)

/-- The first success is no later than any other success. -/
theorem FirstTime_min {c : ℕ → C} {P : C → Prop} {h : ∃ t, P (c t)} {t : ℕ}
    (hp : P (c t)) : FirstTime c P h ≤ t := by
  exact Nat.find_min' (p := fun t => P (c t)) (H := h) hp

/-- The first success is the least round at which the predicate holds. -/
theorem FirstTime_le_iff {c : ℕ → C} {P : C → Prop} {h : ∃ t, P (c t)} (t : ℕ) :
    FirstTime c P h ≤ t ↔ ∃ s ≤ t, P (c s) := by
  constructor
  · intro hle
    exact ⟨FirstTime c P h, hle, FirstTime_spec (h := h)⟩
  · rintro ⟨s, hs, hp⟩
    exact le_trans (FirstTime_min (h := h) hp) hs

/-- **Monotonicity of the time measure**: a stronger predicate is met no earlier than a
weaker one, so if `P` implies `Q` then the first success of `Q` is no later than the first
success of `P`. -/
theorem FirstTime_mono {c : ℕ → C} {P Q : C → Prop} {hp : ∃ t, P (c t)} {hq : ∃ t, Q (c t)}
    (hPQ : ∀ cfg, P cfg → Q cfg) : FirstTime c Q hq ≤ FirstTime c P hp := by
  refine FirstTime_min (h := hq) ?_
  exact hPQ _ (FirstTime_spec (h := hp))

/-- The first success is in round `0` exactly when the predicate holds in round `0`. -/
theorem FirstTime_eq_zero {c : ℕ → C} {P : C → Prop} {h : ∃ t, P (c t)} :
    FirstTime c P h = 0 ↔ P (c 0) := by
  constructor
  · intro h0
    have hspec : P (c (FirstTime c P h)) := FirstTime_spec (h := h)
    rwa [h0] at hspec
  · intro hp
    have hle : FirstTime c P h ≤ 0 := FirstTime_min (h := h) hp
    omega

/-- The **time at which the entities stop**: the first round in which every entity is
stopped.  It is the time measure of the terminating goal. -/
noncomputable def StopTime {R : Type*} (c : ℕ → C) (stopped : C → R → Prop)
    (h : ∃ t, ∀ r, stopped (c t) r) : ℕ :=
  FirstTime c (fun cfg => ∀ r, stopped cfg r) h

/-- The entities are all stopped in the round of the stop time. -/
theorem StopTime_spec {R : Type*} {c : ℕ → C} {stopped : C → R → Prop}
    {h : ∃ t, ∀ r, stopped (c t) r} :
    ∀ r, stopped (c (StopTime c stopped h)) r := by
  intro r
  exact FirstTime_spec (P := fun cfg => ∀ r, stopped cfg r) (h := h) r

/-! ## Non-vacuity: the goals can be met -/

/-- A run that never changes. -/
def constRun (cfg : C) : ℕ → C := fun _ => cfg

/-- A constant run satisfies "eventually forever" as soon as the predicate holds once. -/
theorem EventuallyForever.of_const {P : C → Prop} (cfg : C) (h : P cfg) :
    EventuallyForever (constRun cfg) P := by
  exact ⟨0, fun t _ => h⟩

/-- A constant run satisfies "infinitely often" as soon as the predicate holds once. -/
theorem InfinitelyOften.of_const {P : C → Prop} (cfg : C) (h : P cfg) :
    InfinitelyOften (constRun cfg) P := by
  intro t
  exact ⟨t, le_rfl, h⟩

/-- A constant run explores every node, if the configuration visits every node. -/
theorem Exploration.of_const {V : Type*} {visited : C → V → Prop} (cfg : C)
    (h : ∀ v, visited cfg v) : Exploration (constRun cfg) visited := by
  intro v
  exact ⟨0, h v⟩

/-- A constant run explores every node infinitely often, if the configuration visits every
node. -/
theorem PerpetualExploration.of_const {V : Type*} {visited : C → V → Prop} (cfg : C)
    (h : ∀ v, visited cfg v) : PerpetualExploration (constRun cfg) visited := by
  intro v
  exact InfinitelyOften.of_const cfg (h v)

/-- A constant run terminates, if every entity is stopped in it. -/
theorem Terminating.of_const {R : Type*} {stopped : C → R → Prop} {final : C → Prop}
    (cfg : C) (hstop : ∀ r, stopped cfg r) (hfinal : final cfg) :
    Terminating (constRun cfg) stopped final :=
  ⟨0, fun _ _ r => hstop r, hfinal⟩

/-! ## The two goals are incomparable

The survey puts terminating and perpetual exploration side by side on the `goal` axis of
`exploration-luminous` and of `oblivious-exploration`: neither implies the other, and the
value `both` asks for the two of them ([Ooshita2022Ring], §2.3; [Ilcinkas2019Exploration],
§"Exploration goals").  The two runs below check this at the level of the definitions. -/

/-- A run on the two nodes `0` and `1` in which the single robot walks to the second node
and stays there. -/
def stopRun : ℕ → ℕ := fun t => min t 1

/-- A run on the two nodes `0` and `1` in which the single robot alternates between them
forever. -/
def altRun : ℕ → ℕ := fun t => t % 2

/-- The robot is on the node `v`. -/
def onNode (cfg : ℕ) (v : Fin 2) : Prop := cfg = v.1

/-- The robot has stopped: it will not move again. -/
def hasStopped (cfg : ℕ) (_ : Unit) : Prop := cfg = 1

/-- The robot never stops. -/
def neverStops (_cfg : ℕ) (_ : Unit) : Prop := False

/-- The run `stopRun` meets the terminating goal: every node is visited, and the robot
stops for good from round `1` on. -/
theorem stopRun_terminatingExploration :
    TerminatingExploration stopRun onNode hasStopped := by
  refine ⟨?_, ⟨1, ?_, trivial⟩⟩
  · intro v
    refine ⟨v.1, ?_⟩
    exact Nat.min_eq_left (Nat.le_of_lt_succ v.isLt)
  · intro t ht r
    exact Nat.min_eq_right (by omega)

/-- The run `stopRun` does not meet the perpetual goal: the first node is visited in round
`0` only. -/
theorem stopRun_not_perpetualExploration : ¬ PerpetualExploration stopRun onNode := by
  intro h
  obtain ⟨t, ht, hp⟩ := h 0 1
  have h1 : min t 1 = 1 := Nat.min_eq_right ht
  have h2 : min t 1 = 0 := by simpa [onNode, stopRun] using hp
  omega

/-- The run `altRun` meets the perpetual goal: every node is visited infinitely often. -/
theorem altRun_perpetualExploration : PerpetualExploration altRun onNode := by
  intro v t
  by_cases h : t % 2 = v.1
  · exact ⟨t, le_rfl, h⟩
  · refine ⟨t + 1, by omega, ?_⟩
    have hv : v.1 < 2 := v.isLt
    show (t + 1) % 2 = v.1
    omega

/-- The run `altRun` does not meet the terminating goal: the robot never stops. -/
theorem altRun_not_terminatingExploration :
    ¬ TerminatingExploration altRun onNode neverStops := by
  rintro ⟨_, ⟨T, hT, _⟩⟩
  exact hT T le_rfl ()

/-- **The two goals do not imply each other**: terminating exploration does not give
perpetual exploration, and perpetual exploration does not give terminating exploration.
This is why the survey puts them side by side on the `goal` axis of `exploration-luminous`
and of `oblivious-exploration`. -/
theorem terminating_ne_perpetual :
    ¬ (∀ (c : ℕ → ℕ) (visited : ℕ → Fin 2 → Prop) (stopped : ℕ → Unit → Prop),
        TerminatingExploration c visited stopped → PerpetualExploration c visited) ∧
    ¬ (∀ (c : ℕ → ℕ) (visited : ℕ → Fin 2 → Prop) (stopped : ℕ → Unit → Prop),
        PerpetualExploration c visited → TerminatingExploration c visited stopped) := by
  refine ⟨fun h => stopRun_not_perpetualExploration
    (h stopRun onNode hasStopped stopRun_terminatingExploration), ?_⟩
  rintro h
  exact altRun_not_terminatingExploration
    (h altRun onNode neverStops altRun_perpetualExploration)

/-! ## The goal combinators

Every goal of the survey is one of a handful of **shapes**: it holds at some
round, it holds from some round on, it holds again and again, the run settles,
every node is visited, every node is visited again and again, every entity stops.
The combinators below name those shapes once, and every family writes its goal as
one of them.

Each combinator is tied to the predicate of the first part of this file that it
generalises, and each tie is proved **once**, here:

| combinator | the predicate it is |
| --- | --- |
| `Reach P c` | `Eventually c (fun x => P x)` |
| `Hold P c` | `EventuallyForever c (fun x => P x)` |
| `Recur P c` | `InfinitelyOften c (fun x => P x)` |
| `Covers vis c` | `Exploration c vis` |
| `CoversOften vis c` | `PerpetualExploration c vis` |
| `AllStop stopped c` | `Terminating c stopped (fun _ => True)` |

The three *readings* of termination of the survey (`docs/library-redesign.md`,
§3.3) are then one-liners over these combinators:

* the *luminous* reading: `Covers visited c ∧ AllStop stopped c`;
* the *oblivious* reading: `Covers visited c ∧ Settle (fun _ => True) c`;
* the *walk* reading: a single walk covers and then halts.
-/

/-- **Reach**: the predicate `P` holds in at least one round of the run `c`. -/
def Reach (P : C → Prop) (c : ℕ → C) : Prop :=
  ∃ t, P (c t)

/-- **Hold**: from some round `T` on, the predicate `P` holds in every round of the
run `c`.  This is the shape of a property that is *reached and then kept*. -/
def Hold (P : C → Prop) (c : ℕ → C) : Prop :=
  ∃ T, ∀ t ≥ T, P (c t)

/-- **Recur**: the predicate `P` holds in arbitrarily late rounds of the run `c`. -/
def Recur (P : C → Prop) (c : ℕ → C) : Prop :=
  ∀ t, ∃ t' ≥ t, P (c t')

/-- **Settle**: the predicate `P` holds in some round `T`, and from that round on the
run does not change.  This is the shape of the *oblivious* reading of termination:
the entities have no stop state, so they stop when the configuration stops
changing. -/
def Settle (P : C → Prop) (c : ℕ → C) : Prop :=
  ∃ T, P (c T) ∧ ∀ t ≥ T, c t = c T

/-- **Covers**: every value is visited at least once during the run. -/
def Covers {V : Type*} (vis : C → V → Prop) (c : ℕ → C) : Prop :=
  ∀ v, Reach (vis · v) c

/-- **Covers often**: every value is visited infinitely often during the run. -/
def CoversOften {V : Type*} (vis : C → V → Prop) (c : ℕ → C) : Prop :=
  ∀ v, Recur (vis · v) c

/-- **All stop**: from some round on, every entity is stopped. -/
def AllStop {R : Type*} (stopped : C → R → Prop) (c : ℕ → C) : Prop :=
  Hold (fun x => ∀ r, stopped x r) c

/-- **Gathered**: all the entities are at the same place. -/
def Gathered {ι X : Type*} (x : ι → X) : Prop :=
  ∃ p, ∀ i, x i = p

/-- **Dispersed**: no two entities are at the same place. -/
def Dispersed {ι V : Type*} (x : ι → V) : Prop :=
  Function.Injective x

/-- **On good**: the goal `G` holds of the run restricted to the correct entities.
The faulty entities are frozen at their initial value, so that the goal is read on
the correct ones alone. -/
def OnGood {ι X : Type*} (good : Set ι) (G : (ℕ → ι → X) → Prop) :
    (ℕ → ι → X) → Prop :=
  fun x => G (fun t => fun i => if i ∈ good then x t i else x 0 i)

/-! ### The ties with the predicates of the first part -/

/-- `Reach` is "eventually". -/
theorem Reach_iff_eventually {P : C → Prop} {c : ℕ → C} :
    Reach P c ↔ Eventually c (fun x => P x) := Iff.rfl

/-- `Hold` is "eventually forever". -/
theorem Hold_iff_eventuallyForever {P : C → Prop} {c : ℕ → C} :
    Hold P c ↔ EventuallyForever c (fun x => P x) := Iff.rfl

/-- `Recur` is "infinitely often". -/
theorem Recur_iff_infinitelyOften {P : C → Prop} {c : ℕ → C} :
    Recur P c ↔ InfinitelyOften c (fun x => P x) := Iff.rfl

/-- `Settle` is "reached, and then the run does not change". -/
theorem Settle_iff {P : C → Prop} {c : ℕ → C} :
    Settle P c ↔ ∃ T, P (c T) ∧ ∀ t ≥ T, c t = c T := Iff.rfl

/-- `Covers` is exploration. -/
theorem Covers_iff_exploration {V : Type*} {vis : C → V → Prop} {c : ℕ → C} :
    Covers vis c ↔ Exploration c vis := Iff.rfl

/-- `Covers often` is perpetual exploration. -/
theorem CoversOften_iff_perpetualExploration {V : Type*} {vis : C → V → Prop} {c : ℕ → C} :
    CoversOften vis c ↔ PerpetualExploration c vis := Iff.rfl

/-- `All stop` is the first half of `Terminating`: the entities are stopped from
some round on, and the final predicate is trivial. -/
theorem AllStop_iff_terminating {R : Type*} {stopped : C → R → Prop} {c : ℕ → C} :
    AllStop stopped c ↔ Terminating c stopped (fun _ => True) := by
  constructor
  · rintro ⟨T, hT⟩
    exact ⟨T, hT, trivial⟩
  · rintro ⟨T, hT, _⟩
    exact ⟨T, hT⟩

/-- **The terminating goal of the *luminous* reading**, in the vocabulary of the
combinators: every node is visited, and every entity stops for good. -/
theorem terminatingExploration_iff_covers_allStop {V R : Type*} {vis : C → V → Prop}
    {stopped : C → R → Prop} {c : ℕ → C} :
    TerminatingExploration c vis stopped ↔ Covers vis c ∧ AllStop stopped c := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨T, hT, _⟩ := h2
    exact ⟨h1, ⟨T, hT⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨T, hT⟩ := h2
    exact ⟨h1, ⟨T, hT, trivial⟩⟩

/-- `Both goals` is the conjunction of the two goals. -/
theorem BothGoals_iff {P Q : Prop} : BothGoals P Q ↔ P ∧ Q := Iff.rfl

/-- The *oblivious* reading of termination: a terminating run, whose entities are
frozen once they are stopped, is eventually constant. -/
theorem Settle_of_terminating {R : Type*} {stopped : C → R → Prop} {final : C → Prop}
    {c : ℕ → C} (hstable : ∀ t, (∀ r, stopped (c t) r) → c (t + 1) = c t)
    (h : Terminating c stopped final) : Settle (fun _ => True) c := by
  obtain ⟨T', hT'⟩ := Terminating.eventuallyConstant hstable h
  exact ⟨T', trivial, fun t ht => hT' t ht⟩

/-! ### Non-vacuity -/

/-- A goal is **non-trivial** when it is met by some run and missed by some other
run.  This is the property every family of the survey must check: a goal that
every run satisfies, or that no run satisfies, says nothing. -/
structure NonTrivial (G : (ℕ → C) → Prop) : Prop where
  /-- some run satisfies the goal -/
  sat : ∃ c, G c
  /-- some run does not satisfy the goal -/
  unsat : ∃ c, ¬ G c

/-- A goal is non-trivial when it is met by some run and missed by another. -/
theorem NonTrivial.of_sat_of_unsat {G : (ℕ → C) → Prop}
    (hs : ∃ c, G c) (hu : ∃ c, ¬ G c) : NonTrivial G :=
  ⟨hs, hu⟩

/-- The non-triviality of a goal gives a run that satisfies it. -/
theorem NonTrivial.satisfies {G : (ℕ → C) → Prop} (h : NonTrivial G) : ∃ c, G c :=
  h.sat

/-- The non-triviality of a goal gives a run that does not satisfy it. -/
theorem NonTrivial.fails {G : (ℕ → C) → Prop} (h : NonTrivial G) : ∃ c, ¬ G c :=
  h.unsat

end MobilityMatters.Goals
