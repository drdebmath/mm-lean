module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# Communication sub-rounds for the graph-agent engine (hub task #779, engine finding E3)

**The finding (audit #196, engine finding E3).**  The graph-agent engine has **one exchange per
round**: in a round an agent takes one *Look* (`Graphs.AgentsRound.agentSystem`, field `look`), whose
`others` the index-free programs read through `collapseView` (`Assemble/GraphAgents/Core.lean`), then
one *Compute* and one *Move*.  Some sources allow any bounded number of **communication sub-rounds**
among co-located agents inside one round, before the move.

**The source reading (theorem, page, quantifiers).**
* [Das2021MemoryOptimal] §2 "Time Cycle" p.3: "Each round consists of the following. The robots
  first performs a series of synchronous computations and communications. These are called
  subrounds. In each subround, a robot performs some local computations and then broadcasts some
  messages. The messages received in the ith subround are read in the (i + 1)th subround. ...
  Then robots move through some port or remains at the current node."  §3.1 p.4: LeaderElection()
  "allows exactly one robot to be selected as the leader within one round" and "terminates in
  O(log k) subrounds with high probability".  Quantifiers: in every round, every robot, a finite
  number of sub-rounds (unbounded over rounds), messages only among co-located robots, positions
  fixed until the move.
* [Molla2019Randomness] §3 p.7: "any amount of communication is allowed to take place between
  robots within a single round of the system, so long as the amount of communication is bounded";
  Theorem 1 p.8: Local-Leader-Election "can be run by multiple robots, each having O(1) bits of
  memory and co-located at a node, to select a common leader within one round of the system"
  (O(log n) sub-rounds w.h.p.).
* [Kshemkalyani2019Efficient]: its rows (the Ω(k) time lower bound) use no sub-round; see below.

**What this file adds (a component, no model).**
* `coLights pos L a`: the multiset of the lights of the agents other than `a` at `a`'s node.
  `collapse_look_others` (the bridge to the engine): the `others` an index-free program reads in the
  engine's one *Look* is exactly `coLights` of the configuration.  So an engine round is one exchange.
* `subround pos talk`: one communication sub-round (every agent updates its state and light from
  its own and `coLights`; nobody moves).  `communicate pos talk m`: `m` sub-rounds.
* `GraphSubroundProgram`: an index-free program (`GraphUniformProgram`) with `subrounds` sub-rounds
  per round and a `talk` function; `preRound` is its communication phase, run before the engine's
  *Look-Compute-Move*.
* **The older reading recovered on its subcase** (no sub-rounds): `ofUniform_preRound` (a program of
  the engine, read with zero sub-rounds, has the identity as communication phase, so its round is the
  engine's round), `preRound_of_subrounds_zero`, `preRound_of_idle` (a `talk` that changes nothing
  gives the engine's round for any number of sub-rounds), `communicate_add` (`m + n` sub-rounds are
  `m` after `n`: a round with `m` sub-rounds is `m` exchange-only rounds of the one-exchange reading).
* **One separating execution** (`counter_source`, `counter_oneExchange`): two co-located agents, each
  light a counter, `counterTalk` sets it to one more than the largest counter it hears.  With `m`
  sub-rounds the counters reach `m` within **one** round; one exchange per round, they reach `m`
  exactly at round `m` (`counter_oneExchange_iff`).

**Affected variant builders.**  Dispersion `anonymous-randomized` (the only graph-agent variant whose
sources, [Molla2019Randomness] and [Das2021MemoryOptimal], use sub-rounds; NO MODEL, #196 E1).
Dispersion `more-agents` and Exploration `randomized` (also NO MODEL) read their sources' rounds; no
generated graph-agent model reads sub-rounds.  E4 already gives the engine's view the whole multiset of
co-located lights, so the *first* sub-round of [Das2021MemoryOptimal] §3.1 ("am I alone?") is free in
the engine; symmetry breaking among anonymous agents (local leader election) is not: it needs coins
(E1, `RandomizedProgram.lean`) and Θ(log k) exchanges w.h.p., i.e. Θ(log k) engine rounds.

**Rows (source → Lean → status).**

| row | source | effect of E3 | status here |
|---|---|---|---|
| `obligation_Molla2019Randomness_anonymous_randomized_0` (time O(m)) | [Molla2019Randomness] Thm 4 p.12, LLE Thm 1 p.8 | relies on sub-rounds: one LLE per settled node in one round; engine rounds pay O(log n) w.h.p. per LLE | WITHHELD (NOT STATED, #196 E1); flagged: time row relies on sub-rounds |
| `obligation_Das2021MemoryOptimal_anonymous_randomized_1` (time O(k²)) | [Das2021MemoryOptimal] Thm 7 p.12 "assuming that LeaderElection() terminates each time" | relies on sub-rounds (LeaderElection() in one round, §3.1 p.4) | WITHHELD (NOT STATED); flagged |
| memory parts of both rows | Molla Thm 4 p.12; Das Thm 6 p.12 | none: sub-round state is O(1) bits of the robot's memory | WITHHELD (NOT STATED, E1 only) |
| `obligation_lb_Kshemkalyani2019Efficient_anonymous_randomized_0` (Ω(k) time) | [Kshemkalyani2019Efficient] | none: an engine round is a source round with no extra sub-round (`ofUniform_preRound`), so a source lower bound transfers to the engine (modulo E4) | WITHHELD (NOT STATED, E1) |
| `obligation_lb_Molla2019Randomness_anonymous_randomized_1`, `obligation_optimal_memory_anonymous_randomized` (memory) | [Molla2019Randomness] Thm 7 p.17 | none | WITHHELD (NOT STATED, E1) |

**Not done here, and why.**  No generated model reads this component: wiring needs coordinated
generator scope (`generate_models.py`, `Compose`) and the randomized model of #777 / #196 (coins,
success with probability 1, w.h.p. time); the statements here are deterministic, per configuration.
The time rows stay NOT STATED; when a model is built, either it reads sub-rounds (this component) or
the rows' time bounds must be multiplied by the engine rounds an LLE costs.
-/

namespace MobilityMatters.Assemble.GraphAgents.Subrounds

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents

section Exchange

variable {ι V S M : Type} [Fintype ι] [DecidableEq ι] [DecidableEq V]

/-- The lights of the agents other than `a` at `a`'s node (the engine's `others`, as a multiset). -/
def coLights (pos : ι → V) (L : ι → M) (a : ι) : Multiset M :=
  (Finset.univ.filter fun b => b ≠ a ∧ pos b = pos a).val.map L

/-- **One communication sub-round** ([Das2021MemoryOptimal] §2 p.3): every agent computes a new state
and light from its own and the lights of the co-located agents; nobody moves. -/
def subround (pos : ι → V) (talk : S → M → Multiset M → S × M) (c : ι → S × M) : ι → S × M :=
  fun a => talk (c a).1 (c a).2 (coLights pos (fun b => (c b).2) a)

/-- `m` communication sub-rounds at fixed positions. -/
def communicate (pos : ι → V) (talk : S → M → Multiset M → S × M) (m : ℕ) :
    (ι → S × M) → ι → S × M :=
  (subround pos talk)^[m]

@[simp] theorem communicate_zero (pos : ι → V) (talk : S → M → Multiset M → S × M) :
    communicate pos talk 0 = id := rfl

/-- `m + 1` sub-rounds are one more `subround` applied to the configuration after `m` sub-rounds, at the same fixed positions `pos`. -/
theorem communicate_succ (pos : ι → V) (talk : S → M → Multiset M → S × M) (m : ℕ)
    (c : ι → S × M) :
    communicate pos talk (m + 1) c = subround pos talk (communicate pos talk m c) :=
  Function.iterate_succ_apply' _ _ _

/-- `m + n` sub-rounds are `m` sub-rounds after `n`: a round with `m` sub-rounds is `m`
exchange-only rounds of the one-exchange reading. -/
theorem communicate_add (pos : ι → V) (talk : S → M → Multiset M → S × M) (m n : ℕ) :
    communicate pos talk (m + n) = communicate pos talk m ∘ communicate pos talk n := by
  simp [communicate, Function.iterate_add]

/-- A `talk` that changes nothing gives the identity, for any number of sub-rounds. -/
theorem communicate_idle (pos : ι → V) (talk : S → M → Multiset M → S × M)
    (h : ∀ s x o, talk s x o = (s, x)) (m : ℕ) : communicate pos talk m = id := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext c a
    rw [communicate_succ, ih]
    simp [subround, h]

end Exchange

/-- **The bridge to the engine (E3).**  In the engine's one *Look* of a round, the `others` that an
index-free program reads (`collapseView`) is exactly `coLights` of the configuration: an engine round
is one exchange. -/
theorem collapse_look_others {k : ℕ} {V : Type} [DecidableEq V] {D : ℕ} {M W E X : Type}
    (G : PortGraph V D) (perceive : X → (Fin k → V × AgentMemory M (Fin D)) → Fin k → E)
    (env : AgentEnv V W X) (c : Fin k → V × AgentMemory M (Fin D)) (i : Fin k) :
    (collapseView (k := k) (Mem := AgentMemory M (Fin D)) (P := Fin D) (W := W) (E := E)
      ((agentSystem G perceive).look env c i)).others
      = coLights (fun b => (c b).1) (fun b => (c b).2) i := by
  classical
  simp only [collapseView, agentSystem, coLights]
  rw [Multiset.filterMap_map, Finset.filter_val]
  simp only [Function.id_comp, ne_eq]
  generalize (Finset.univ : Finset (Fin k)).val = s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.filter_cons]
    by_cases h1 : a = i
    · simp [h1, ih]
    · by_cases h2 : (c a).1 = (c i).1
      · simp [h1, h2, ih]
      · simp [h1, h2, ih]

/-! ## The program component -/

/-- **An index-free program with communication sub-rounds**: an engine program `base`, a number of
sub-rounds per round, and the `talk` of a sub-round (state, own light, co-located lights ↦ new state
and light). -/
structure GraphSubroundProgram where
  base : GraphUniformProgram
  subrounds : ℕ
  talk : ∀ D, Fin base.states → base.Mem D → Multiset (base.Mem D) →
    Fin base.states × base.Mem D

namespace GraphSubroundProgram

/-- The engine program read with no sub-round (the older reading). -/
def ofUniform (u : GraphUniformProgram) : GraphSubroundProgram where
  base := u
  subrounds := 0
  talk := fun _ s x _ => (s, x)

/-- The communication phase of a round, before the engine's *Look-Compute-Move*. -/
def preRound (p : GraphSubroundProgram) (D : ℕ) {ι V : Type} [Fintype ι] [DecidableEq ι]
    [DecidableEq V] (pos : ι → V) :
    (ι → Fin p.base.states × p.base.Mem D) → ι → Fin p.base.states × p.base.Mem D :=
  communicate pos (p.talk D) p.subrounds

/-- **Recovery.**  The engine program, read with no sub-round, has the identity as communication
phase: its round is the engine's round. -/
theorem ofUniform_preRound (u : GraphUniformProgram) (D : ℕ) {ι V : Type} [Fintype ι]
    [DecidableEq ι] [DecidableEq V] (pos : ι → V) : (ofUniform u).preRound D pos = id := rfl

/-- If the program has `subrounds = 0`, its communication phase is the identity at every `D` and every positions map `pos`: the round is the engine round. -/
theorem preRound_of_subrounds_zero (p : GraphSubroundProgram) (h : p.subrounds = 0) (D : ℕ)
    {ι V : Type} [Fintype ι] [DecidableEq ι] [DecidableEq V] (pos : ι → V) :
    p.preRound D pos = id := by
  simp [preRound, h]

/-- If `talk` for `D` leaves every state and light unchanged (`talk s x o = (s, x)`), then the communication phase is the identity for any number of sub-rounds and any `pos`: the round is the engine round. -/
theorem preRound_of_idle (p : GraphSubroundProgram) (D : ℕ)
    (h : ∀ s x o, p.talk D s x o = (s, x)) {ι V : Type} [Fintype ι] [DecidableEq ι]
    [DecidableEq V] (pos : ι → V) : p.preRound D pos = id :=
  communicate_idle pos (p.talk D) h p.subrounds

end GraphSubroundProgram

/-! ## A separating execution -/

/-- Each agent's light is a counter; a sub-round sets it to one more than the largest it hears. -/
def counterTalk : Unit → ℕ → Multiset ℕ → Unit × ℕ := fun _ _ others => ((), others.sup + 1)

/-- Two co-located agents. -/
def together : Fin 2 → Unit := fun _ => ()

/-- With two agents at the same node, the lights heard by agent `a` are the singleton multiset holding the other agent's light: `L 1` if `a = 0`, else `L 0`. -/
theorem coLights_two (L : Fin 2 → ℕ) (a : Fin 2) :
    coLights together L a = {L (if a = 0 then 1 else 0)} := by
  fin_cases a <;> rfl

/-- Both counters start at `0`. -/
def zeroConf : Fin 2 → Unit × ℕ := fun _ => ((), 0)

/-- `r` exchanges bring both counters to `r`. -/
theorem counter_iterate (r : ℕ) : communicate together counterTalk r zeroConf = fun _ => ((), r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext a
    rw [communicate_succ, ih]
    simp [subround, counterTalk, coLights_two]

/-- **Source reading**: with `m` sub-rounds, the counters reach `m` within one round. -/
theorem counter_source (m : ℕ) (a : Fin 2) :
    (communicate together counterTalk m zeroConf a).2 = m := by
  rw [counter_iterate]

/-- **One exchange per round** (the engine, `collapse_look_others`): after `r` rounds the counters
are `r`. -/
theorem counter_oneExchange (r : ℕ) (a : Fin 2) :
    ((subround together counterTalk)^[r] zeroConf a).2 = r :=
  counter_source r a

/-- The counters read `m` after exactly `m` one-exchange rounds: one source round with `m` sub-rounds
costs `m` engine rounds. -/
theorem counter_oneExchange_iff (m r : ℕ) (a : Fin 2) :
    ((subround together counterTalk)^[r] zeroConf a).2 = m ↔ r = m := by
  rw [counter_oneExchange]

end MobilityMatters.Assemble.GraphAgents.Subrounds
