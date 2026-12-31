module

public import MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels
public import MobilityMatters.Formalization.Claims.GatheringGraphs.WeakByzantine
public import MobilityMatters.Formalization.Claims.GatheringGraphs.Byzantine

@[expose] public section

/-!
# Byzantine gathering: the claims of [Dieudonne2014Mischief] and [Bouchard2016Byzantine]

Hub task #7067, statements and non-vacuity (contract approved 24 Dec 2026). No algorithm of the two
papers is proved here; the proofs are in `FaultBudget/`. The rows
`obligation_Dieudonne2014Mischief_weak_byzantine_0`, `obligation_Dieudonne2014Mischief_byzantine_0` and
`obligation_Bouchard2016Byzantine_byzantine_1` were false as generated until 25 Dec 2026 (#6086, #6087):
they admitted one good agent with `n` unknown and dropped the bound on the number of good agents. They
now state the claims of this file, and `Rows/ByzantineBudget.lean` proves them. Here the claims are stated over the four families with dormant agents of
`FaultBudgetWakeModels` (#107), with the number of good agents as the sources bound it. The lower bounds and the tight teams are PROVED in `Rows/ByzantineTeam.lean`, over the same
wake-run families, except the known-size strongly Byzantine lower bound, which is bound at `FsK`
(simultaneous start, no `stop`; `goodQuestionOnFrom_FsK`)
(with the common first declaration on the unknown-size and tight rows); the preview obligations
over the old simultaneous families are listed with their statuses in
`Formalization/Previews/GatheringGraphs/FaultBudget.lean`.

**Sources.** The model: [Dieudonne2014Mischief] p. 1:3, [Bouchard2016Byzantine] pp. 1-2 (anonymous
connected graph with port numbers, distinct starts and labels, synchronous rounds, dormant agents
woken by the adversary or by the first visitor, at most `f` Byzantine agents, `f` known). The time is
the number of rounds from the first wake-up of a good agent to the stop of all good agents
([Dieudonne2014Mischief] p. 1:3). The length of a label is that of its binary representation
(p. 1:7).

Each claim reads: for every `f ≥ 1` there is one algorithm that solves **every** admitted instance with
at least `k f` good and at most `f` other agents, in every wake run, and such an instance exists.

| source | Lean name | status |
|---|---|---|
| [Dieudonne2014Mischief] Thm 3.6, p. 1:10: weak, `n` known, any number of good agents | `dieudonne36` | PROVED in `FaultBudget/WeakKnown.lean`; weaker than the source by V1 |
| the same, time at most `4 n^4 P(n, length of λ)`, `λ` the largest label of a good agent | `dieudonne36Time` | PROVED in `FaultBudget/WeakKnown.lean`; weaker than the source by V1 |
| [Dieudonne2014Mischief] Thm 3.10, p. 1:14: weak, `n` unknown, `f + 2` good agents | `dieudonne310` | PROVED in `FaultBudget/WeakUnknown.lean`; weaker than the source by V1 |
| the same, time polynomial in `n` and the length of `λ` | `dieudonne310Time` | PROVED in `FaultBudget/WeakUnknown.lean`; weaker than the source by V1 |
| [Dieudonne2014Mischief] Thm 4.5, p. 1:24: strong, `n` known, `2f + 1` | `dieudonne45` | PROVED in `FaultBudget/StrongKnown.lean`; weaker than the source by V1 |
| [Dieudonne2014Mischief] Thm 4.6, p. 1:25: strong, `n` unknown, `4f + 2` | `dieudonne46` | PROVED in `FaultBudget/StrongUnknown.lean`; weaker than the source by V1 |
| [Bouchard2016Byzantine] Thm 3.3, p. 5: strong, `n` known, `f + 1` | `bouchard33` | PROVED in `FaultBudget/StrongKnown.lean`; weaker than the source by V1 |
| [Bouchard2016Byzantine] Thm 4.3, p. 18: strong, `n` unknown, `f + 2` | `bouchard43` | PROVED in `FaultBudget/StrongUnknown.lean`; weaker than the source by V1 |
| the six theorems with the simultaneous stop (V1 repaired) | `dieudonne36Strict`, `dieudonne310Strict`, `dieudonne45Strict`, `dieudonne46Strict`, `bouchard33Strict`, `bouchard43Strict` | PROVED in the four files `WeakKnown`, `WeakUnknown`, `StrongKnown`, `StrongUnknown` of `FaultBudget/` |
| Thms 3.6 and 3.10 with the round of the common stop bounded | `dieudonne36StrictTime`, `dieudonne310StrictTime` | PROVED in `FaultBudget/WeakKnown.lean` and `FaultBudget/WeakUnknown.lean` |
| [Dieudonne2014Mischief] Thm 4.4 (randomized, `2f + 1` good agents, `n` known) | none | NOT STATED: the engine has no random source (E1) |
| a polynomial upper bound on `n` in place of `n` ([Dieudonne2014Mischief] p. 1:4) | none | NOT STATED |
| the exponential time of Thms 4.5 and 4.6 (p. 1:4) | none | NOT STATED: the theorems give no formula |

| checked here | Lean name | status |
|---|---|---|
| strict implies plain, for the six claims | `dieudonne36_of_strict` and its five companions | PROVED |
| the strict time bound implies the strict claim and the plain time bound | `dieudonne36Strict_of_time`, `dieudonne36Time_of_strict`, `dieudonne310Strict_of_time`, `dieudonne310Time_of_strict` | PROVED |
| a time bound implies the claim without time | `dieudonne36_of_time`, `dieudonne310_of_time` | PROVED |
| Bouchard implies Dieudonné, plain and strict | `dieudonne45_of_bouchard33`, `dieudonne46_of_bouchard43`, `dieudonne45Strict_of_bouchard33Strict`, `dieudonne46Strict_of_bouchard43Strict` | PROVED |
| a claim for strongly Byzantine agents holds for weakly Byzantine ones; so Thm 4.3 gives Thm 3.10 without its time | `weak_of_strong`, `strict_weak_of_strong`, `dieudonne310_of_bouchard43`, `dieudonne310Strict_of_bouchard43Strict` | PROVED |
| for every budget and every `k ≥ 1` the class is inhabited, for every algorithm | `coversEvery_FwUW`, `coversEvery_FwKW`, `coversEvery_FsUW`, `coversEvery_FsKW` | PROVED |
| the assumptions are those of the variants | `FwUW_assumptions`, `FwKW_assumptions`, `FsUW_assumptions`, `FsKW_assumptions` | PROVED |
| a program that solves an admitted instance (one good agent), strictly and in time `0` | `declare_solves_weak`, `declare_solves_strong`, `declare_stops_weak`, `declare_stops_strong` | PROVED |
| the same program fails with `k ≥ 2` good agents on the ring | `declare_fails_weak`, `declare_fails_strong`, `declare_not_dieudonne36` | PROVED |

**Deviations.**
* **V1, the goal.** `TerminatingGathersWithDetection` asks for a round from which the good agents stay on
  one node and in which all of them declare. It does not ask that this is the first declaration, so a
  program that declares in every round meets that part for free. The sources ask that the good agents
  declare and stop in the same round. The plain claims are therefore weaker than the theorems.
  `SimultaneousStopAt` adds the missing part: every good agent is awake and declares in round `T`,
  none declared in an earlier round in which it was awake, and all stay from `T` on. (A dormant agent
  does not execute the program, so the output read off its initial state is no declaration.)
* **V2, memory.** `Solves` also asks that the register of an agent is bounded over all wake runs of the
  instance (#107, Q1). The sources allow unlimited memory. The strict claims keep this requirement, so
  they are stronger than the sources here; a Byzantine light can hold any number, and a proof
  has to cap what it stores.
* **V3, knowledge of `f`.** Thm 3.6 needs no knowledge of `f` (p. 1:4). The claim gives one algorithm
  for each `f`, which is weaker.
* **V4, labels and ports.** Label `0` is admitted (the sources have positive labels): stronger. The
  programs know the port bound `D` and see the arrival port of every incident edge: weaker.
* **V5, scope.** `f = 0` is outside the claims (#54), and the three NOT STATED lines above.

The solver covers one good agent only, that is, an instance of the class of `dieudonne36`. A solver
on an instance of the other five classes, which need two good agents or more, is NOT FORMALISED.
-/

namespace MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.GatheringGraphs.Models
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetModels
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels

/-! ## The six claims -/

/-- **[Dieudonne2014Mischief], Theorem 3.6 (p. 1:10)**, without its time bound: weakly Byzantine
agents, `n` known, any number of good agents. Proved in `FaultBudget/WeakKnown.lean`; weaker than the source by V1. -/
def dieudonne36 : Prop := GoodClaimOn FwKW (fun _ => 1)

/-- **[Dieudonne2014Mischief], Theorem 3.10 (p. 1:14)**, without its time bound: weakly Byzantine
agents, `n` unknown, at least `f + 2` good agents. Proved in `FaultBudget/WeakUnknown.lean`; weaker than the source by V1. -/
def dieudonne310 : Prop := GoodClaimOn FwUW (fun f => f + 2)

/-- **[Dieudonne2014Mischief], Theorem 4.5 (p. 1:24)**: strongly Byzantine agents, `n` known, at least
`2f + 1` good agents. Proved in `FaultBudget/StrongKnown.lean`; weaker than the source by V1. -/
def dieudonne45 : Prop := GoodClaimOn FsKW (fun f => 2 * f + 1)

/-- **[Dieudonne2014Mischief], Theorem 4.6 (p. 1:25)**: strongly Byzantine agents, `n` unknown, at
least `4f + 2` good agents. Proved in `FaultBudget/StrongUnknown.lean`; weaker than the source by V1. -/
def dieudonne46 : Prop := GoodClaimOn FsUW (fun f => 4 * f + 2)

/-- **[Bouchard2016Byzantine], Theorem 3.3 (p. 5)**: strongly Byzantine agents, `n` known, at least
`f + 1` good agents. Proved in `FaultBudget/StrongKnown.lean`; weaker than the source by V1. -/
def bouchard33 : Prop := GoodClaimOn FsKW (fun f => f + 1)

/-- **[Bouchard2016Byzantine], Theorem 4.3 (p. 18)**: strongly Byzantine agents, `n` unknown, at least
`f + 2` good agents. Proved in `FaultBudget/StrongUnknown.lean`; weaker than the source by V1. -/
def bouchard43 : Prop := GoodClaimOn FsUW (fun f => f + 2)

/-! ## The two time bounds -/

/-- The length of the binary representation of the largest label of a good agent (the first
`goodCount` agents of the instance). -/
def goodLabelLen (w : GraphAgentInstance) : ℕ :=
  Nat.size ((Finset.univ.filter fun i : Fin w.team => i.val < w.goodCount).sup w.labels)

/-- `GoodClaimOn` with a time bound: the time of the model, counted from the first wake-up of a good
agent, is at most `T f w` on every instance `w` of the class. -/
def GoodClaimTimeOn (F : FaultFamily) (k : ℕ → ℕ) (T : ∀ f, (F.model f).World → ℕ) : Prop :=
  ∀ f, 1 ≤ f →
    ClaimTOn (F.model f) (F.AtLeastClass f (k f)) .finite .finite .finite (.atMost (T f))

theorem GoodClaimTimeOn.goodClaimOn {F : FaultFamily} {k : ℕ → ℕ}
    {T : ∀ f, (F.model f).World → ℕ} (h : GoodClaimTimeOn F k T) : GoodClaimOn F k :=
  fun f hf => let ⟨a, C, hm⟩ := h f hf; ⟨a, C, hm.finite⟩

/-- `P` is at most a polynomial in its two arguments. -/
def PolyBounded (P : ℕ → ℕ → ℕ) : Prop := ∃ c d, ∀ a b, P a b ≤ c * (a + b + 1) ^ d

/-- The bound of Theorem 3.6: `4 n^4 P(n, length of λ)`. -/
def time36 (P : ℕ → ℕ → ℕ) (w : GraphAgentInstance) : ℕ :=
  4 * instanceSize w ^ 4 * P (instanceSize w) (goodLabelLen w)

/-- The bound of Theorem 3.10: a polynomial in `n` and the length of `λ`. -/
def time310 (c d : ℕ) (w : GraphAgentInstance) : ℕ :=
  c * (instanceSize w + goodLabelLen w + 1) ^ d

/-- **[Dieudonne2014Mischief], Theorem 3.6 (p. 1:10), with its time**: `P` is the polynomial of the
rendezvous procedure of the paper (pp. 1:6-1:7), which gives no exponent, so `P` is quantified. It does
not depend on `f`. Proved in `FaultBudget/WeakKnown.lean`; weaker than the source by V1. -/
def dieudonne36Time : Prop := ∃ P, PolyBounded P ∧
  GoodClaimTimeOn FwKW (fun _ => 1) fun _ (w : GraphAgentInstance × ℕ) => time36 P w.1

/-- **[Dieudonne2014Mischief], Theorem 3.10 (p. 1:14), with its time**. The polynomial does not
depend on `f`. Proved in `FaultBudget/WeakUnknown.lean`; weaker than the source by V1. -/
def dieudonne310Time : Prop := ∃ c d,
  GoodClaimTimeOn FwUW (fun f => f + 2) fun _ (w : GraphAgentInstance) => time310 c d w

theorem dieudonne36_of_time (h : dieudonne36Time) : dieudonne36 :=
  let ⟨_, _, h⟩ := h; h.goodClaimOn

theorem dieudonne310_of_time (h : dieudonne310Time) : dieudonne310 :=
  let ⟨_, _, h⟩ := h; h.goodClaimOn

/-! ## The simultaneous stop (V1) -/

/-- **The good agents stop together in round `T`** ([Dieudonne2014Mischief] p. 1:3,
[Bouchard2016Byzantine] pp. 2-3): from round `T` on they stay on one node, every good agent is awake
in round `T` and declares, and no good agent declared in an earlier round in which it was awake. -/
def SimultaneousStopAt {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) (T : ℕ) : Prop :=
  (∃ v, ∀ t ≥ T, ∀ i ∈ goodTeamOf (p := a.program) (w := w), agentPosition e t i = v) ∧
    (∀ i ∈ goodTeamOf (p := a.program) (w := w),
      i ∈ e.sched T ∧ flagOf (algorithmOutput e T i) = true) ∧
    ∀ t < T, ∀ i ∈ goodTeamOf (p := a.program) (w := w),
      i ∈ e.sched t → flagOf (algorithmOutput e t i) = false

/-- In every wake run of the instance the good agents stop together in some round. -/
def SimultaneousStop (X : Parts) (axes : GraphAgentAxes) (a : GraphAgentAlgorithm)
    (w : GraphAgentInstance) : Prop :=
  ∀ (h : a.program.agents = w.team) (e : GraphAgentExecution a w),
    WakeRun e → e.conf 0 = X.initialConf w a.program h → X.execOk axes w h e →
      ∃ T, SimultaneousStopAt e T

/-- In every wake run the good agents stop together at most `t` rounds after the first wake-up of a
good agent. The bound is on the round of the common stop itself; `t = ⊤` is no bound. -/
def SimultaneousStopWithin (X : Parts) (axes : GraphAgentAxes) (a : GraphAgentAlgorithm)
    (w : GraphAgentInstance) (t : ℕ∞) : Prop :=
  ∀ (h : a.program.agents = w.team) (e : GraphAgentExecution a w),
    WakeRun e → e.conf 0 = X.initialConf w a.program h → X.execOk axes w h e →
      ∃ T : ℕ, (T : ℕ∞) ≤ firstGoodWake e + t ∧ SimultaneousStopAt e T

section stop
variable {X : Parts} {axes : GraphAgentAxes} {a : GraphAgentAlgorithm} {w : GraphAgentInstance}

theorem simultaneousStopWithin_top :
    SimultaneousStopWithin X axes a w ⊤ ↔ SimultaneousStop X axes a w :=
  ⟨fun H h e h1 h2 h3 => let ⟨T, _, hT⟩ := H h e h1 h2 h3; ⟨T, hT⟩,
    fun H h e h1 h2 h3 => let ⟨T, hT⟩ := H h e h1 h2 h3; ⟨T, by simp, hT⟩⟩

theorem SimultaneousStopWithin.mono {s t : ℕ∞} (hst : s ≤ t)
    (H : SimultaneousStopWithin X axes a w s) : SimultaneousStopWithin X axes a w t :=
  fun h e h1 h2 h3 => let ⟨T, hle, hT⟩ := H h e h1 h2 h3
    ⟨T, hle.trans (add_le_add le_rfl hst), hT⟩

/-- The round of a common stop is unique. -/
theorem SimultaneousStopAt.unique {e : GraphAgentExecution a w} {S T : ℕ}
    (hne : (goodTeamOf (p := a.program) (w := w)).Nonempty)
    (hS : SimultaneousStopAt e S) (hT : SimultaneousStopAt e T) : S = T := by
  obtain ⟨i, hi⟩ := hne
  rcases lt_trichotomy S T with h | h | h
  · have h1 := hT.2.2 S h i hi (hS.2.1 i hi).1
    rw [(hS.2.1 i hi).2] at h1
    cases h1
  · exact h
  · have h1 := hS.2.2 T h i hi (hT.2.1 i hi).1
    rw [(hT.2.1 i hi).2] at h1
    cases h1

/-- A bound on the common stop bounds the time of the model. -/
theorem timeBoundW_of_stop
    (hX : ∀ (e : GraphAgentExecution a w) (T : ℕ), SimultaneousStopAt e T → X.holdsAt e T)
    {t : ℕ} (H : SimultaneousStopWithin X axes a w t) (h : a.program.agents = w.team) :
    X.TimeBoundW axes a w h t := by
  intro e h1 h2 h3
  obtain ⟨T, hle, hT⟩ := H h e h1 h2 h3
  exact ⟨T, by exact_mod_cast hle, hX e T hT⟩

end stop

/-- The common stop within `t` rounds, over the runs of `FwUW`. -/
def stopFwUW (f : ℕ) (u : { u : GraphUniformProgram // parts_weakU.uniformAdmissible u })
    (w : GraphAgentInstance) (t : ℕ∞) : Prop :=
  SimultaneousStopWithin parts_weakU (axes_weakU f) (u.1.runAlgorithm w.team) w t

/-- The common stop within `t` rounds, over the runs of `FsUW`. -/
def stopFsUW (f : ℕ) (u : { u : GraphUniformProgram // parts_strongU.uniformAdmissible u })
    (w : GraphAgentInstance) (t : ℕ∞) : Prop :=
  SimultaneousStopWithin parts_strongU (axes_strongU f) (u.1.runAlgorithm w.team) w t

/-- The common stop within `t` rounds, over the runs of `FwKW` (the agents are told `w.2`). -/
def stopFwKW (f : ℕ)
    (u : BoundedFamily (composeUW (axes_weakK f) familyGoal parts_weakK))
    (w : GraphAgentInstance × ℕ) (t : ℕ∞) : Prop :=
  let v : { u : GraphUniformProgram // parts_weakK.uniformAdmissible u } := u.1 w.2
  SimultaneousStopWithin parts_weakK (axes_weakK f) (v.1.runAlgorithm w.1.team) w.1 t

/-- The common stop within `t` rounds, over the runs of `FsKW` (the agents are told `w.2`). -/
def stopFsKW (f : ℕ)
    (u : BoundedFamily (composeUW (axes_strongK f) familyGoal parts_strongK))
    (w : GraphAgentInstance × ℕ) (t : ℕ∞) : Prop :=
  let v : { u : GraphUniformProgram // parts_strongK.uniformAdmissible u } := u.1 w.2
  SimultaneousStopWithin parts_strongK (axes_strongK f) (v.1.runAlgorithm w.1.team) w.1 t

/-- **The strict claim**: as `GoodClaimOn`, and on every instance `w` of the class the algorithm also
has the property `S f alg w (T f w)`, the common stop within `T f w` rounds (`⊤`: no bound). -/
def StrictClaimOn (F : FaultFamily) (S : ∀ f, (F.model f).Algo → (F.model f).World → ℕ∞ → Prop)
    (k : ℕ → ℕ) (T : ∀ f, (F.model f).World → ℕ∞) : Prop :=
  ∀ f, 1 ≤ f → ∃ alg : (F.model f).Algo,
    (∃ w, (F.model f).admits alg w ∧ F.AtLeastClass f (k f) w) ∧
      ∀ w, (F.model f).admits alg w → F.AtLeastClass f (k f) w →
        (F.model f).Solves alg w ∧ S f alg w (T f w)

/-- [Dieudonne2014Mischief], Theorem 3.6 (p. 1:10), simultaneous stop, no time. Proved in `FaultBudget/WeakKnown.lean`. -/
def dieudonne36Strict : Prop := StrictClaimOn FwKW stopFwKW (fun _ => 1) fun _ _ => ⊤

/-- [Dieudonne2014Mischief], Theorem 3.10 (p. 1:14), simultaneous stop, no time. Proved in `FaultBudget/WeakUnknown.lean`. -/
def dieudonne310Strict : Prop := StrictClaimOn FwUW stopFwUW (fun f => f + 2) fun _ _ => ⊤

/-- [Dieudonne2014Mischief], Theorem 4.5 (p. 1:24), simultaneous stop. Proved in `FaultBudget/StrongKnown.lean`. -/
def dieudonne45Strict : Prop := StrictClaimOn FsKW stopFsKW (fun f => 2 * f + 1) fun _ _ => ⊤

/-- [Dieudonne2014Mischief], Theorem 4.6 (p. 1:25), simultaneous stop. Proved in `FaultBudget/StrongUnknown.lean`. -/
def dieudonne46Strict : Prop := StrictClaimOn FsUW stopFsUW (fun f => 4 * f + 2) fun _ _ => ⊤

/-- [Bouchard2016Byzantine], Theorem 3.3 (p. 5), simultaneous stop. Proved in `FaultBudget/StrongKnown.lean`. -/
def bouchard33Strict : Prop := StrictClaimOn FsKW stopFsKW (fun f => f + 1) fun _ _ => ⊤

/-- [Bouchard2016Byzantine], Theorem 4.3 (p. 18), simultaneous stop. Proved in `FaultBudget/StrongUnknown.lean`. -/
def bouchard43Strict : Prop := StrictClaimOn FsUW stopFsUW (fun f => f + 2) fun _ _ => ⊤

/-- [Dieudonne2014Mischief], Theorem 3.6 (p. 1:10): the good agents stop together at most
`4 n^4 P(n, length of λ)` rounds after the first wake-up of a good agent. Proved in `FaultBudget/WeakKnown.lean`. -/
def dieudonne36StrictTime : Prop := ∃ P, PolyBounded P ∧
  StrictClaimOn FwKW stopFwKW (fun _ => 1)
    fun _ (w : GraphAgentInstance × ℕ) => ((time36 P w.1 : ℕ) : ℕ∞)

/-- [Dieudonne2014Mischief], Theorem 3.10 (p. 1:14): the good agents stop together after a number of
rounds polynomial in `n` and the length of `λ`, counted from the first wake-up of a good agent.
Proved in `FaultBudget/WeakUnknown.lean`. -/
def dieudonne310StrictTime : Prop := ∃ c d,
  StrictClaimOn FwUW stopFwUW (fun f => f + 2)
    fun _ (w : GraphAgentInstance) => ((time310 c d w : ℕ) : ℕ∞)

/-! ## Strict implies plain -/

section strict
variable {F : FaultFamily} {S : ∀ f, (F.model f).Algo → (F.model f).World → ℕ∞ → Prop}
  {k : ℕ → ℕ}

theorem StrictClaimOn.goodClaimOn {T : ∀ f, (F.model f).World → ℕ∞}
    (h : StrictClaimOn F S k T) : GoodClaimOn F k := fun f hf => by
  obtain ⟨alg, ⟨w, hw, hc⟩, hs⟩ := h f hf
  exact ⟨alg, 0, ⟨w, (Covers_finite _ _ _ _).2 hw, hc⟩, trivial, trivial, trivial,
    fun w hw => (hs w hw.1.1 hw.2).1⟩

/-- Dropping the time bound. -/
theorem StrictClaimOn.untimed {T : ∀ f, (F.model f).World → ℕ∞}
    (hS : ∀ f alg w t, S f alg w t → S f alg w ⊤) (h : StrictClaimOn F S k T) :
    StrictClaimOn F S k fun _ _ => ⊤ := fun f hf => by
  obtain ⟨alg, hin, hs⟩ := h f hf
  exact ⟨alg, hin, fun w hw hc => ⟨(hs w hw hc).1, hS f alg w _ (hs w hw hc).2⟩⟩

/-- The bound on the common stop gives the time bound of the model. -/
theorem StrictClaimOn.timed {T : ∀ f, (F.model f).World → ℕ}
    (hS : ∀ f alg w (t : ℕ), (F.model f).Solves alg w → S f alg w t →
      (F.model f).time alg w ≤ t ∧ (F.model f).timeBounded alg w)
    (h : StrictClaimOn F S k fun f w => ((T f w : ℕ) : ℕ∞)) : GoodClaimTimeOn F k T :=
  fun f hf => by
  obtain ⟨alg, ⟨w, hw, hc⟩, hs⟩ := h f hf
  have key := fun w (hw : Covers (F.model f) .finite 0 alg w ∧ F.AtLeastClass f (k f) w) =>
    hS f alg w (T f w) (hs w hw.1.1 hw.2).1 (hs w hw.1.1 hw.2).2
  exact ⟨alg, 0, ⟨w, (Covers_finite _ _ _ _).2 hw, hc⟩, trivial, trivial,
    ⟨fun w hw => (key w hw).1, fun w hw => (key w hw).2⟩, fun w hw => (hs w hw.1.1 hw.2).1⟩

end strict

theorem dieudonne36_of_strict (h : dieudonne36Strict) : dieudonne36 := h.goodClaimOn
theorem dieudonne310_of_strict (h : dieudonne310Strict) : dieudonne310 := h.goodClaimOn
theorem dieudonne45_of_strict (h : dieudonne45Strict) : dieudonne45 := h.goodClaimOn
theorem dieudonne46_of_strict (h : dieudonne46Strict) : dieudonne46 := h.goodClaimOn
theorem bouchard33_of_strict (h : bouchard33Strict) : bouchard33 := h.goodClaimOn
theorem bouchard43_of_strict (h : bouchard43Strict) : bouchard43 := h.goodClaimOn

theorem dieudonne36Strict_of_time (h : dieudonne36StrictTime) : dieudonne36Strict :=
  let ⟨_, _, h⟩ := h
  h.untimed fun _ _ _ _ hs => SimultaneousStopWithin.mono le_top hs

theorem dieudonne310Strict_of_time (h : dieudonne310StrictTime) : dieudonne310Strict :=
  let ⟨_, _, h⟩ := h
  h.untimed fun _ _ _ _ hs => SimultaneousStopWithin.mono le_top hs

/-- The common stop in round `T` gives the goal of the weakly Byzantine parts in round `T`. -/
theorem holdsAt_weakU {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) (T : ℕ) (h : SimultaneousStopAt e T) :
    parts_weakU.holdsAt e T :=
  let ⟨⟨v, hv⟩, hd, _⟩ := h
  ⟨v, hv, fun i hi => (hd i hi).2⟩

theorem dieudonne310Time_of_strict (h : dieudonne310StrictTime) : dieudonne310Time := by
  obtain ⟨c, d, h⟩ := h
  refine ⟨c, d, h.timed fun f alg w t hsol hst => ?_⟩
  have hag := hsol.1
  have hb := timeBoundW_of_stop (axes := axes_weakU f) holdsAt_weakU hst hag
  exact ⟨leastTime_le hag t hb, hag, t, hb⟩

theorem dieudonne36Time_of_strict (h : dieudonne36StrictTime) : dieudonne36Time := by
  obtain ⟨P, hP, h⟩ := h
  refine ⟨P, hP, h.timed fun f alg w t hsol hst => ?_⟩
  have hag := hsol.1
  have hb := timeBoundW_of_stop (X := parts_weakK) (axes := axes_weakK f) holdsAt_weakU hst hag
  exact ⟨leastTime_le hag t hb, hag, t, hb⟩

/-! ## The classes are inhabited, for every budget and every algorithm -/

/-- Every algorithm of the family admits an instance with at least `k` good agents, for every budget
`f` and every `k ≥ 1`. -/
def CoversEvery (F : FaultFamily) : Prop :=
  ∀ f k, 1 ≤ k → ∀ alg : (F.model f).Algo, ∃ w, (F.model f).admits alg w ∧ F.AtLeastClass f k w

theorem coversEvery_FsUW : CoversEvery FsUW := fun f k hk _ =>
  ⟨ringDisp k hk, ⟨(Nat.max_eq_right hk).symm, ringDisp_ok_strong f k hk⟩,
    le_rfl, Nat.le_add_right _ _, trivial⟩

theorem coversEvery_FsKW : CoversEvery FsKW := fun f k hk _ =>
  ⟨(ringDisp k hk, k + 3), ⟨le_rfl, (Nat.max_eq_right hk).symm, ringDisp_ok_strong f k hk⟩,
    le_rfl, Nat.le_add_right _ _, rfl⟩

theorem coversEvery_FwUW : CoversEvery FwUW := fun f k hk _ =>
  ⟨ringDisp k hk, ⟨(Nat.max_eq_right hk).symm, ringDisp_ok_weak f k hk⟩,
    le_rfl, Nat.le_add_right _ _, trivial⟩

theorem coversEvery_FwKW : CoversEvery FwKW := fun f k hk _ =>
  ⟨(ringDisp k hk, k + 3), ⟨le_rfl, (Nat.max_eq_right hk).symm, ringDisp_ok_weak f k hk⟩,
    le_rfl, Nat.le_add_right _ _, rfl⟩

/-! ## The assumptions are those of the variants -/

theorem FwUW_assumptions (f : ℕ) :
    (FwUW.model f).assumptions = Claims.gathering_graphs.assumptions_weak_byzantine := rfl
theorem FwKW_assumptions (f : ℕ) :
    (FwKW.model f).assumptions = Claims.gathering_graphs.assumptions_weak_byzantine := rfl
theorem FsUW_assumptions (f : ℕ) :
    (FsUW.model f).assumptions = Claims.gathering_graphs.assumptions_byzantine := rfl
theorem FsKW_assumptions (f : ℕ) :
    (FsKW.model f).assumptions = Claims.gathering_graphs.assumptions_byzantine := rfl

/-! ## Fewer good agents is the stronger claim: Bouchard implies Dieudonné -/

/-- A claim for at least `k f` good agents is a claim for at least `k' f ≥ k f` of them. The class of
the conclusion is smaller, so it needs its own instance (`CoversEvery`). -/
theorem GoodClaimOn.mono {F : FaultFamily} {k k' : ℕ → ℕ} (hF : CoversEvery F)
    (hk : ∀ f, 1 ≤ f → k f ≤ k' f ∧ 1 ≤ k' f) (h : GoodClaimOn F k) : GoodClaimOn F k' :=
  fun f hf => by
  obtain ⟨alg, C, -, -, -, -, hs⟩ := h f hf
  obtain ⟨w, hw, hc⟩ := hF f _ (hk f hf).2 alg
  exact ⟨alg, C, ⟨w, (Covers_finite _ _ _ _).2 hw, hc⟩, trivial, trivial, trivial,
    fun w hw => hs w ⟨hw.1, (hk f hf).1.trans hw.2.1, hw.2.2⟩⟩

theorem StrictClaimOn.mono {F : FaultFamily}
    {S : ∀ f, (F.model f).Algo → (F.model f).World → ℕ∞ → Prop} {k k' : ℕ → ℕ}
    {T : ∀ f, (F.model f).World → ℕ∞} (hF : CoversEvery F)
    (hk : ∀ f, 1 ≤ f → k f ≤ k' f ∧ 1 ≤ k' f) (h : StrictClaimOn F S k T) :
    StrictClaimOn F S k' T := fun f hf => by
  obtain ⟨alg, -, hs⟩ := h f hf
  exact ⟨alg, hF f _ (hk f hf).2 alg,
    fun w hw hc => hs w hw ⟨(hk f hf).1.trans hc.1, hc.2⟩⟩

theorem dieudonne45_of_bouchard33 (h : bouchard33) : dieudonne45 :=
  GoodClaimOn.mono coversEvery_FsKW (fun f _ => by omega) h

theorem dieudonne46_of_bouchard43 (h : bouchard43) : dieudonne46 :=
  GoodClaimOn.mono coversEvery_FsUW (fun f _ => by omega) h

theorem dieudonne45Strict_of_bouchard33Strict (h : bouchard33Strict) : dieudonne45Strict :=
  StrictClaimOn.mono coversEvery_FsKW (fun f _ => by omega) h

theorem dieudonne46Strict_of_bouchard43Strict (h : bouchard43Strict) : dieudonne46Strict :=
  StrictClaimOn.mono coversEvery_FsUW (fun f _ => by omega) h

/-! ## Strongly Byzantine agents are the harder case -/

/-- A run with weakly Byzantine agents is a run with strongly Byzantine agents. -/
theorem execOk_strong_of_weak (f : ℕ) {w : GraphAgentInstance} {p : GraphAgentProgram}
    (h : p.agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
    (hw : parts_weakU.execOk (axes_weakU f) w h e) :
    parts_strongU.execOk (axes_strongU f) w h e := by
  obtain ⟨⟨F, h1, h2, -, h4, h5⟩, hg⟩ := hw
  exact ⟨⟨F, h1, h2, h4, h5⟩, hg⟩

theorem usedRegsW_weak_subset (f : ℕ) (w : GraphAgentInstance) (p : GraphAgentProgram) :
    parts_weakU.usedRegsW (axes_weakU f) w p ⊆ parts_strongU.usedRegsW (axes_strongU f) w p := by
  rintro r ⟨h, e, t, i, hw, h0, hok, hf, hm, hr⟩
  exact ⟨h, e, t, i, hw, h0, execOk_strong_of_weak f h e hok, hf, hm, hr⟩

theorem solves_weak_of_strong (f : ℕ) (u : (model_strongUW f).Algo) (w : GraphAgentInstance)
    (hs : (model_strongUW f).Solves u w) : (model_weakUW f).Solves u w := by
  obtain ⟨ha, ⟨h1, h2⟩, h3, h4, h5⟩ := hs
  exact ⟨ha, ⟨h1, h2.mono (Set.image_mono (usedRegsW_weak_subset f w _))⟩, h3, h4,
    fun h e hw h0 hok => h5 h e hw h0 (execOk_strong_of_weak f h e hok)⟩

theorem admits_weak_iff_strong (f : ℕ) (u : (model_strongUW f).Algo) (w : GraphAgentInstance) :
    (model_weakUW f).admits u w ↔ (model_strongUW f).admits u w := by
  constructor
  · rintro ⟨h, a1, a2, a3, ⟨b1, b2, b3⟩, a5⟩
    exact ⟨h, a1, a2, a3, ⟨b1, b2, fun h => by cases h⟩, a5⟩
  · rintro ⟨h, a1, a2, a3, ⟨b1, b2, b3⟩, a5⟩
    exact ⟨h, a1, a2, a3, ⟨b1, b2, fun h => by cases h⟩, a5⟩

/-- **A claim against strongly Byzantine agents holds against weakly Byzantine ones** (`n`
unknown, the same number of good agents, the same algorithm). -/
theorem weak_of_strong {k : ℕ → ℕ} (h : GoodClaimOn FsUW k) : GoodClaimOn FwUW k := fun f hf => by
  obtain ⟨alg, C, ⟨w, hw, hc⟩, -, -, -, hs⟩ := h f hf
  exact ⟨alg, C, ⟨w, ⟨(admits_weak_iff_strong f alg w).2 hw.1, trivial⟩, hc⟩,
    trivial, trivial, trivial, fun w hw => solves_weak_of_strong f alg w
      (hs w ⟨⟨(admits_weak_iff_strong f alg w).1 hw.1.1, trivial⟩, hw.2⟩)⟩

/-- `weak_of_strong` for the strict claims, with any bound on the common stop. -/
theorem strict_weak_of_strong {k : ℕ → ℕ} {T : ℕ → GraphAgentInstance → ℕ∞}
    (h : StrictClaimOn FsUW stopFsUW k T) : StrictClaimOn FwUW stopFwUW k T := fun f hf => by
  obtain ⟨alg, ⟨w, hw, hc⟩, hs⟩ := h f hf
  refine ⟨alg, ⟨w, (admits_weak_iff_strong f alg w).2 hw, hc⟩, fun w hw hc => ?_⟩
  obtain ⟨h1, h2⟩ := hs w ((admits_weak_iff_strong f alg w).1 hw) hc
  exact ⟨solves_weak_of_strong f alg w h1,
    fun h e hw h0 hok => h2 h e hw h0 (execOk_strong_of_weak f h e hok)⟩

/-- Theorem 4.3 of [Bouchard2016Byzantine] gives Theorem 3.10 of [Dieudonne2014Mischief] without its
time bound. -/
theorem dieudonne310_of_bouchard43 (h : bouchard43) : dieudonne310 := weak_of_strong h

theorem dieudonne310Strict_of_bouchard43Strict (h : bouchard43Strict) : dieudonne310Strict :=
  strict_weak_of_strong h

/-! ## Sanity: a program that solves an instance with one good agent and fails with two -/

/-- The program that stays on its node and declares in every round. -/
def declareProgram : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, ()⟩
  compute := fun _ s v => (s, v.own, .stay)
  output := fun _ => ⟨fun _ _ => ⟨none, none, some true, none⟩⟩

/-- `declareProgram` as an algorithm of the families with `n` unknown. -/
def declareU (X : Parts) : { u : GraphUniformProgram // X.uniformAdmissible u } :=
  ⟨declareProgram, fun _ _ _ _ => rfl⟩

/-- An agent that follows `declareProgram` never moves. -/
theorem declare_position {w : GraphAgentInstance} {k : ℕ}
    (e : GraphAgentExecution (declareProgram.runAlgorithm k) w)
    (i : Fin (declareProgram.runAlgorithm k).program.agents) (hf : ∀ t, e.FollowsStep t i)
    (t : ℕ) : agentPosition e t i = agentPosition e 0 i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← ih]
    by_cases hi : i ∈ e.sched t
    · have hstep : e.conf (t + 1) i = _ := hf t
      unfold agentPosition
      rw [hstep]
      exact (Common.step_active_position _ _ _ _ _ hi).trans rfl
    · unfold agentPosition
      rw [Common.RelaxedExecution.inactive_unchanged (hf t) hi]

/-- In the runs of the parts every good agent follows the program. -/
def GoodFollow (X : Parts) (axes : GraphAgentAxes) : Prop :=
  ∀ (w : GraphAgentInstance) (p : GraphAgentProgram) (h : p.agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)),
    X.execOk axes w h e → ∀ i ∈ goodTeamOf (p := p) (w := w), ∀ t, e.FollowsStep t i

theorem goodFollow_strong (f : ℕ) : GoodFollow parts_strongU (axes_strongU f) := by
  rintro w p h e ⟨⟨F, -, hF, hg, -⟩, -⟩ i hi t
  exact hF t i fun hiF => hg i hiF hi

theorem goodFollow_weak (f : ℕ) : GoodFollow parts_weakU (axes_weakU f) :=
  fun w p h e hok => goodFollow_strong f w p h e (execOk_strong_of_weak f h e hok)

/-- **One good agent**: in every wake run `declareProgram` stops in the round of the wake-up. -/
theorem declare_stops {X : Parts} {axes : GraphAgentAxes} (hX : GoodFollow X axes)
    (w : GraphAgentInstance) (hg : w.goodCount = 1) :
    SimultaneousStopWithin X axes (declareProgram.runAlgorithm w.team) w 0 := by
  classical
  intro h e hw _ hok
  obtain ⟨-, -, hgw⟩ := hw
  have hfg : firstGoodWake e = Nat.find hgw := by
    unfold firstGoodWake
    rw [dite_eq_left hgw]
  have hone : ∀ i ∈ goodTeamOf (p := (declareProgram.runAlgorithm w.team).program) (w := w),
      ∀ j ∈ goodTeamOf (p := (declareProgram.runAlgorithm w.team).program) (w := w), i = j := by
    intro i hi j hj
    have h1 : i.val < w.goodCount := (Finset.mem_filter.mp hi).2
    have h2 : j.val < w.goodCount := (Finset.mem_filter.mp hj).2
    exact Fin.ext (by omega)
  obtain ⟨j, hj, hjs⟩ := Nat.find_spec hgw
  refine ⟨Nat.find hgw, by rw [hfg, add_zero], ⟨agentPosition e 0 j, ?_⟩, ?_, ?_⟩
  · intro t _ i hi
    rw [hone i hi j hj]
    exact declare_position e j (hX w _ h e hok j hj) t
  · intro i hi
    rw [hone i hi j hj]
    exact ⟨hjs, rfl⟩
  · intro t ht i hi his
    exact (Nat.find_min hgw ht ⟨i, hi, his⟩).elim

/-- The task over wake runs, for a program without a register that stops together. -/
theorem declare_task {X : Parts} {axes : GraphAgentAxes} (hX : GoodFollow X axes)
    (h1 : ¬ X.goal.isExploration) (h2 : ¬ X.goal.isRendezvous) (w : GraphAgentInstance)
    (hg : w.goodCount = 1) (read : GraphAgentExecution (declareProgram.runAlgorithm w.team) w → Prop)
    (hread : ∀ e T, SimultaneousStopAt e T → read e) :
    X.graphTaskW axes (declareProgram.runAlgorithm w.team) w read := by
  refine ⟨Nat.max_eq_right w.hteam, ⟨
      runProgram_silent declareProgram (fun _ _ _ _ => rfl) w.team, 0, ?_⟩,
    fun h => (h1 h).elim, fun h => (h2 h).elim, fun h e hw h0 hok => ?_⟩
  · rintro _ ⟨r, -, rfl⟩
    exact ((declareProgram.runProgram w.team).regBits_of_not_usesReg rfl r).le
  · obtain ⟨T, -, hT⟩ := declare_stops hX w hg h e hw h0 hok
    exact hread e T hT

/-- **A solver**, weakly Byzantine agents, `n` known, any budget: `declareProgram` on the ring of four
nodes with one good agent, an instance of the class of `dieudonne36`. -/
theorem declare_solves_weak (f : ℕ) :
    FwKW.AtLeastClass f 1 (ringDisp 1 le_rfl, 4) ∧
      (FwKW.model f).admits (BoundedFamily.constant _ (declareU parts_weakK))
        (ringDisp 1 le_rfl, 4) ∧
      (FwKW.model f).Solves (BoundedFamily.constant _ (declareU parts_weakK))
        (ringDisp 1 le_rfl, 4) :=
  ⟨⟨le_rfl, Nat.le_add_right _ _, rfl⟩, ⟨le_rfl, rfl, ringDisp_ok_weak f 1 le_rfl⟩,
    declare_task (X := parts_weakK) (axes := axes_weakK f) (goodFollow_weak f)
      (fun h => by cases h) (fun h => by cases h) (ringDisp 1 le_rfl) rfl _
      fun _ T ⟨⟨v, hv⟩, hd, _⟩ => ⟨T, v, hv, fun i hi => (hd i hi).2⟩⟩

/-- **A solver**, strongly Byzantine agents, `n` known, any budget. -/
theorem declare_solves_strong (f : ℕ) :
    (FsKW.model f).admits (BoundedFamily.constant _ (declareU parts_strongK))
        (ringDisp 1 le_rfl, 4) ∧
      (FsKW.model f).Solves (BoundedFamily.constant _ (declareU parts_strongK))
        (ringDisp 1 le_rfl, 4) :=
  ⟨⟨le_rfl, rfl, ringDisp_ok_strong f 1 le_rfl⟩,
    declare_task (X := parts_strongK) (axes := axes_strongK f) (goodFollow_strong f)
      (fun h => by cases h) (fun h => by cases h) (ringDisp 1 le_rfl) rfl _
      fun _ T ⟨⟨v, hv⟩, hd, _⟩ => ⟨T, v, hv, fun i hi => (hd i hi).2⟩⟩

/-- The solver also stops strictly, `0` rounds after the wake-up of the good agent. -/
theorem declare_stops_weak (f : ℕ) :
    stopFwKW f (BoundedFamily.constant _ (declareU parts_weakK)) (ringDisp 1 le_rfl, 4) 0 :=
  declare_stops (X := parts_weakK) (axes := axes_weakK f) (goodFollow_weak f) _ rfl

theorem declare_stops_strong (f : ℕ) :
    stopFsKW f (BoundedFamily.constant _ (declareU parts_strongK)) (ringDisp 1 le_rfl, 4) 0 :=
  declare_stops (X := parts_strongK) (axes := axes_strongK f) (goodFollow_strong f) _ rfl

/-- The synchronous run of `declareProgram`: all agents awake from round `0`, nobody moves. -/
noncomputable def declareRun (X : Parts) (w : GraphAgentInstance)
    (h : (declareProgram.runAlgorithm w.team).program.agents = w.team) :
    GraphAgentExecution (declareProgram.runAlgorithm w.team) w where
  conf := fun _ => X.initialConf w _ h
  sched := fun _ => Set.univ
  adv := fun _ => ⟨fun _ => 0, ()⟩

theorem declareRun_follows (X : Parts) (w : GraphAgentInstance)
    (h : (declareProgram.runAlgorithm w.team).program.agents = w.team) (t : ℕ)
    (i : Fin (declareProgram.runAlgorithm w.team).program.agents) :
    (declareRun X w h).FollowsStep t i := by
  have hi : i ∈ (Set.univ : Set (Fin (declareProgram.runAlgorithm w.team).program.agents)) :=
    Set.mem_univ i
  refine Eq.symm (Prod.ext (Prod.ext ?_ ?_) ?_)
  · exact (Common.step_active_position _ _ _ _ _ hi).trans rfl
  · exact (Common.step_active_light _ _ _ _ _ hi).trans rfl
  · exact (Common.step_active _ _ _ _ _ hi).trans rfl

/-- **Two good agents or more**: on the ring with `k ≥ 2` agents, all good, `declareProgram` has an
admitted run, without Byzantine agents, in which the good agents are never on one node. -/
theorem declare_fails_weak (f k : ℕ) (hk : 2 ≤ k) :
    ¬ (FwKW.model f).Solves (BoundedFamily.constant _ (declareU parts_weakK))
      (ringDisp k (by omega), k + 3) := by
  intro hs
  have h : (declareProgram.runAlgorithm (ringDisp k (by omega)).team).program.agents =
      (ringDisp k (by omega)).team := hs.1
  have hall := hs.2.2.2.2 h (declareRun parts_weakK _ h)
    (wakeRun_of_FSync _ (fun _ => rfl) (show 1 ≤ k by omega)).1 rfl
    ⟨walkingWeakByzantine_execOk_empty _ _ h _ (declareRun_follows _ _ h) (fun _ _ => rfl),
      fun _ _ _ => rfl, fun _ => rfl, fun h => by cases h⟩
  obtain ⟨T, v, hv, -⟩ := hall
  have hk' : k ≤ max 1 k := Nat.le_max_right 1 k
  have h0 := hv T le_rfl ⟨0, by show 0 < max 1 k; omega⟩
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, show 0 < k by omega⟩)
  have h1 := hv T le_rfl ⟨1, by show 1 < max 1 k; omega⟩
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, show 1 < k by omega⟩)
  have h01 : (0 : ℕ) = 1 := congrArg Fin.val (h0.trans h1.symm)
  omega

/-- The same failure in the strongly Byzantine family. -/
theorem declare_fails_strong (f k : ℕ) (hk : 2 ≤ k) :
    ¬ (FsKW.model f).Solves (BoundedFamily.constant _ (declareU parts_strongK))
      (ringDisp k (by omega), k + 3) := by
  intro hs
  have h : (declareProgram.runAlgorithm (ringDisp k (by omega)).team).program.agents =
      (ringDisp k (by omega)).team := hs.1
  have hall := hs.2.2.2.2 h (declareRun parts_strongK _ h)
    (wakeRun_of_FSync _ (fun _ => rfl) (show 1 ≤ k by omega)).1 rfl
    ⟨walkingStrongByzantine_execOk_empty _ _ h _ (declareRun_follows _ _ h),
      fun _ _ _ => rfl, fun _ => rfl, fun h => by cases h⟩
  obtain ⟨T, v, hv, -⟩ := hall
  have hk' : k ≤ max 1 k := Nat.le_max_right 1 k
  have h0 := hv T le_rfl ⟨0, by show 0 < max 1 k; omega⟩
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, show 0 < k by omega⟩)
  have h1 := hv T le_rfl ⟨1, by show 1 < max 1 k; omega⟩
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, show 1 < k by omega⟩)
  have h01 : (0 : ℕ) = 1 := congrArg Fin.val (h0.trans h1.symm)
  omega

/-- `declareProgram` does not witness `dieudonne36`: it fails on an admitted instance of the class,
the ring of five nodes with two good agents. -/
theorem declare_not_dieudonne36 (f : ℕ) :
    ∃ w, (FwKW.model f).admits (BoundedFamily.constant _ (declareU parts_weakK)) w ∧
      FwKW.AtLeastClass f 1 w ∧
      ¬ (FwKW.model f).Solves (BoundedFamily.constant _ (declareU parts_weakK)) w :=
  ⟨(ringDisp 2 (by omega), 5), ⟨le_rfl, rfl, ringDisp_ok_weak f 2 (by omega)⟩,
    ⟨show 1 ≤ 2 by omega, Nat.le_add_right _ _, rfl⟩, declare_fails_weak f 2 le_rfl⟩

end MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows
