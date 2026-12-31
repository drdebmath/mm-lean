module

public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.ArbitraryLabelsCore
public import MobilityMatters.Formalization.BoundedKnowledge
public import Mathlib.Data.Nat.Pairing

@[expose] public section

/-!
# Told knowledge values: `n-delta` (exact `n` and `Δ`) and `max-label` (an upper bound `λ`)

Hub task #141 (step-1 contract of 3 Dec 2026, approved with conditions on 4 Dec 2026,
`lean-hub/builds/coordinator-review/contracts-4dec/report-A.md`).

At the Lean HEAD of the contract, the knowledge meaning `Knowledge/NDelta.lean` gives the program
nothing (`knowsBound := false`, the control of `None.lean`).  This file adds, **without editing
any engine file**, the two generic model transformers the knowledge values need, and their graph
readings:

* `withTold M tell` — **an exact told value** (`n-delta`, exact `n`): the algorithm is a family
  `v ↦ A_v` with a fixed team (`BoundedFamily`), and on the instance `w` the program `A_(tell w)`
  runs.  The value is the *true* one, so the world is not extended.  Optional arguments override
  the degree measure (`deg`) and the known bound (`known`), so that a row stated on the model
  reads the true `Δ` and the told `n`.
* `withToldBound M lo hi` — **a told upper bound** (`max-label`): the adversary chooses the told
  value `N` in `[lo w, hi w]`, so the world is `M.World × ℕ`.
* Graph readings: `trueDelta` (the true maximum degree; the shared definition, to be imported by
  #140 and #366), `maxLabel` (an `abbrev` of `GraphAgentsArbitraryLabels.labelSpace`),
  `nDeltaCode w = Nat.pair n Δ`, and the two packaged models `withNDelta`, `withMaxLabel`.

Both transformers forward **every** field of `Model` explicitly (no Framework default is used),
each with a `@[simp]` `rfl` lemma, and keep `assumptions := M.assumptions`: the told value is not
an assumption of the variant (#122 fixed-value table).  No survey row is restated here; the
generator step (2b) is the coordinator's.
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.MaxLabel

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose

/-! ## An exact told value -/

/-- **The model where the program is told the exact value `tell w`** of the instance `w`.

The algorithm is a family `v ↦ A_v` with one team for all `v` (`BoundedFamily`, as in
`withBoundFixed`); on `w` the program `A_(tell w)` runs, and every measure is read on it.  The
told value is the true one, so the world is that of `M`.  `deg` replaces the degree measure (the
`n-delta` reading sets it to the true maximum degree), `known` the known bound (set to the told
`n`); both default to those of `M`.  Every other field is forwarded. -/
def withTold (M : Model) (tell : M.World → ℕ) (deg : M.World → ℕ := M.degree)
    (known : M.World → ℕ := M.knownBound) : Model where
  assumptions := M.assumptions
  World := M.World
  Algo := BoundedFamily M
  goal f w := M.goal (f.1 (tell w)) w
  Solves f w := M.Solves (f.1 (tell w)) w
  team w := M.team w
  size w := M.size w
  edges w := M.edges w
  degree w := deg w
  agents f := M.agents (f.1 0)
  colours f := M.colours (f.1 0)
  bits f w := M.bits (f.1 (tell w)) w
  time f w := M.time (f.1 (tell w)) w
  cost f w := M.cost (f.1 (tell w)) w
  admits f w := M.admits (f.1 (tell w)) w
  timeBounded f w := M.timeBounded (f.1 (tell w)) w
  teamAt f w := M.teamAt (f.1 (tell w)) w
  coloursAt f w := M.coloursAt (f.1 (tell w)) w
  diameter w := M.diameter w
  minLabel w := M.minLabel w
  labelSpace w := M.labelSpace w
  startDistance w := M.startDistance w
  knownBound w := known w
  realParam p w := M.realParam p w
  moves f w := M.moves (f.1 (tell w)) w
  movesBounded f w := M.movesBounded (f.1 (tell w)) w

section withTold

variable (M : Model) (tell deg known : M.World → ℕ)

@[simp] theorem withTold_assumptions :
    (withTold M tell deg known).assumptions = M.assumptions := rfl
@[simp] theorem withTold_goal (f : BoundedFamily M) (w : M.World) :
    (withTold M tell deg known).goal f w = M.goal (f.1 (tell w)) w := rfl
@[simp] theorem withTold_solves (f : BoundedFamily M) (w : M.World) :
    (withTold M tell deg known).Solves f w ↔ M.Solves (f.1 (tell w)) w := Iff.rfl
@[simp] theorem withTold_team (w : M.World) :
    (withTold M tell deg known).team w = M.team w := rfl
@[simp] theorem withTold_size (w : M.World) :
    (withTold M tell deg known).size w = M.size w := rfl
@[simp] theorem withTold_edges (w : M.World) :
    (withTold M tell deg known).edges w = M.edges w := rfl
@[simp] theorem withTold_degree (w : M.World) :
    (withTold M tell deg known).degree w = deg w := rfl
@[simp] theorem withTold_agents (f : BoundedFamily M) :
    (withTold M tell deg known).agents f = M.agents (f.1 0) := rfl
/-- The team of the family is the team of each of its members. -/
theorem withTold_agents_at (f : BoundedFamily M) (v : ℕ) :
    (withTold M tell deg known).agents f = M.agents (f.1 v) := (f.2 v).symm
@[simp] theorem withTold_colours (f : BoundedFamily M) :
    (withTold M tell deg known).colours f = M.colours (f.1 0) := rfl
@[simp] theorem withTold_bits (f : BoundedFamily M) (w : M.World) :
    (withTold M tell deg known).bits f w = M.bits (f.1 (tell w)) w := rfl
@[simp] theorem withTold_time (f : BoundedFamily M) (w : M.World) :
    (withTold M tell deg known).time f w = M.time (f.1 (tell w)) w := rfl
@[simp] theorem withTold_cost (f : BoundedFamily M) (w : M.World) :
    (withTold M tell deg known).cost f w = M.cost (f.1 (tell w)) w := rfl
@[simp] theorem withTold_admits (f : BoundedFamily M) (w : M.World) :
    (withTold M tell deg known).admits f w ↔ M.admits (f.1 (tell w)) w := Iff.rfl
@[simp] theorem withTold_timeBounded (f : BoundedFamily M) (w : M.World) :
    (withTold M tell deg known).timeBounded f w ↔ M.timeBounded (f.1 (tell w)) w := Iff.rfl
@[simp] theorem withTold_teamAt (f : BoundedFamily M) (w : M.World) :
    (withTold M tell deg known).teamAt f w = M.teamAt (f.1 (tell w)) w := rfl
@[simp] theorem withTold_coloursAt (f : BoundedFamily M) (w : M.World) :
    (withTold M tell deg known).coloursAt f w = M.coloursAt (f.1 (tell w)) w := rfl
@[simp] theorem withTold_diameter (w : M.World) :
    (withTold M tell deg known).diameter w = M.diameter w := rfl
@[simp] theorem withTold_minLabel (w : M.World) :
    (withTold M tell deg known).minLabel w = M.minLabel w := rfl
@[simp] theorem withTold_labelSpace (w : M.World) :
    (withTold M tell deg known).labelSpace w = M.labelSpace w := rfl
@[simp] theorem withTold_startDistance (w : M.World) :
    (withTold M tell deg known).startDistance w = M.startDistance w := rfl
@[simp] theorem withTold_knownBound (w : M.World) :
    (withTold M tell deg known).knownBound w = known w := rfl
@[simp] theorem withTold_realParam (p : RealParam) (w : M.World) :
    (withTold M tell deg known).realParam p w = M.realParam p w := rfl
@[simp] theorem withTold_moves (f : BoundedFamily M) (w : M.World) :
    (withTold M tell deg known).moves f w = M.moves (f.1 (tell w)) w := rfl
@[simp] theorem withTold_movesBounded (f : BoundedFamily M) (w : M.World) :
    (withTold M tell deg known).movesBounded f w ↔ M.movesBounded (f.1 (tell w)) w := Iff.rfl

/-- **Knowledge never hurts**: the constant family of a program solves exactly where the program
does. -/
theorem withTold_constant_solves_iff (a : M.Algo) (w : M.World) :
    (withTold M tell deg known).Solves (BoundedFamily.constant M a) w ↔ M.Solves a w := Iff.rfl

/-- The constant family is admitted exactly where the program is. -/
theorem withTold_constant_admits_iff (a : M.Algo) (w : M.World) :
    (withTold M tell deg known).admits (BoundedFamily.constant M a) w ↔ M.admits a w := Iff.rfl

/-- **Transfer of an upper result**: a program that solves every instance it admits gives a family
of the told model that does, with the same team, memory and time. -/
theorem withTold_constant_transfer (a : M.Algo) (h : ∀ w, M.admits a w → M.Solves a w) :
    ∀ w, (withTold M tell deg known).admits (BoundedFamily.constant M a) w →
      (withTold M tell deg known).Solves (BoundedFamily.constant M a) w := h

end withTold

/-! ## A told upper bound -/

/-- **The model where the program is told a value `N` with `lo w ≤ N ≤ hi w`**, chosen by the
adversary (the world is `M.World × ℕ`).  The family `N ↦ A_N` has one team; on `(w, N)` the
program `A_N` runs on `w`.

**Declared deviation (max-label, `Chand2025Trees`).**  The sources' `λ` is *any* upper bound on the
identifiers.  The graph reading `withMaxLabel` takes `lo = maxLabel` and `hi = team + labelBound`,
so the told `λ` satisfies `λ ≤ team + labelBound`: the engine's `InstanceOk` bound
(`Parts.instanceOk`, `labels i < team + labelBound`, `Compose.lean`) keeps it polynomial in the team
under `.powTeam c`.  Use it only with the `compose`/`composeT*` builders, whose `InstanceOk` carries
that bound, and **not** with `composeArbitrary`, which drops it (the interval could then be empty).
The told value is not an assumption: `assumptions := M.assumptions`.  Every field is forwarded. -/
def withToldBound (M : Model) (lo hi : M.World → ℕ) : Model where
  assumptions := M.assumptions
  World := M.World × ℕ
  Algo := BoundedFamily M
  goal f w := M.goal (f.1 w.2) w.1
  Solves f w := M.Solves (f.1 w.2) w.1
  team w := M.team w.1
  size w := M.size w.1
  edges w := M.edges w.1
  degree w := M.degree w.1
  agents f := M.agents (f.1 0)
  colours f := M.colours (f.1 0)
  bits f w := M.bits (f.1 w.2) w.1
  time f w := M.time (f.1 w.2) w.1
  cost f w := M.cost (f.1 w.2) w.1
  admits f w := lo w.1 ≤ w.2 ∧ w.2 ≤ hi w.1 ∧ M.admits (f.1 w.2) w.1
  timeBounded f w := M.timeBounded (f.1 w.2) w.1
  teamAt f w := M.teamAt (f.1 w.2) w.1
  coloursAt f w := M.coloursAt (f.1 w.2) w.1
  diameter w := M.diameter w.1
  minLabel w := M.minLabel w.1
  labelSpace w := M.labelSpace w.1
  startDistance w := M.startDistance w.1
  knownBound w := M.knownBound w.1
  realParam p w := M.realParam p w.1
  moves f w := M.moves (f.1 w.2) w.1
  movesBounded f w := M.movesBounded (f.1 w.2) w.1

section withToldBound

variable (M : Model) (lo hi : M.World → ℕ)

@[simp] theorem withToldBound_assumptions :
    (withToldBound M lo hi).assumptions = M.assumptions := rfl
@[simp] theorem withToldBound_goal (f : BoundedFamily M) (w : M.World) (N : ℕ) :
    (withToldBound M lo hi).goal f (w, N) = M.goal (f.1 N) w := rfl
@[simp] theorem withToldBound_solves (f : BoundedFamily M) (w : M.World) (N : ℕ) :
    (withToldBound M lo hi).Solves f (w, N) ↔ M.Solves (f.1 N) w := Iff.rfl
@[simp] theorem withToldBound_team (w : M.World) (N : ℕ) :
    (withToldBound M lo hi).team (w, N) = M.team w := rfl
@[simp] theorem withToldBound_size (w : M.World) (N : ℕ) :
    (withToldBound M lo hi).size (w, N) = M.size w := rfl
@[simp] theorem withToldBound_edges (w : M.World) (N : ℕ) :
    (withToldBound M lo hi).edges (w, N) = M.edges w := rfl
@[simp] theorem withToldBound_degree (w : M.World) (N : ℕ) :
    (withToldBound M lo hi).degree (w, N) = M.degree w := rfl
@[simp] theorem withToldBound_agents (f : BoundedFamily M) :
    (withToldBound M lo hi).agents f = M.agents (f.1 0) := rfl
/-- The team of the family is the team of each of its members. -/
theorem withToldBound_agents_at (f : BoundedFamily M) (N : ℕ) :
    (withToldBound M lo hi).agents f = M.agents (f.1 N) := (f.2 N).symm
@[simp] theorem withToldBound_colours (f : BoundedFamily M) :
    (withToldBound M lo hi).colours f = M.colours (f.1 0) := rfl
@[simp] theorem withToldBound_bits (f : BoundedFamily M) (w : M.World) (N : ℕ) :
    (withToldBound M lo hi).bits f (w, N) = M.bits (f.1 N) w := rfl
@[simp] theorem withToldBound_time (f : BoundedFamily M) (w : M.World) (N : ℕ) :
    (withToldBound M lo hi).time f (w, N) = M.time (f.1 N) w := rfl
@[simp] theorem withToldBound_cost (f : BoundedFamily M) (w : M.World) (N : ℕ) :
    (withToldBound M lo hi).cost f (w, N) = M.cost (f.1 N) w := rfl
@[simp] theorem withToldBound_admits (f : BoundedFamily M) (w : M.World) (N : ℕ) :
    (withToldBound M lo hi).admits f (w, N) ↔ lo w ≤ N ∧ N ≤ hi w ∧ M.admits (f.1 N) w :=
  Iff.rfl
@[simp] theorem withToldBound_timeBounded (f : BoundedFamily M) (w : M.World) (N : ℕ) :
    (withToldBound M lo hi).timeBounded f (w, N) ↔ M.timeBounded (f.1 N) w := Iff.rfl
@[simp] theorem withToldBound_teamAt (f : BoundedFamily M) (w : M.World) (N : ℕ) :
    (withToldBound M lo hi).teamAt f (w, N) = M.teamAt (f.1 N) w := rfl
@[simp] theorem withToldBound_coloursAt (f : BoundedFamily M) (w : M.World) (N : ℕ) :
    (withToldBound M lo hi).coloursAt f (w, N) = M.coloursAt (f.1 N) w := rfl
@[simp] theorem withToldBound_diameter (w : M.World) (N : ℕ) :
    (withToldBound M lo hi).diameter (w, N) = M.diameter w := rfl
@[simp] theorem withToldBound_minLabel (w : M.World) (N : ℕ) :
    (withToldBound M lo hi).minLabel (w, N) = M.minLabel w := rfl
@[simp] theorem withToldBound_labelSpace (w : M.World) (N : ℕ) :
    (withToldBound M lo hi).labelSpace (w, N) = M.labelSpace w := rfl
@[simp] theorem withToldBound_startDistance (w : M.World) (N : ℕ) :
    (withToldBound M lo hi).startDistance (w, N) = M.startDistance w := rfl
@[simp] theorem withToldBound_knownBound (w : M.World) (N : ℕ) :
    (withToldBound M lo hi).knownBound (w, N) = M.knownBound w := rfl
@[simp] theorem withToldBound_realParam (p : RealParam) (w : M.World) (N : ℕ) :
    (withToldBound M lo hi).realParam p (w, N) = M.realParam p w := rfl
@[simp] theorem withToldBound_moves (f : BoundedFamily M) (w : M.World) (N : ℕ) :
    (withToldBound M lo hi).moves f (w, N) = M.moves (f.1 N) w := rfl
@[simp] theorem withToldBound_movesBounded (f : BoundedFamily M) (w : M.World) (N : ℕ) :
    (withToldBound M lo hi).movesBounded f (w, N) ↔ M.movesBounded (f.1 N) w := Iff.rfl

/-- **Knowledge never hurts**: the constant family solves exactly where the program does. -/
theorem withToldBound_constant_solves_iff (a : M.Algo) (w : M.World) (N : ℕ) :
    (withToldBound M lo hi).Solves (BoundedFamily.constant M a) (w, N) ↔ M.Solves a w := Iff.rfl

/-- The constant family is admitted exactly on the admitted worlds with a told value in range. -/
theorem withToldBound_constant_admits_iff (a : M.Algo) (w : M.World) (N : ℕ) :
    (withToldBound M lo hi).admits (BoundedFamily.constant M a) (w, N) ↔
      lo w ≤ N ∧ N ≤ hi w ∧ M.admits a w := Iff.rfl

/-- **Transfer of an upper result** to the told-bound model. -/
theorem withToldBound_constant_transfer (a : M.Algo) (h : ∀ w, M.admits a w → M.Solves a w) :
    ∀ w, (withToldBound M lo hi).admits (BoundedFamily.constant M a) w →
      (withToldBound M lo hi).Solves (BoundedFamily.constant M a) w :=
  fun w hw => h w.1 hw.2.2

/-- **An admitted world lifts** to the told-bound model at every value of the interval. -/
theorem withToldBound_admitted_lift (f : BoundedFamily M) (w : M.World) (N : ℕ)
    (hlo : lo w ≤ N) (hhi : N ≤ hi w) (h : M.admits (f.1 N) w) :
    (withToldBound M lo hi).admits f (w, N) := ⟨hlo, hhi, h⟩

/-- When the interval is nonempty, the told value may be its lower end. -/
theorem withToldBound_nonempty (f : BoundedFamily M) (w : M.World) (hle : lo w ≤ hi w)
    (h : M.admits (f.1 (lo w)) w) :
    ∃ N, (withToldBound M lo hi).admits f (w, N) := ⟨lo w, le_rfl, hle, h⟩

end withToldBound

/-! ## Graph readings -/

/-- **The true maximum degree `Δ`** of the instance's graph (not the degree bound `D`, #129 F0).
The shared definition: #140 and #366 import it. -/
def trueDelta (w : GraphAgentInstance) : ℕ := Finset.univ.sup fun v => w.G.degree v

/-- Every node's degree is at most `Δ`. -/
theorem degree_le_trueDelta (w : GraphAgentInstance) (v : Fin w.n) :
    w.G.degree v ≤ trueDelta w :=
  Finset.le_sup (f := fun v => w.G.degree v) (Finset.mem_univ v)

/-- `Δ ≤ D`: the true maximum degree is at most the degree bound of the port graph. -/
theorem trueDelta_le_D (w : GraphAgentInstance) : trueDelta w ≤ w.D :=
  Finset.sup_le fun v _ => w.G.degree_le v

/-- **The largest label** of the instance: `GraphAgentsArbitraryLabels.labelSpace` (condition (1)
of the ruling of 4 Dec 2026: no new definition). -/
abbrev maxLabel (w : GraphAgentInstance) : ℕ := GraphAgentsArbitraryLabels.labelSpace w

theorem maxLabel_eq_labelSpace (w : GraphAgentInstance) :
    maxLabel w = GraphAgentsArbitraryLabels.labelSpace w := rfl

/-- Every label is at most the largest label. -/
theorem label_le_maxLabel (w : GraphAgentInstance) (i : Fin w.team) : w.labels i ≤ maxLabel w :=
  GraphAgentsArbitraryLabels.label_le_space w i

/-- The largest label is below `team + labelBound` when every label is. -/
theorem maxLabel_lt_team_add (w : GraphAgentInstance)
    (h : ∀ i, w.labels i < w.team + w.labelBound) : maxLabel w < w.team + w.labelBound := by
  have hpos : (⊥ : ℕ) < w.team + w.labelBound := by
    show 0 < w.team + w.labelBound
    have := w.hteam
    omega
  exact (Finset.sup_lt_iff hpos).2 fun i _ => h i

/-- The largest label is below `team + labelBound` on every well-formed instance of the parts. -/
theorem maxLabel_lt_team_add_of_instanceOk (X : Parts) (axes : GraphAgentAxes)
    (w : GraphAgentInstance) (h : Parts.instanceOk X axes w) :
    maxLabel w < w.team + w.labelBound :=
  maxLabel_lt_team_add w h.2.2.1

/-- **The told value of `n-delta`**: the pair `(n, Δ)`, coded as one number. -/
def nDeltaCode (w : GraphAgentInstance) : ℕ := Nat.pair w.n (trueDelta w)

/-- The program recovers `n` from the told value. -/
@[simp] theorem nDeltaCode_n (w : GraphAgentInstance) : (Nat.unpair (nDeltaCode w)).1 = w.n := by
  simp [nDeltaCode]

/-- The program recovers `Δ` from the told value. -/
@[simp] theorem nDeltaCode_delta (w : GraphAgentInstance) :
    (Nat.unpair (nDeltaCode w)).2 = trueDelta w := by
  simp [nDeltaCode]

/-- Two instances get the same told value exactly when they have the same `n` and `Δ`. -/
theorem nDeltaCode_eq_iff (w w' : GraphAgentInstance) :
    nDeltaCode w = nDeltaCode w' ↔ w.n = w'.n ∧ trueDelta w = trueDelta w' := by
  constructor
  · intro h
    exact ⟨by rw [← nDeltaCode_n w, h, nDeltaCode_n], by rw [← nDeltaCode_delta w, h, nDeltaCode_delta]⟩
  · rintro ⟨h1, h2⟩
    simp [nDeltaCode, h1, h2]

/-- **The `n-delta` model over a graph-agent model** `M` whose instances are read by `inst`
(`id` for the composed builders): the program is told `(n, Δ)` exactly, the degree measure is
the true `Δ`, and the known bound is the told `n`. -/
def withNDelta (M : Model) (inst : M.World → GraphAgentInstance) : Model :=
  withTold M (fun w => nDeltaCode (inst w)) (fun w => trueDelta (inst w)) (fun w => (inst w).n)

@[simp] theorem withNDelta_degree (M : Model) (inst : M.World → GraphAgentInstance)
    (w : M.World) : (withNDelta M inst).degree w = trueDelta (inst w) := rfl

@[simp] theorem withNDelta_knownBound (M : Model) (inst : M.World → GraphAgentInstance)
    (w : M.World) : (withNDelta M inst).knownBound w = (inst w).n := rfl

@[simp] theorem withNDelta_assumptions (M : Model) (inst : M.World → GraphAgentInstance) :
    (withNDelta M inst).assumptions = M.assumptions := rfl

/-- **The `max-label` model over a graph-agent model** `M`: the program is told an upper bound
`λ` on the labels, `maxLabel ≤ λ ≤ team + labelBound` (the deviation of `withToldBound`). -/
def withMaxLabel (M : Model) (inst : M.World → GraphAgentInstance) : Model :=
  withToldBound M (fun w => maxLabel (inst w)) (fun w => (inst w).team + (inst w).labelBound)

@[simp] theorem withMaxLabel_assumptions (M : Model) (inst : M.World → GraphAgentInstance) :
    (withMaxLabel M inst).assumptions = M.assumptions := rfl

/-- The told interval of `max-label` is nonempty on every instance whose labels are below
`team + labelBound` (every well-formed instance of the `compose`/`composeT*` builders). -/
theorem withMaxLabel_interval_nonempty (w : GraphAgentInstance)
    (h : ∀ i, w.labels i < w.team + w.labelBound) : maxLabel w ≤ w.team + w.labelBound :=
  (maxLabel_lt_team_add w h).le

/-- An admitted instance with well-formed labels lifts to the `max-label` model, with the true
largest label as the told value. -/
theorem withMaxLabel_admitted_lift (M : Model) (inst : M.World → GraphAgentInstance)
    (f : BoundedFamily M) (w : M.World)
    (hl : ∀ i, (inst w).labels i < (inst w).team + (inst w).labelBound)
    (h : M.admits (f.1 (maxLabel (inst w))) w) :
    (withMaxLabel M inst).admits f (w, maxLabel (inst w)) :=
  ⟨le_rfl, withMaxLabel_interval_nonempty _ hl, h⟩

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.MaxLabel
