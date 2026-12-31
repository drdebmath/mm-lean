module

public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Weak
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Inclusions

@[expose] public section

/-!
# Programmable matter: the `Lock` reading of concurrent activations (engine finding E4)

**Finding E4** (`engine_findings.json:329`, hub tasks 272 and 789).  The `weak` scheduler of the
matter engine (`Assumptions/Model/Scheduler/Weak.lean`, `Weak.meaning.run = MatterAsync.holdsRun`)
admits every fair round schedule (`Weak.of_fair`), the fully synchronous (FSYNC) one included,
and has no `Lock`: two neighbouring particles may act in the same round.  The canonical amoebot
model does not allow that.

## Source

* [Daymude2023Canonical] (arXiv 2105.02420v2), §2.2.3, pp. 10–11: `Lock()` locks the amoebot
  `A` and every neighbour of `A`; an implementation must give *mutual exclusion* ("the amoebots'
  lock sets must be disjoint at all times") and deadlock freedom.  Two concurrent successful
  actions therefore have disjoint closed neighbourhoods `{A} ∪ N(A)`.
* [Briones2023Asynchronous] (arXiv 2205.15412v2), §7 p. 15: the framework "uses the canonical
  amoebot model's Lock operation to provide isolation among concurrent amoebot's actions";
  Cor. 6, p. 16 is stated for every execution under an **unfair** asynchronous adversary
  (p. 4: "the adversary may activate any enabled amoebot").  The row therefore relies on `Lock`
  and is **NOT FAITHFUL (engine)** under E4.

## The reading of this file

* `closedNbr c i`: the particle `i` and every particle occupying a lattice node adjacent to one
  of the nodes of `i` (both nodes when `i` is expanded): the lock set of `Lock()`.
* `LockIsolated e`: in every round, two distinct activated particles have disjoint lock sets
  (round-level mutual exclusion).
* `lockRunUnfair e := LockIsolated e ∧ every round activates someone`: **the source reading**,
  the one a rewiring of the generated model must use.  It has **no fairness**: the source's
  adversary is unfair (Briones p. 4).  Lean's fairness is dropped for the source reading.
* `lockRun e := Weak.meaning.run e ∧ LockIsolated e`: the **fair, derived** reading (the engine's
  weak run restricted by `Lock`).  It is **not** the source's run: it keeps the engine's fairness,
  so it admits fewer runs than the source.

## Table (source → Lean → status)

| source | Lean | status |
|---|---|---|
| Daymude §2.2.3 pp. 10–11, lock set | `closedNbr`, `mem_closedNbr_comm`, `mem_closedNbr_of_tail_adj`, `closedNbr_expanded_example` | DEFINED; symmetry and expanded case PROVED |
| Daymude §2.2.3, mutual exclusion | `LockIsolated` | DEFINED (round-level reading) |
| Briones p. 4 unfair adversary + Lock | `lockRunUnfair` | DEFINED (source reading) |
| engine weak run + Lock (fair) | `lockRun`, `lockRun_weak` | DEFINED; refinement PROVED |
| older reading on its subcase (sequential) | `lockRun_of_sequential`, `lockRunUnfair_of_sequential` | PROVED |
| separating execution (FSYNC on `lineInstance 2`) | `fsync_separation` | PROVED: a weak run that is neither a `lockRun` nor a `lockRunUnfair` |
| Briones Cor. 6 (p. 16), moves row | — | WITHHELD / NOT STATED: E1 and E2 still hold (`T272.rows_false` is refuted under the sequential round-robin, which is a `lockRun` by `lockRun_of_sequential`); no credit from this file |

**Wiring.** Replacing `scheduler := Weak.meaning` in
`Survey/LeaderElectionAmoebots/Models/Asynchronous.lean` (the only affected variant builder; no
specialised canonical-model builder exists) by `lockRunUnfair` is a generator change
(`scripts/generate_models.py`), scheduled with the E1/E2 follow-up of task 272; it is not made
here.  `Weak.lean` and `Amoebot.lean` are untouched.
-/

namespace MobilityMatters.Assemble.Matter.LockActivation

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-! ## The lock set -/

/-- The shape of the particle `i` in a configuration of the amoebot system. -/
def shapeOf {ι : Type*} {S : Type*} (c : Configuration (amoebaSystem ι) S) (i : ι) : Amp :=
  (c i).1.1

/-- The **closed neighbourhood** (lock set of `Lock()`, [Daymude2023Canonical] §2.2.3) of the
particle `i`: `i` itself and every particle occupying a node adjacent to a node of `i`.  For a
contracted particle that is its own node's neighbours; for an expanded one, both nodes'. -/
def closedNbr {ι : Type*} {S : Type*} (c : Configuration (amoebaSystem ι) S) (i : ι) : Set ι :=
  {j | j = i ∨ ∃ x ∈ (shapeOf c i).occupied, ∃ y ∈ (shapeOf c j).occupied, lattice.Adj x y}

/-- Every particle `i` belongs to its own lock set `closedNbr c i`, in any configuration `c`; this is the `j = i` disjunct of the definition. -/
theorem self_mem_closedNbr {ι : Type*} {S : Type*} (c : Configuration (amoebaSystem ι) S)
    (i : ι) : i ∈ closedNbr c i :=
  Or.inl rfl

/-- The lock-set relation is **symmetric**: lattice adjacency is symmetric. -/
theorem mem_closedNbr_comm {ι : Type*} {S : Type*} {c : Configuration (amoebaSystem ι) S}
    {i j : ι} : j ∈ closedNbr c i ↔ i ∈ closedNbr c j := by
  simp only [closedNbr, Set.mem_ofPred_eq]
  constructor
  · rintro (h | ⟨x, hx, y, hy, hxy⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨y, hy, x, hx, hxy.symm⟩
  · rintro (h | ⟨x, hx, y, hy, hxy⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨y, hy, x, hx, hxy.symm⟩

/-- **Expanded case**: a particle adjacent to the *tail* of an expanded particle is in its lock
set. -/
theorem mem_closedNbr_of_tail_adj {ι : Type*} {S : Type*} {c : Configuration (amoebaSystem ι) S}
    {i j : ι} {t : Node} (ht : (shapeOf c i).tail = some t)
    (hadj : lattice.Adj t (shapeOf c j).head) : j ∈ closedNbr c i :=
  Or.inr ⟨t, Amp.mem_occupied_tail _ t ht, _, Amp.mem_occupied_head _, hadj⟩

/-- **Sanity (expanded case)**: the particle expanded over `(0,0)`–`(1,0)` locks the contracted
particle at `(2,0)`, although `(2,0)` is not adjacent to its head `(0,0)`. -/
theorem closedNbr_expanded_example {ι : Type*} {S : Type*} {c : Configuration (amoebaSystem ι) S}
    {i j : ι} (hi : shapeOf c i = ⟨(0, 0), some (1, 0)⟩) (hj : shapeOf c j = ⟨(2, 0), none⟩) :
    j ∈ closedNbr c i ∧ ¬ lattice.Adj (shapeOf c i).head (shapeOf c j).head := by
  refine ⟨mem_closedNbr_of_tail_adj (t := (1, 0)) (by rw [hi]) ?_, ?_⟩
  · rw [hj]
    exact ⟨0, rfl⟩
  · rw [hi, hj]
    rintro ⟨d, hd⟩
    fin_cases d <;> simp [dirVec, Prod.ext_iff] at hd

/-! ## Round-level mutual exclusion and the two readings -/

/-- **Lock isolation**: in every round, two distinct activated particles have disjoint lock
sets. -/
def LockIsolated {ι : Type*} {S : Type*} {alg : Algorithm (amoebaSystem ι) S}
    (e : Execution (amoebaSystem ι) alg) : Prop :=
  ∀ t, ∀ i ∈ e.sched t, ∀ j ∈ e.sched t, i ≠ j →
    Disjoint (closedNbr (e.conf t) i) (closedNbr (e.conf t) j)

/-- **The source reading** ([Briones2023Asynchronous] p. 4, [Daymude2023Canonical] §2.2.3):
lock-isolated rounds, each activating someone, under an **unfair** adversary (no fairness). -/
def lockRunUnfair {ι : Type*} {S : Type*} {alg : Algorithm (amoebaSystem ι) S}
    (e : Execution (amoebaSystem ι) alg) : Prop :=
  LockIsolated e ∧ ∀ t, (e.sched t).Nonempty

/-- **The fair, derived reading**: the engine's weak run restricted by `Lock`.  Not the source's
run (it keeps the engine's fairness). -/
def lockRun {n : ℕ} {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg) : Prop :=
  Assumptions.Model.Scheduler.Weak.meaning.run e ∧ LockIsolated e

/-- A `lockRun` is a weak run (refinement). -/
theorem lockRun_weak {n : ℕ} {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S}
    {e : Execution (amoebaSystem (Fin n)) alg} (h : lockRun e) :
    Assumptions.Model.Scheduler.Weak.meaning.run e :=
  h.1

/-- One particle per round is lock-isolated. -/
theorem lockIsolated_of_singletons {ι : Type*} {S : Type*} {alg : Algorithm (amoebaSystem ι) S}
    {e : Execution (amoebaSystem ι) alg} (h : ∀ t, ∃ a, e.sched t = {a}) : LockIsolated e := by
  intro t i hi j hj hij
  obtain ⟨a, ha⟩ := h t
  rw [ha, Set.mem_singleton_iff] at hi hj
  exact absurd (hi.trans hj.symm) hij

/-- **The older reading is recovered on its subcase**: a sequential run is a `lockRun`. -/
theorem lockRun_of_sequential {n : ℕ} (hn : 0 < n) {S : Type}
    {alg : Algorithm (amoebaSystem (Fin n)) S} {e : Execution (amoebaSystem (Fin n)) alg}
    (h : Assumptions.Model.Scheduler.Sequential.meaning.run e) : lockRun e := by
  have hs : IsSequential e.sched := h
  exact ⟨Assumptions.Model.Scheduler.strong_toWeak hn e
      (Assumptions.Model.Scheduler.sequential_toStrong e h),
    lockIsolated_of_singletons hs.1⟩

/-- A sequential run is also a run of the source reading. -/
theorem lockRunUnfair_of_sequential {n : ℕ} {S : Type}
    {alg : Algorithm (amoebaSystem (Fin n)) S} {e : Execution (amoebaSystem (Fin n)) alg}
    (h : Assumptions.Model.Scheduler.Sequential.meaning.run e) : lockRunUnfair e := by
  have hs : IsSequential e.sched := h
  refine ⟨lockIsolated_of_singletons hs.1, fun t => ?_⟩
  obtain ⟨a, ha⟩ := hs.1 t
  exact ⟨a, by rw [ha]; exact Set.mem_singleton a⟩

/-! ## The separating execution: FSYNC on the line of two particles -/

/-- The FSYNC execution of `alg` from `lineInstance 2` (contracted particles at `(0,0)` and
`(1,0)`): every particle is activated in every round. -/
noncomputable def fsyncLineExec {S : Type} (alg : Algorithm (amoebaSystem (Fin 2)) S) :
    Execution (amoebaSystem (Fin 2)) alg :=
  execOf alg (fun _ => Set.univ) (fun _ _ => ⟨0, false⟩)
    (initialConfiguration (amoebaSystem (Fin 2)) alg (fun i => (lineInstance 2).init i))

/-- The execution `fsyncLineExec alg` is fully synchronous: its schedule activates every particle in every round, so `IsFSync` holds for any algorithm `alg`, by `rfl`. -/
theorem fsyncLineExec_isFSync {S : Type} (alg : Algorithm (amoebaSystem (Fin 2)) S) :
    IsFSync (fsyncLineExec alg).sched :=
  fun _ => rfl

/-- At round `0` of `fsyncLineExec alg`, particle `i : Fin 2` is contracted at node `(i, 0)`, i.e. the shape is `⟨(↑i, 0), none⟩`, for any algorithm `alg`; this is the `lineInstance 2` initial placement, proved by `rfl`. -/
theorem shape_fsyncLineExec_zero {S : Type} (alg : Algorithm (amoebaSystem (Fin 2)) S)
    (i : Fin 2) : shapeOf ((fsyncLineExec alg).conf 0) i = ⟨((i.val : ℤ), 0), none⟩ :=
  rfl

/-- The two particles of the line lock each other at round `0`. -/
theorem fsyncLineExec_not_lockIsolated {S : Type} (alg : Algorithm (amoebaSystem (Fin 2)) S) :
    ¬ LockIsolated (fsyncLineExec alg) := by
  intro h
  have hd := h 0 0 (Set.mem_univ _) 1 (Set.mem_univ _) (by decide)
  have h0 : (0 : Fin 2) ∈ closedNbr ((fsyncLineExec alg).conf 0) 1 := by
    refine Or.inr ⟨_, Amp.mem_occupied_head _, _, Amp.mem_occupied_head _, ?_⟩
    rw [shape_fsyncLineExec_zero, shape_fsyncLineExec_zero]
    exact ⟨3, rfl⟩
  exact Set.disjoint_left.mp hd (self_mem_closedNbr _ 0) h0

/-- **Separation (E4)**: the FSYNC execution on `lineInstance 2` is a weak run of the engine,
activates someone in every round, and is neither a `lockRun` nor a run of the source reading
`lockRunUnfair`. -/
theorem fsync_separation {S : Type} (alg : Algorithm (amoebaSystem (Fin 2)) S) :
    Assumptions.Model.Scheduler.Weak.meaning.run (fsyncLineExec alg) ∧
      (∀ t, ((fsyncLineExec alg).sched t).Nonempty) ∧
      ¬ lockRun (fsyncLineExec alg) ∧ ¬ lockRunUnfair (fsyncLineExec alg) :=
  ⟨Assumptions.Model.Scheduler.Weak.of_fair (by norm_num) _
      (fun a t => ⟨t, le_rfl, Set.mem_univ a⟩),
    fun _ => ⟨0, Set.mem_univ _⟩,
    fun h => fsyncLineExec_not_lockIsolated alg h.2,
    fun h => fsyncLineExec_not_lockIsolated alg h.1⟩

end MobilityMatters.Assemble.Matter.LockActivation
