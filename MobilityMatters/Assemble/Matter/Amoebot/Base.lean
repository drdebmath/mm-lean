module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Common.Memory
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Matter.Activation
public import MobilityMatters.Matter.Amoebots
public import MobilityMatters.Matter.Atomic
public import MobilityMatters.Matter.PhysicalInvariant
public import MobilityMatters.Matter.LCM
public import MobilityMatters.Specs.Matter

@[expose] public section

/-!
# Programmable matter: the amoebot engine, without its axes

The part of the amoebot model that reads no axis: the instances (the particles and their
initial shapes, and the data of every family), the programs of the particles and the algorithm a
program gives on the Look–Compute–Move system `Matter.amoebaSystem`, the fault condition (the
model class is fault-free), the configuration of an execution, activation epochs, the executions
the engine produces (`execOf`), the sequential round schedule, and the line instances.  Moved
verbatim (full names unchanged) from `Assemble/Matter.lean` on 13 Nov 2026, for the split of the
engine by assumption; the old engine and the new assembler `Assemble/Matter/Amoebot.lean` share it.
-/

namespace MobilityMatters.Assemble.Matter

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Specs
open MobilityMatters.Schedule
open AtlasAxis

/-- The **sequential** round schedule on `n` particles: the particle `t % n`
acts in the round `t`. -/
def sequentialSched (n : ℕ) (hn : 0 < n) : RoundSchedule (Fin n) :=
  fun t => {⟨t % n, Nat.mod_lt _ hn⟩}

/-- The sequential round schedule is **sequential**: exactly one particle acts in
every round, and every particle acts infinitely often. -/
theorem sequentialSched_isSequential (n : ℕ) (hn : 0 < n) :
    IsSequential (sequentialSched n hn) := by
  refine ⟨?_, ?_⟩
  · intro t
    exact ⟨⟨t % n, Nat.mod_lt _ hn⟩, rfl⟩
  · intro p t
    have h1 : 1 ≤ n := by omega
    have h2 : t + 1 ≤ n * (t + 1) := by
      simpa using Nat.mul_le_mul_right (t + 1) h1
    refine ⟨p.val + n * (t + 1), by omega, ?_⟩
    simp only [sequentialSched, Set.mem_singleton_iff]
    apply Fin.ext
    have hmod : (↑p + n * (t + 1)) % n = ↑p := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.isLt]
    show p.val = (↑p + n * (t + 1)) % n
    rw [hmod]

/-! ## The instance of a family -/

/-- An **instance** of a family of programmable matter: the particles of the
system, their initial configuration, and the data the family needs.  The instance
carries the data of every family; a family's model reads the fields it needs and
the others are then unused (as in `MobilityMatters/Assemble/Search.lean`).

The instance carries **no fault**: the number of particles that may misbehave is
a parameter of the *variant* (`MatterAxes.faultBudget`), and not a field of the
instance. -/
structure MatterInstance where
  /-- the number of particles: the **team** of the instance.  The team of the
  algorithm is the number of particles the program is written for
  (`MatterProgram.particles`), and the model admits an algorithm on the
  instances of its own team (`Model.admits`). -/
  n : ℕ
  /-- the initial shape of every particle: the node it occupies, **contracted** or
  **expanded** -/
  init : Fin n → Amp
  /-- the shape the family asks for (the shape-formation, coating and hybrid
  families) -/
  target : Set Node
  /-- the object the particles work around: the region to coat, or the object
  whose convex hull is to be formed -/
  object : Set Node
  /-- the first of the two sites to bridge (the bridging family) -/
  site₁ : Node
  /-- the second of the two sites to bridge (the bridging family) -/
  site₂ : Node
  /-- the particles that carry energy (the energy-distribution family) -/
  sources : Finset (Fin n)
  /-- the cost of an action (the energy-distribution family) -/
  cost : ℕ
  /-- the colour of every particle (the separation family) -/
  colour : Fin n → Bool
  /-- the number of neighbouring pairs of different colours the separation family
  allows -/
  h : ℕ
  /-- the factor of compression the compression and the separation family allow -/
  α : ℝ
  /-- the fraction of the particles that must agree, in the alignment family -/
  δ : ℝ

/-- The **configuration** of an instance: the nodes the particles occupy. -/
def MatterInstance.config (w : MatterInstance) : Finset Node :=
  (Finset.univ : Finset (Fin w.n)).biUnion fun i => (w.init i).occupied

/-- The **configuration** of an instance, as a set of nodes. -/
def MatterInstance.occupied (w : MatterInstance) : Set Node :=
  occupiedNodes w.init

/-- The physical initial-shape requirements of the amoebot engine: every
particle is a legal contracted/expanded amoeba, and distinct particles occupy
disjoint nodes. Variant-specific refinements (for example, initially
contracted particles) remain separate source contracts. -/
def MatterInstance.PhysicallyValid (w : MatterInstance) : Prop :=
  (∀ i, Amp.WellFormed (w.init i)) ∧ Exclusive w.init

/-! ## The program of the particles -/

/-- A **program** of a family of programmable matter: the program every particle
runs.  The particles are **anonymous** -- they all run the same program -- and
they are **silent**: they show no colour, and their view reads none.

The program carries the **number of states** `k` of a particle -- the constant
memory of the amoebot model -- and the **number of orientations** `q` a particle
may carry, which is the number of colours of the alignment family
([Kedia2022Alignment], §3). -/
structure MatterProgram (k q : ℕ) where
  /-- the state every particle starts in -/
  init : Fin k
  /-- the *Compute* phase: the view of the particle, the state it carries and the
  states it reads from its neighbours give the action, the new state of the
  particle and the states it writes to its neighbours -/
  compute :
    AmpView → Fin k → (ZMod 6 → Option (Fin k)) →
      AmpAction × Fin k × (ZMod 6 → Option (Fin k))
  /-- the states in which a particle believes that it is the leader (the
  leader-election family) -/
  leader : Fin k → Prop
  /-- the energy in the battery of a particle (the energy-distribution family) -/
  battery : Fin k → ℕ
  /-- the energy a particle harvests in a round (the energy-distribution family) -/
  harvest : Fin k → ℕ
  /-- the orientation a particle carries (the alignment family) -/
  spin : Fin k → Fin q
  /-- the number of particles the program is written for: the **team** of the
  algorithm, and the measure `agents` of the model.  It is at least one: a
  program is written for a team of particles. -/
  particles : ℕ
  /-- Legacy endpoint for connectivity-at-ends; measured time is read from runs. -/
  bound : ℕ

/-- An **oblivious** program is a `Matter.ObliviousRule`: the action of a particle
is a function of its view alone. -/
theorem MatterProgram.isObliviousRule {k q : ℕ} {p : MatterProgram k q}
    (h : ∀ v s m, (p.compute v s m).1 = (p.compute v p.init (fun _ => none)).1) :
    ∃ f : ObliviousRule AmpView AmpAction,
      ∀ v, f v = (p.compute v p.init (fun _ => none)).1 := by
  refine ⟨fun v => (p.compute v p.init (fun _ => none)).1, fun v => ?_⟩
  exact h v p.init (fun _ => none)

/-- A program of the **constant-memory** model is a `Matter.ConstantMemoryRule`:
the particle reads and writes one flag per incident edge. -/
def MatterProgram.constantMemoryRule {k q : ℕ} (p : MatterProgram k q) :
    ConstantMemoryRule AmpView AmpAction (Fin k) :=
  p.compute

/-- The **algorithm** a program gives on the amoebot system of
`MobilityMatters/Matter/LCM.lean`: the *Compute* phase of the program.  The
particles are **silent**, and the view of the amoeba system carries no flag of
the neighbours, so the flags a particle writes on the incident edges are not read
back by the engine: that part of the amoebot model is **PENDING** at the domain
layer. -/
def MatterProgram.toAlgorithm {k q : ℕ} (p : MatterProgram k q) (n : ℕ) :
    Algorithm (amoebaSystem (Fin n)) (Fin k) where
  init := p.init
  initLight := ()
  compute := fun s v =>
    let out := p.compute v s (fun _ => none)
    (out.2.1, (), out.1)

/-- The **fault condition** on a run of the amoebot model: the run has no
faulty particle.

The amoebot model is **fault-free**: the engine of `Common/Round.lean` runs one
program for every particle, and it has no mechanism by which a particle could
misbehave.  The condition is therefore that the **budget** of the variant -- the
number of particles that may misbehave -- is `0`: a variant of this model asks
for no fault, and no instance of it asks for one.  The budget is read from the
axes of the variant, and the instance carries no fault at all. -/
def MatterFaults.holdsRun (budget : ℕ) {n : ℕ} {S : Type*}
    {alg : Algorithm (amoebaSystem (Fin n)) S}
    (_e : Execution (amoebaSystem (Fin n)) alg) : Prop :=
  budget = 0

/-- The **configuration** of the particles of an execution, as a finite set of
nodes. -/
def configOf {n : ℕ} {S : Type*} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg) (t : ℕ) : Finset Node :=
  (Finset.univ : Finset (Fin n)).biUnion fun i => (e.conf t i).1.1.occupied

/-- A block of steps in which every particle is activated. -/
def MatterEpoch {n : ℕ} (σ : RoundSchedule (Fin n)) (s u : ℕ) : Prop :=
  s ≤ u ∧ ∀ i, ∃ r, s ≤ r ∧ r < u ∧ i ∈ σ r

/-- The prefix ending at `t` contains `m` consecutive epochs. -/
def MatterEpochs {n : ℕ} (σ : RoundSchedule (Fin n)) : ℕ → ℕ → ℕ → Prop
  | 0, s, t => s ≤ t
  | m + 1, s, t => ∃ u, MatterEpoch σ s u ∧ MatterEpochs σ m u t

/-- The **configurations** of an execution of the trivial program, produced by the
engine: `execConf` is the sequence of configurations of the engine. -/
noncomputable def execConf {n : ℕ} {S : Type*} (alg : Algorithm (amoebaSystem (Fin n)) S)
    (sched : RoundSchedule (Fin n)) (adv : ℕ → Fin n → LocalOrientation)
    (c0 : Configuration (amoebaSystem (Fin n)) S) : ℕ → Configuration (amoebaSystem (Fin n)) S
  | 0 => c0
  | t + 1 => step (amoebaSystem (Fin n)) alg (sched t) (adv t) (execConf alg sched adv c0 t)

/-- The **execution** of an algorithm from an initial configuration, under a round
schedule and the adversary's choices: the configurations are the ones the engine
produces. -/
noncomputable def execOf {n : ℕ} {S : Type*} (alg : Algorithm (amoebaSystem (Fin n)) S)
    (sched : RoundSchedule (Fin n)) (adv : ℕ → Fin n → LocalOrientation)
    (c0 : Configuration (amoebaSystem (Fin n)) S) : Execution (amoebaSystem (Fin n)) alg where
  conf := execConf alg sched adv c0
  sched := sched
  adv := adv
  step_eq := by intro t; rfl

/-! ## The instances of the amoebot families -/

/-- The **nodes of the line** of `n` particles: the node `(i, 0)` for every
`i < n`.  They are the nodes of a straight line of the triangular lattice, and
they induce a connected subgraph. -/
def lineNodes (n : ℕ) : Set Node := {x | ∃ i : ℕ, i < n ∧ x = ((i : ℤ), 0)}

/-- The node `(i, 0)` is one of the nodes of the line of `n` particles. -/
theorem lineNodes.mem (n i : ℕ) (hi : i < n) : ((i : ℤ), 0) ∈ lineNodes n :=
  ⟨i, hi, rfl⟩

/-- Two consecutive nodes of the line are **adjacent** on the lattice. -/
theorem lattice.adj_line (i : ℕ) : lattice.Adj ((i : ℤ), 0) ((i + 1 : ℤ), 0) :=
  ⟨0, by simp [dirVec]⟩

/-- The **line** of `n` particles: the particle `i` is contracted at the node
`(i, 0)`.  The particles are distinct, and the configuration they occupy is
connected -- it is the shape of the level-0 value of the **shape** axis. -/
def lineInstance (n : ℕ) : MatterInstance where
  n := n
  init := fun i => ⟨((i.val : ℤ), 0), none⟩
  target := lineNodes n
  object := lineNodes n
  site₁ := (0, 0)
  site₂ := (0, 0)
  sources := ∅
  cost := 0
  colour := fun _ => false
  h := 0
  α := 1
  δ := 0

/-- The nodes the line of `n` particles occupies are the nodes of the line. -/
theorem lineInstance_occupied (n : ℕ) :
    (lineInstance n).occupied = lineNodes n := by
  ext x
  constructor
  · intro hx
    rw [MatterInstance.occupied, occupiedNodes] at hx
    obtain ⟨i, hxi⟩ := hx
    have hinit : (lineInstance n).init i = ⟨((i.val : ℤ), 0), none⟩ := rfl
    rw [hinit, Amp.occupied] at hxi
    simp only [Finset.mem_singleton] at hxi
    exact ⟨i.val, i.isLt, hxi⟩
  · intro hx
    rw [MatterInstance.occupied, occupiedNodes]
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨⟨i, hi⟩, by simp [lineInstance, Amp.occupied]⟩

/-- The **walk** along the line of `n` particles, from the node `(i, 0)` to the
node `(j, 0)`: the two nodes are joined by the edges of the line. -/
theorem line_walk {n : ℕ} {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≤ j) :
    (induced (lineNodes n)).Reachable
      ⟨((i : ℤ), 0), lineNodes.mem n i hi⟩ ⟨((j : ℤ), 0), lineNodes.mem n j hj⟩ := by
  induction j generalizing i with
  | zero =>
      have h : i = 0 := Nat.eq_zero_of_le_zero hij
      subst h
      exact SimpleGraph.Reachable.refl _
  | succ j ih =>
      by_cases h : i = j + 1
      · subst h
        exact SimpleGraph.Reachable.refl _
      · have hle : i ≤ j := by omega
        have hrec : (induced (lineNodes n)).Reachable
            ⟨((i : ℤ), 0), lineNodes.mem n i hi⟩
            ⟨((j : ℤ), 0), lineNodes.mem n j (by omega)⟩ :=
          ih (i := i) (by omega) (by omega) hle
        refine SimpleGraph.Reachable.trans hrec ?_
        exact SimpleGraph.Adj.reachable
          (SimpleGraph.induce_adj.mpr (lattice.adj_line j))

/-- The nodes of the line of `n` particles induce a **connected** subgraph: the
line is connected, and the shape of the level-0 value of the **shape** axis is
the connected one. -/
theorem lineNodes_connected (n : ℕ) (hn : 1 ≤ n) : ConnectedShape (lineNodes n) := by
  refine SimpleGraph.Connected.mk (preconnected := ?_) (nonempty := ?_)
  · intro u v
    obtain ⟨i, hi, hiu⟩ := u.2
    obtain ⟨j, hj, hjv⟩ := v.2
    have hiu' : u = ⟨((i : ℤ), 0), lineNodes.mem n i hi⟩ := Subtype.ext hiu
    have hjv' : v = ⟨((j : ℤ), 0), lineNodes.mem n j hj⟩ := Subtype.ext hjv
    rw [hiu', hjv']
    by_cases hij : i ≤ j
    · exact line_walk (n := n) hi hj hij
    · exact (line_walk (n := n) hj hi (by omega)).symm
  · exact ⟨⟨(0, 0), lineNodes.mem n 0 (by omega)⟩⟩

/-- The line of `n` particles is a **configuration** of the amoebot model: the
particles occupy distinct nodes, and the configuration they occupy is
connected. -/
theorem lineInstance_exclusive (n : ℕ) :
    Exclusive (fun i => (lineInstance n).init i) := by
  intro i j hij
  have hval : (i.val : ℤ) ≠ (j.val : ℤ) := by
    intro h
    apply hij
    apply Fin.ext
    exact_mod_cast h
  rw [Finset.disjoint_left]
  intro x hx
  simp only [lineInstance, Amp.occupied, Finset.mem_singleton] at hx
  intro hxj
  simp only [lineInstance, Amp.occupied, Finset.mem_singleton] at hxj
  have hnodes : ((i.val : ℤ), (0 : ℤ)) = ((j.val : ℤ), (0 : ℤ)) := hx.symm.trans hxj
  exact hval (Prod.ext_iff.mp hnodes |>.1)

/-- Each particle of a line start is contracted, hence well formed. -/
theorem lineInstance_wellFormed (n : ℕ) :
    ∀ i, Amp.WellFormed ((lineInstance n).init i) := by
  intro i
  simp [lineInstance, Amp.WellFormed]

/-- Line starts satisfy both physical initial-shape requirements. -/
theorem lineInstance_physicallyValid (n : ℕ) :
    (lineInstance n).PhysicallyValid :=
  ⟨lineInstance_wellFormed n, lineInstance_exclusive n⟩
end MobilityMatters.Assemble.Matter
