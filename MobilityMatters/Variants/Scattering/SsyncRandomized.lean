module

public import MobilityMatters.Plane.Robots

@[expose] public section

/-!
# Variant `scattering/ssync-randomized`

Survey: `n` robots (anonymous, uniform, point robots) start at points of the plane, several
possibly at one point (a multiplicity); the scheduler is SSYNC (a fair adversary activates a
non-empty set of robots each round, every robot infinitely often); robots can detect
multiplicities (strong detection); coins are allowed. The goal is a configuration in which
all positions are distinct, kept forever (the paper's *Convergence* and *Closure*).

The variant's main negative result is the impossibility of a deterministic algorithm
(Lemma 1 of Dieudonné–Petit), which is what makes coins necessary. It is proved here in a
model that is more general than the paper's: robots have a common coordinate system,
see the whole configuration with multiplicities, and carry an arbitrary memory `Mem`
(oblivious robots are the case `Mem = Unit`); the movement rule `mv` is any function of the
current position and the destination (this covers rigid moves and a bound `σ` on the distance
travelled, with the same `σ` for all robots, which the adversary may choose).

| source (statement, page) | Lean name | status |
|---|---|---|
| Dieudonné–Petit 2009, Lemma 1, p. 3: no deterministic algorithm solves the Scatter Problem in SSM, even with common coordinates, multiplicity detection and memory | `no_deterministic_scattering` | PROVED (the robots' memory is in `Mem`; initially equal, as the paper's first case; the paper's second case, uninitialised registers, is covered by the same proof since one initial value is a possible one) |
| the same, nontriviality: a single robot is scattered by a deterministic algorithm | `one_robot_solves` | PROVED |
| Dieudonné–Petit 2009, Lemma 3 (Closure), Lemma 4 (Convergence), Theorem 5: procedure SP (coin, then a move inside the robot's Voronoi cell) solves scattering with probability 1 | — | STATED ONLY (an algorithm; out of scope) |
| Clément et al. 2010, expected `O(1)`/`O(log n)` rounds with counting | — | STATED ONLY (algorithm and probabilistic time) |
| Dieudonné–Petit 2009, Theorems 6–8 (self-stabilising pattern formation and gathering built on scattering) | — | STATED ONLY |

Caveats: the randomized model (probability spaces, coin sources) is not formalised, so the
statement "the answer is yes with coins" is not in this module; the lower bound is
about the deterministic subclass, as in the paper. No error found in the paper.

## Survey linkage (artifact audit, hub task 337, 21 Nov 2026)

Classification **(c) result in its own model**; the bridge is missing. Record
`scattering/ssync-randomized/lower_bound/Dieudonne2009Scatter` ("impossible", preconditions
"deterministic algorithms", "robots at the same point are indistinguishable"), generated
declaration `Claims.scattering.obligation_lb_Dieudonne2009Scatter_ssync_randomized_0`. That row
is discharged over the generated model by
`Survey.Scattering.Proofs.obligation_lb_Dieudonne2009Scatter_ssync_randomized_0_holds`, but only
because the generated plane model has no coins; the row has dropped the precondition
"deterministic algorithms". `no_deterministic_scattering` is the faithful content of the record.
What differs from the generated `model_ssync_randomized`: here the algorithm is `DetAlgo` with
memory `Mem`, a common coordinate system and an arbitrary movement rule `mv`, and fairness is
`Fair`; the generated model uses the plane engine's parts. Records `result/Dieudonne2009Scatter`
and `result/Clement2010Cost` are STATED ONLY above. Only the root `MobilityMatters.lean` imports
this module.
-/

namespace MobilityMatters.Variants.Scattering.SsyncRandomized

open MobilityMatters.Plane

/-- A deterministic robot algorithm for `n` robots with common coordinates and strong
multiplicity detection: from its memory, the whole configuration (a multiset of points is a
function `Fin n → P` read up to naming) and its own position, a robot computes a destination
and a new memory. -/
structure DetAlgo (n : ℕ) (Mem : Type) where
  init : Mem
  step : Mem → Config n → P → P × Mem

/-- An SSYNC execution of `A` from the configuration `c₀`, with movement rule `mv`: in round
`t` the robots of `active t` perform a Look-Compute-Move cycle, the others stay. -/
structure IsRun {n : ℕ} {Mem : Type} (A : DetAlgo n Mem) (mv : P → P → P)
    (pos : ℕ → Config n) (mem : ℕ → Fin n → Mem) (active : ℕ → Set (Fin n)) : Prop where
  step_active : ∀ t i, i ∈ active t →
    pos (t + 1) i = mv (pos t i) (A.step (mem t i) (pos t) (pos t i)).1 ∧
    mem (t + 1) i = (A.step (mem t i) (pos t) (pos t i)).2
  step_idle : ∀ t i, i ∉ active t → pos (t + 1) i = pos t i ∧ mem (t + 1) i = mem t i
  nonempty : ∀ t, (active t).Nonempty
  init_mem : ∀ i, mem 0 i = A.init

/-- Fair scheduler: every robot is activated infinitely often. -/
def Fair {n : ℕ} (active : ℕ → Set (Fin n)) : Prop :=
  ∀ i t, ∃ t', t ≤ t' ∧ i ∈ active t'

/-- `A` solves the Scatter Problem in SSM: from every initial configuration, in every fair
execution, eventually all positions are distinct and stay distinct (Convergence + Closure,
in the form "eventually injective forever"). -/
def SolvesScatter {n : ℕ} {Mem : Type} (A : DetAlgo n Mem) (mv : P → P → P) : Prop :=
  ∀ (c₀ : Config n) pos mem active, IsRun A mv pos mem active → Fair active → pos 0 = c₀ →
    ∃ T, ∀ t, T ≤ t → Function.Injective (pos t)

/-- The synchronous run from a point: all robots share position and memory forever. -/
def trace {n : ℕ} {Mem : Type} (A : DetAlgo n Mem) (mv : P → P → P) (p : P) :
    ℕ → P × Mem
  | 0 => (p, A.init)
  | t + 1 =>
    let r := trace A mv p t
    let s := A.step r.2 (fun _ => r.1) r.1
    (mv r.1 s.1, s.2)

/-- **Dieudonné–Petit 2009, Lemma 1 (p. 3).** For `n ≥ 2` no deterministic algorithm solves
scattering in SSM, even with common coordinates, multiplicity detection and memory. -/
theorem no_deterministic_scattering {n : ℕ} (hn : 2 ≤ n) {Mem : Type}
    (A : DetAlgo n Mem) (mv : P → P → P) : ¬ SolvesScatter A mv := by
  intro h
  obtain ⟨T, hT⟩ := h (fun _ => 0) (fun t _ => (trace A mv 0 t).1)
    (fun t _ => (trace A mv 0 t).2) (fun _ => Set.univ)
    ⟨fun t i _ => ⟨rfl, rfl⟩, fun t i hi => absurd (Set.mem_univ i) hi,
     fun _ => ⟨⟨0, by omega⟩, trivial⟩, fun _ => rfl⟩
    (fun i t => ⟨t, le_rfl, trivial⟩) rfl
  have := hT T le_rfl (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) rfl
  simp [Fin.ext_iff] at this

/-- Non-triviality: with a single robot the problem is trivially solved. -/
theorem one_robot_solves {Mem : Type} (A : DetAlgo 1 Mem) (mv : P → P → P) :
    SolvesScatter A mv := by
  intro c₀ pos mem active _ _ _
  refine ⟨0, fun t _ a b _ => ?_⟩
  exact Subsingleton.elim a b

end MobilityMatters.Variants.Scattering.SsyncRandomized
