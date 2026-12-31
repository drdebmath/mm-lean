module

public import Mathlib.Tactic

public section

/-!
# Dispersion of mobile robots: the power of randomness

Anisur Rahaman Molla and William K. Moses Jr., *Dispersion of Mobile Robots: The Power of
Randomness*, arXiv:1902.10489v1 (2019).

This file formalises the finite counting step and the cut obstruction in the proof of Theorem 7
(Section 9, pp. 17–18). In the paper's port-access rule, a robot with `b` bits has `2^b` memory
states and access to at most `2^b` ports in a state. Thus, when `Δ > 2^(2b)`, some port is
inaccessible in every state. The cut argument is formalised in an explicit abstraction: for
each candidate cut port, a `CutRun` describes runs in which changing from the occupied side to
the initially empty side requires selecting that port. The resulting impossibility is conditional
on having this family of cut runs and on dispersion requiring entry to the empty side.

The arbitrary graph construction that supplies those cut runs, the paper's full randomized
execution model, and its asymptotic `Ω(log Δ)` theorem are not formalised here. In particular,
the formal result is a conditional proof step, not a formalisation of Theorem 7 in full.

## Model

The paper considers synchronous anonymous robots on a connected undirected graph with local
ports. Co-located robots communicate and compute before moving through a port or staying put.
Robots have the same bounded memory and independent access to fair random bits, though only
memory-bounded random bits can be stored and used. They do not know `n`, `m`, `k`, `Δ`, or the
diameter. When a node has more ports than the robot can access, nature chooses the accessible
subset; the robot does not know there are more ports. The abstraction below records a subset for
each memory state and includes every port that may be selected under random choices. It does not
model communication or the transition rule.

`CutRun` abstracts a cut partition into an occupied side (side 0) and a side initially empty of
robots (side 1). It makes the two ingredients of the paper's obstruction explicit: side changes
require the cut port, and any dispersed configuration must have a robot on side 1. It leaves the
paper's graph construction as a hypothesis.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| Per-state port access is at most `2^b`, §2, p. 6 | `MemoryPortAccess` | DEFINED (finite-state access abstraction) |
| Theorem 7 proof: the union of ports accessible over all states omits a port when `Δ > 2^(2b)`, §9, pp. 17–18 | `all_accessible_card`, `missing_port` | PROVED for the explicit finite access abstraction |
| Theorem 7 proof: a cut port that no robot can select prevents reaching an initially empty side, §9, pp. 17–18 | `position_fixed`, `cut_blocks_dispersion` | PROVED for the stated cut-run abstraction |
| Theorem 7: randomized dispersion on any graph needs `Ω(log Δ)` memory, §9, pp. 17–18 | `low_memory_cut_impossibility` | PROVED (CONDITIONAL: a cut-run family for each candidate cut port is supplied, and dispersion requires entering its empty side); the graph construction and asymptotic theorem remain STATED ONLY |
| Theorems 1–6 and algorithms of §§3–8 | — | STATED ONLY |

No gap or error in the paper is claimed.
-/

namespace MobilityMatters.Papers.Molla2019Randomness

/-- The port-access information represented by a robot's `b`-bit memory states. -/
structure MemoryPortAccess (b Δ : ℕ) where
  /-- Ports accessible when the robot is in state `s`. -/
  access : Fin (2 ^ b) → Finset (Fin Δ)
  /-- The paper's memory constraint: at most `2^b` ports are accessible in a state. -/
  access_bound : ∀ s, (access s).card ≤ 2 ^ b

/-- The union of ports accessible in at least one memory state. -/
def allAccessible {b Δ : ℕ} (A : MemoryPortAccess b Δ) : Finset (Fin Δ) :=
  Finset.univ.biUnion A.access

/-- The total number of ports accessible in any state is at most `2^(2b)`. -/
theorem all_accessible_card {b Δ : ℕ} (A : MemoryPortAccess b Δ) :
    (allAccessible A).card ≤ 2 ^ (2 * b) := by
  calc
    (allAccessible A).card ≤ ∑ s ∈ Finset.univ, (A.access s).card := by
      exact Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ Finset.univ, 2 ^ b := by
      apply Finset.sum_le_sum
      intro s hs
      exact A.access_bound s
    _ = 2 ^ b * 2 ^ b := by simp
    _ = 2 ^ (2 * b) := by rw [← Nat.pow_add]; congr 1; omega

/-- If more than `2^(2b)` ports exist, one is inaccessible in every memory state. -/
theorem missing_port {b Δ : ℕ} (A : MemoryPortAccess b Δ)
    (hΔ : 2 ^ (2 * b) < Δ) : ∃ p : Fin Δ, p ∉ allAccessible A := by
  have hcard : (allAccessible A).card < Δ := (all_accessible_card A).trans_lt hΔ
  by_contra hnone
  push Not at hnone
  have heq : allAccessible A = Finset.univ := by
    ext p
    simp only [Finset.mem_univ, iff_true]
    exact hnone p
  rw [heq, Finset.card_univ, Fintype.card_fin] at hcard
  exact (Nat.lt_irrefl Δ) hcard

/-- A run abstraction for a fixed cut port in the paper's lower-bound construction.

`side r t = 0` means robot `r` is on the occupied side of the cut, and side `1` is initially
empty. The `dispersed` predicate is left abstract except for the necessary condition that a
dispersed configuration has entered the initially empty side. -/
structure CutRun (Robot : Type*) (b Δ : ℕ) (cutPort : Fin Δ) where
  /-- On which side of the cut a robot lies. -/
  side : Robot → ℕ → Fin 2
  /-- The robot's memory state at each round. -/
  state : Robot → ℕ → Fin (2 ^ b)
  /-- All ports it may select in this round, including the random outcomes. -/
  accessible : Robot → ℕ → Finset (Fin Δ)
  /-- The run's dispersion goal. -/
  dispersed : ℕ → Prop
  /-- To be dispersed, the robots must occupy the initially empty side. -/
  dispersion_requires_empty_side : ∀ t, dispersed t → ∃ r, side r t = 1
  /-- A robot can change sides only by selecting the distinguished cut port. -/
  crosses_only_via_cut : ∀ r t, side r t ≠ side r (t + 1) →
    cutPort ∈ accessible r t

/-- When the cut port is never accessible, each robot stays on its initial side. -/
theorem position_fixed {Robot : Type*} {b Δ : ℕ} {p : Fin Δ}
    (R : CutRun Robot b Δ p)
    (hblocked : ∀ r t, p ∉ R.accessible r t) (r : Robot) (t : ℕ) :
    R.side r t = R.side r 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have hstep : R.side r t = R.side r (t + 1) := by
        by_contra hne
        exact hblocked r t (R.crosses_only_via_cut r t hne)
      calc
        R.side r (t + 1) = R.side r t := hstep.symm
        _ = R.side r 0 := ih

/-- An inaccessible cut port prevents the robots from reaching the initially empty side. -/
theorem cut_blocks_dispersion {Robot : Type*} {b Δ : ℕ} {p : Fin Δ}
    (R : CutRun Robot b Δ p)
    (hblocked : ∀ r t, p ∉ R.accessible r t)
    (hstart : ∀ r, R.side r 0 = 0) : ∀ t, ¬ R.dispersed t := by
  intro t hdisp
  obtain ⟨r, hr⟩ := R.dispersion_requires_empty_side t hdisp
  have hstay := position_fixed R hblocked r t
  rw [hstay, hstart r] at hr
  exact absurd hr (by decide)

/-- **Theorem 7 cut step (pp. 17–18).** For `Δ > 2^(2b)`, among a supplied family of
cut runs there is one whose cut port is inaccessible in every memory state, so dispersion cannot
occur in that run. This is conditional on the family representing the paper's graph construction. -/
theorem low_memory_cut_impossibility {Robot : Type*} {b Δ : ℕ}
    (A : MemoryPortAccess b Δ)
    (runs : ∀ p : Fin Δ, CutRun Robot b Δ p)
    (hΔ : 2 ^ (2 * b) < Δ)
    (haccess : ∀ (p : Fin Δ) r t,
      (runs p).accessible r t ⊆ A.access ((runs p).state r t))
    (hstart : ∀ (p : Fin Δ) r, (runs p).side r 0 = 0) :
    ∃ p : Fin Δ, ∀ t, ¬ (runs p).dispersed t := by
  obtain ⟨p, hp⟩ := missing_port A hΔ
  have hblocked : ∀ r t, p ∉ (runs p).accessible r t := by
    intro r t hmem
    apply hp
    exact Finset.mem_biUnion.mpr
      ⟨(runs p).state r t, Finset.mem_univ _, haccess p r t hmem⟩
  exact ⟨p, cut_blocks_dispersion (runs p) hblocked (hstart p)⟩

end MobilityMatters.Papers.Molla2019Randomness
