module

public import MobilityMatters.Theorems.MooreTransport

@[expose] public section

/-!
# Simultaneous identical agents on an oriented cycle

Node meeting is the convention of Dessmark et al. (2006), §1.1. The executions here use
the existing `ExplorationKnownN.MooreAgent`: agents have the same initial state, no labels,
and no observation of the other agent before meeting. All moves are synchronous. Rotating
the start rotates the whole operational run, so distinct starts never meet, even with
arbitrary internal state types. This is an elementary source-model symmetry derivation.

The final witness gives different programs to the agents: one waits and one walks, and
there is exactly one node meeting during the first lap. This establishes a nondegenerate
meeting task in the same execution model. No labelled-survey bridge or novelty is claimed.

## Survey linkage (artifact audit, hub task 337, 21 Nov 2026)

Classification **(d) dead**. The module is not imported by any file and is outside the root's
closure (listed in `scripts/unreachable_allowlist.txt`). It names no survey record. Its subject,
identical agents from symmetric starts, belongs to `rendezvous/anonymous`. That subject is treated
over the generated models in `Survey/Rendezvous/Proofs.lean` (`run_agents_apart`,
`no_algorithm_meets_anonymous`, `no_algorithm_meets_anonymous_trees_simultaneous`). For the node-only asynchronous reading,
see `nodeOnly_twoPath_unsolvable` in `Survey/Rendezvous/AsyncNodeOnly.lean`. The model here is
`ExplorationKnownN.MooreAgent` (simultaneous start, oriented cycle), not the generated
`model_anonymous`.
-/

namespace MobilityMatters.Variants.Rendezvous.CycleSymmetry

open MobilityMatters.Theorems.ExplorationKnownN Classical
open MobilityMatters.Graphs.MooreTransport

variable {n : ℕ} {S : Type}

/-- Clockwise rotations compose by addition of their lengths. -/
theorem rotation_add (n a b : ℕ) (v : Fin n) :
    finSuccN n (a + b) v = finSuccN n a (finSuccN n b v) := by
  induction a with
  | zero => simp [finSuccN]
  | succ a ih => simp only [Nat.succ_add, finSuccN, ih]

/-- Each rotation is injective on the nodes, irrespective of its length. -/
theorem rotation_injective (n : ℕ) (hn : 0 < n) (a : ℕ) :
    Function.Injective (finSuccN n a) := by
  intro v w h
  apply finZMod_injective n hn
  have hz := congrArg (finZMod n) h
  rw [finZMod_succN, finZMod_succN] at hz
  exact add_right_cancel hz

/-- Each rotation is a permutation of the finite node set. -/
theorem rotation_surjective (n : ℕ) (hn : 0 < n) (a : ℕ) :
    Function.Surjective (finSuccN n a) := by
  exact Finite.surjective_of_injective (rotation_injective n hn a)

/-- Rotations commute with the clockwise successor port. -/
theorem rotation_successor (n a : ℕ) (v : Fin n) :
    finSuccN n a (finSucc n v) = finSucc n (finSuccN n a v) := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [finSuccN, ih]

/-- Rotations also commute with the counterclockwise port. -/
theorem rotation_predecessor (n a : ℕ) (v : Fin n) :
    finSuccN n a (finPred n v) = finPred n (finSuccN n a v) := by
  apply (Function.LeftInverse.injective (finPred_finSucc n))
  rw [← rotation_successor, finSucc_finPred, finSucc_finPred]

/-- A proper nonzero rotation has no fixed node. -/
theorem rotation_no_fixed (n : ℕ) (hn : 0 < n) {a : ℕ} (ha : 0 < a) (han : a < n)
    (v : Fin n) : finSuccN n a v ≠ v := by
  intro h
  have he := finSuccN_injective n hn v a 0 han hn (by simpa [finSuccN] using h)
  omega

/-- The complete port map is preserved by a rotation, including invalid ports. -/
theorem cycle_port_transport (n a : ℕ) (v : Fin n) (p : ℕ) :
    (orientedCycle n).port (finSuccN n a v) p =
      ((orientedCycle n).port v p).map (fun wq => (finSuccN n a wq.1, wq.2)) := by
  by_cases h0 : p = 0
  · simp [orientedCycle, orientedCyclePort, h0, rotation_successor]
  · by_cases h1 : p = 1
    · simp [orientedCycle, orientedCyclePort, h1, rotation_predecessor]
    · simp [orientedCycle, orientedCyclePort, h0, h1]

/-- The port-preserving graph isomorphism associated to a rotation. -/
noncomputable def rotationIso (n : ℕ) (hn : 0 < n) (a : ℕ) :
    PortIso (orientedCycle n) (orientedCycle n) where
  nodes := Equiv.ofBijective (finSuccN n a)
    ⟨rotation_injective n hn a, rotation_surjective n hn a⟩
  degree _ := rfl
  ports := cycle_port_transport n a

/-- Rotating a start rotates every node of the actual run and leaves its state unchanged. -/
theorem cycle_run_rotation (n : ℕ) (hn : 0 < n) (A : MooreAgent S)
    (v : Fin n) (a t : ℕ) :
    A.run (orientedCycle n) (finSuccN n a v) t =
      (finSuccN n a (A.run (orientedCycle n) v t).1, (A.run (orientedCycle n) v t).2) := by
  exact run_transport (rotationIso n hn a) A v t

/-- Synchronous identical agents preserve their signed cyclic offset at every time. -/
theorem cycle_offset_invariant (n : ℕ) (hn : 0 < n) (A : MooreAgent S)
    (v w : Fin n) (t : ℕ) :
    finZMod n (A.pos (orientedCycle n) w t) - finZMod n (A.pos (orientedCycle n) v t) =
      finZMod n w - finZMod n v := by
  have : NeZero n := ⟨by omega⟩
  let a : ℕ := (finZMod n w - finZMod n v).val
  have hstart : finSuccN n a v = w := by
    apply finZMod_injective n hn
    rw [finZMod_succN]
    simp [a]
  have hp := congrArg Prod.fst (cycle_run_rotation n hn A v a t)
  change A.pos (orientedCycle n) (finSuccN n a v) t =
    finSuccN n a (A.pos (orientedCycle n) v t) at hp
  rw [hstart] at hp
  rw [hp, finZMod_succN]
  simp [a]

/-- Identical agents with simultaneous startup never meet from distinct cycle nodes. -/
theorem identical_agents_never_meet (n : ℕ) (hn : 0 < n) (A : MooreAgent S)
    (v w : Fin n) (hne : v ≠ w) :
    ∀ t, A.pos (orientedCycle n) v t ≠ A.pos (orientedCycle n) w t := by
  intro t hmeet
  have h := cycle_offset_invariant n hn A v w t
  rw [hmeet, sub_self] at h
  have heq : finZMod n w = finZMod n v := sub_eq_zero.mp h.symm
  exact hne ((finZMod_injective n hn heq).symm)

/-- A team of identical agents preserves exactly which pairs share a node. -/
theorem collision_partition_invariant {ι : Type*} (n : ℕ) (hn : 0 < n)
    (A : MooreAgent S) (start : ι → Fin n) (i j : ι) (t : ℕ) :
    A.pos (orientedCycle n) (start i) t = A.pos (orientedCycle n) (start j) t ↔
      start i = start j := by
  constructor
  · intro h
    by_contra hnstart
    exact identical_agents_never_meet n hn A _ _ hnstart t h
  · intro h; rw [h]

/-- The number of occupied nodes is invariant for any finite team of identical agents. -/
theorem occupied_node_count_preserved {ι : Type*} [Fintype ι] (n : ℕ) (hn : 0 < n)
    (A : MooreAgent S) (start : ι → Fin n) (t : ℕ) :
    (Finset.univ.image (fun i => A.pos (orientedCycle n) (start i) t)).card =
      (Finset.univ.image start).card := by
  have hinj : Function.Injective (fun v => A.pos (orientedCycle n) v t) := by
    intro v w h
    by_contra hvw
    exact identical_agents_never_meet n hn A v w hvw t h
  calc
    _ = ((Finset.univ.image start).image
        (fun v => A.pos (orientedCycle n) v t)).card := by rw [Finset.image_image]; rfl
    _ = _ := Finset.card_image_of_injective _ hinj

/-- A one-state clockwise walker, independent of the ring size. -/
def walker : MooreAgent Unit where
  init := ()
  lambda _ := 0
  delta _ _ _ := ()
  halt _ := false

/-- A one-state stationary agent. -/
def waiter : MooreAgent Unit where
  init := ()
  lambda _ := 0
  delta _ _ _ := ()
  halt _ := true

/-- The clockwise walker's actual execution visits successive cycle nodes forever. -/
theorem walker_run (n : ℕ) (v : Fin n) (t : ℕ) :
    walker.run (orientedCycle n) v t = (finSuccN n t v, ()) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [MooreAgent.run, ih]
      simp [MooreAgent.step, walker, orientedCycle, orientedCyclePort, finSuccN]

private theorem waiter_position (n : ℕ) (v : Fin n) (t : ℕ) :
    waiter.pos (orientedCycle n) v t = v := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [MooreAgent.pos, MooreAgent.run, MooreAgent.step, waiter] using ih

/-- A waiting/walking pair has exactly one meeting during its first lap, from any starts. -/
theorem waiting_walking_unique_meeting (n : ℕ) (hn : 0 < n) (v w : Fin n) :
    ∃! t : Fin n,
      walker.pos (orientedCycle n) v t.val = waiter.pos (orientedCycle n) w t.val := by
  have hinj : Function.Injective (fun t : Fin n => finSuccN n t.val v) := by
    intro a b h
    exact Fin.ext (finSuccN_injective n hn v a.val b.val a.isLt b.isLt h)
  have hsurj := Finite.surjective_of_injective hinj
  obtain ⟨t, ht⟩ := hsurj w
  refine ⟨t, ?_, ?_⟩
  · change walker.pos (orientedCycle n) v t.val = waiter.pos (orientedCycle n) w t.val
    rw [waiter_position]
    simpa [MooreAgent.pos, walker_run] using ht
  · intro s hs
    rw [waiter_position] at hs
    have hs' : finSuccN n s.val v = w := by
      simpa [MooreAgent.pos, walker_run] using hs
    exact hinj (hs'.trans ht.symm)

end MobilityMatters.Variants.Rendezvous.CycleSymmetry
