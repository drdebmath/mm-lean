module

public import MobilityMatters.Formalization.ObligationsRing
public import MobilityMatters.Theorems.RingStarts
public import MobilityMatters.Theorems.CrashTerminatingColours
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.RingAsyncPerpetual

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# The obligations of `exploration-luminous`: Library

Moved verbatim from `Survey/ExplorationLuminous/Proofs.lean` on 13 Nov 2026 (stage 3 of the
split of the graph-robot engine by assumption, `ownscratch/assumption-split-3/`), in the same
namespace, so every full name is unchanged; `Proofs.lean` imports this file.  This file holds
the content of the library that bears on the family's other rows, and the ring row that `ObligationsRing` settles (no generated model, no engine).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Proofs

open MobilityMatters.Formalization

/-! ## §6. The content of the library that bears on the other obligations -/

/-- **The content of the library for the family: three oblivious robots cannot explore a
ring perpetually** (`MobilityMatters.Theorems.RingOblivious.Hand.no_perpetual_exploration`,
the canonical hand theorem, specialized here to `n ≥ 10`).

This is an SSYNC impossibility for the oblivious part of the ASYNC-labelled open question.
`MobilityMatters.Formalization.ObligationsRing.oblivious_async_perpetual_answered` discharges
the proposition only in the historical SSYNC model, with three robots and rings of at least
ten nodes. Neither this wrapper nor that discharge formalizes a transfer to the native ASYNC
model or proves a result for luminous algorithms. -/
theorem ring_oblivious_library_content {n : ℕ} (hn : 10 ≤ n)
    (A : MobilityMatters.Theorems.RingOblivious.Algo)
    (c₀ : MobilityMatters.Theorems.RingOblivious.Config n) :
    ∃ e : MobilityMatters.Theorems.RingOblivious.Execution A c₀,
      ¬ MobilityMatters.Theorems.RingOblivious.ExploresPerpetually e :=
  MobilityMatters.Theorems.RingOblivious.Hand.no_perpetual_exploration (by omega) A c₀

/-- **The content of the library for the family: `f + 2` oblivious robots cannot explore a
ring perpetually when up to `f` of them may crash** -- two colours are needed
(`MobilityMatters.Theorems.RingCrash.no_perpetual_exploration`).

This is the lower bound of the open question of the variant "Rings, FSYNC, perpetual, up to
`f` crashes" (*with `f + 2` robots, how many colours are necessary?*): the colour complexity
of that variant is at least two.  It is discharged by
`MobilityMatters.Formalization.ObligationsRing.crash_colour_complexity_at_least_two_vacuous`,
in the model of the library. -/
theorem ring_crash_library_content (f : ℕ) {n : ℕ} (hn : 10 * (f + 2) ≤ n)
    (A : MobilityMatters.Theorems.RingOblivious.Algo)
    (c₀ : MobilityMatters.Theorems.RingCrash.Config n f) :
    ∃ C : Finset (Fin (f + 2)), C.card ≤ f ∧
      ∃ e : MobilityMatters.Theorems.RingCrash.Execution A C c₀,
        ¬ MobilityMatters.Theorems.RingCrash.ExploresPerpetually e :=
  MobilityMatters.Theorems.RingCrash.no_perpetual_exploration f hn A c₀

/-- **The library's fixed-pattern crash-termination obstruction:** for every `f`, no
uniform two-colour algorithm and initial pattern for `f + 2` robots solves the formal
task on all sufficiently large rings when `φ = 1`. This wrapper applies
`MobilityMatters.Theorems.RingCrashTerminating.not_solves` directly. That theorem
allows arbitrary colour types and finite visibility radii; this wrapper specializes both.

The formal task is deliberately weaker than full crash-tolerant terminating exploration:
it requires termination in fault-free runs and coverage under the allowed common-time
crashes. The initial integer pattern is fixed independently of the ring size. The survey
data has no generated variant combining faults and termination, so this is not a generated
obligation discharge. `crash_terminating_answered` is a separate specialization to `f = 1`,
not the proof of this wrapper. A matching upper bound, smaller-team reductions, and any
source-model or ASYNC bridge are separate claims. -/
theorem ring_crash_terminating_library_content (f : ℕ)
    (A : MobilityMatters.Theorems.RingCrashTerminating.Algo (Fin 2))
    (P : MobilityMatters.Theorems.RingCrashTerminating.Config ℤ (Fin 2) (f + 2)) :
    ¬ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        MobilityMatters.Theorems.RingCrashTerminating.Solves A 1 f n P :=
  MobilityMatters.Theorems.RingCrashTerminating.not_solves f 1 A P

/-- **The content of the library for the family: the necessity of the characterisation of
the starts of the terminating exploration of a ring**
(`MobilityMatters.Theorems.RingStarts.not_solvable_separated`).

Three robots that stand on a separated configuration -- no two of them on the same node, no
two of them on neighbouring nodes, and no *sandwiched* robot -- do not solve the terminating
exploration of a ring of at least nine nodes, whatever the algorithm and whatever the number
of colours.  This is the "only if" direction of the characterisation asked for by the open
question of the variant "Rings, FSYNC, terminating, φ = 1"; the generated model does not
host it, since the model asks for an algorithm that meets the goal in every instance, and
the theorem is about the algorithms that start from a separated configuration. -/
theorem ring_starts_library_content {n : ℕ} (hn : 9 ≤ n)
    (A : MobilityMatters.Theorems.RingStarts.Algo (Fin 3))
    (c₀ : MobilityMatters.Theorems.RingStarts.Cfg n (Fin 3))
    (hsep : ∀ i j : Fin 3, i ≠ j → (c₀ i).1 ≠ (c₀ j).1 ∧ (c₀ i).1 + 1 ≠ (c₀ j).1 ∧
      (c₀ i).1 - 1 ≠ (c₀ j).1)
    (hsand : ¬ ∃ i j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ (c₀ j).1 = (c₀ i).1 + 2 ∧
      (c₀ k).1 = (c₀ i).1 - 2) :
    ∃ e : MobilityMatters.Theorems.RingStarts.Execution A c₀,
      ¬ MobilityMatters.Theorems.RingStarts.TerminatingExploration e :=
  MobilityMatters.Theorems.RingStarts.not_solvable_separated hn A c₀ hsep hsand

/-- **The ingredient of the colour bound of the crash-tolerant terminating exploration**:
the pigeonhole of `MobilityMatters.Theorems.CrashTerminatingColours.pigeonhole_side` --
when the `f + 3` robots are split by a gap into two non-empty sides and `2 κ + 1 ≤ f + 3`,
one of the two sides carries two robots of the same colour.

This is Step 4 of the report `proof/crash-terminating-colours.md`, the ingredient of
Theorem C of that report; the theorem itself is **not** formalised. -/
theorem crash_terminating_colours_ingredient {κ k : ℕ} (h : 2 * κ + 1 ≤ k)
    (c : Fin k → Fin κ) (L R : Finset (Fin k)) (hcard : L.card + R.card = k)
    (hL : L.Nonempty) (hR : R.Nonempty) :
    (∃ i j : Fin k, i ∈ L ∧ j ∈ L ∧ i ≠ j ∧ c i = c j) ∨
      (∃ i j : Fin k, i ∈ R ∧ j ∈ R ∧ i ≠ j ∧ c i = c j) :=
  MobilityMatters.Theorems.CrashTerminatingColours.pigeonhole_side h c L R hcard hL hR

/-! ## §7. The ring rows that `ObligationsRing` settles are not disturbed -/

/-- **The open question of the variant "Rings, ASYNC, perpetual, φ = 1"** (*can three
oblivious robots explore a ring perpetually, or are two colours necessary?*) is answered in
the negative by `MobilityMatters.Formalization.ObligationsRing`.

The row of that obligation in `verify/survey/exploration-luminous.md` is the one of
`ObligationsRing`; this file does not disturb it. -/
theorem open_ring_async_perpetual_settled :
    Claims.exploration_luminous.open_ring_async_perpetual_exploration_luminous_0
      MobilityMatters.Formalization.ObligationsRing.obliviousAsyncPerpetualModel rfl :=
  MobilityMatters.Formalization.ObligationsRing.oblivious_async_perpetual_answered

end MobilityMatters.Survey.ExplorationLuminous.Proofs
