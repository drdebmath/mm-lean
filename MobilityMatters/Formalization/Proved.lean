module

public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Theorems.RingObliviousHand
public import MobilityMatters.Theorems.RingCrash
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.RingFsyncPerpetualCrash
public import MobilityMatters.Formalization.Claims.ObliviousExploration.RingExclusivePerpetual

@[expose] public section

/-!
# The first proofs of the survey's obligations

`MobilityMatters.Formalization.Claims` states, for every problem of the survey, the results,
the lower bounds, the optimality claims and the open questions as propositions over a model of
the family, each under the assumptions of its own variant.  This file proves the first of them.

The historical `ringModel` uses the one-hop exact-count SSYNC model of
`RingOblivious.lean`, restricted to `n ≥ 10`. Its impossibility is derived from the canonical
hand proof `RingOblivious.Hand.no_perpetual_exploration` (which covers `n ≥ 7`).

**Not a source refutation.** Blin's and Bérard's exclusive-perpetual protocols use full
visibility, not this myopic view. Bérard's recorded positive claim also restricts sizes to
`n ≥ 10`, `3 ∤ n` and starts to tower-free configurations. Matching assumption labels do not
bridge these models. The scoped negation below and its compatibility alias receive no credit
as a refutation of that source result; its survey row remains `STATED ONLY`.
-/

namespace MobilityMatters.Formalization.Proved

open MobilityMatters.Formalization
open MobilityMatters.Theorems.RingOblivious
open MobilityMatters.Theorems.RingCrash

/-- Historical **myopic SSYNC** model: three oblivious robots, one-hop exact-count views,
arbitrary starts (towers allowed), `n ≥ 10`, and adversarial orientations per activation.
The goal is node recurrence, not per-robot exclusive exploration. Zero time is legacy metadata,
not a proved runtime bound. The generated full-visibility variant's assumption labels are kept
for compatibility only: this is not a faithful model of the Blin/Bérard source protocols. -/
def ringModel : Model where
  assumptions := Claims.oblivious_exploration.assumptions_ring_exclusive_perpetual
  World := Σ n : {m : ℕ // 10 ≤ m}, Config n.1
  Algo := Algo
  goal A w := ∀ e : Execution A w.2, ExploresPerpetually e
  Solves A w := ∀ e : Execution A w.2, ExploresPerpetually e
  team _ := 3
  size w := w.1.1
  edges w := w.1.1
  degree _ := 2
  agents _ := 3
  colours _ := 0
  bits _ _ := 0
  time _ _ := 0

/-- Model-level corollary of the canonical seven-node hand proof. This is a myopic
impossibility, not a bridge to a full-visibility source result. -/
theorem no_myopic_three_algorithm_solves (A : ringModel.Algo) (w : ringModel.World) :
    ¬ ringModel.Solves A w := by
  obtain ⟨e, hnot⟩ := Hand.no_perpetual_exploration (by have := w.1.2; omega) A w.2
  exact fun hsol => hnot (hsol e)

/-- Negation of the Bérard-shaped generated proposition **only in the historical myopic
`ringModel`**. It does not refute Bérard's full-visibility corrected protocol. -/
theorem myopic_berard_claim_negated :
    ¬ Claims.oblivious_exploration.obligation_Berard2016Formal_ring_exclusive_perpetual_1 ringModel rfl := by
  intro h
  obtain ⟨A, C, ⟨w₀, ⟨-, hT⟩, -⟩, -, -, -, hsol⟩ := h
  exact no_myopic_three_algorithm_solves A ⟨⟨10, by decide⟩, fun _ => 0⟩
    (hsol _ ⟨⟨trivial, hT⟩, by decide⟩)

/-- Compatibility alias for `myopic_berard_claim_negated`; not an independent result or a
full-visibility source refutation. -/
alias no_three_oblivious_explore_a_ring := myopic_berard_claim_negated

/-- **The model of the crash-tolerant ring family**, for the survey's variant "Rings,
FSYNC, perpetual, up to `f` crashes" of the problem "Exploration by luminous robots": a ring
of `n >= 10 (f + 2)` nodes, `f + 2` robots with **no lights**, of which up to `f` may crash,
and the adversary choosing the orientations.  The goal is perpetual exploration: every node
is occupied infinitely often. -/
def crashModel (f : ℕ) : Model where
  assumptions := Claims.exploration_luminous.assumptions_ring_fsync_perpetual_crash
  World := Σ n : {m : ℕ // 10 * (f + 2) ≤ m}, Config n.1 f
  Algo := Algo
  goal A w := ∀ C : Finset (Fin (f + 2)), C.card ≤ f →
    ∀ e : Execution A C w.2, ExploresPerpetually e
  Solves A w := ∀ C : Finset (Fin (f + 2)), C.card ≤ f →
    ∀ e : Execution A C w.2, ExploresPerpetually e
  team _ := f + 2
  size w := w.1.1
  edges w := w.1.1
  degree _ := 2
  agents _ := f + 2
  colours _ := 1
  bits _ _ := 0
  time _ _ := 0

/-- **With `f + 2` robots, one colour does not suffice for crash-tolerant perpetual ring
exploration.**  This is a partial answer to the survey's open question ("with `f + 2` robots
under FSYNC, how many colours are necessary for crash-tolerant perpetual ring exploration?"):
the answer is at least two, for every `f`.  The assumptions are the survey's, and the goal is
the survey's: every node of the ring is occupied infinitely often, with up to `f` crashes. -/
theorem crash_tolerant_ring_needs_two_colours (f : ℕ) :
    NeedsWith (crashModel f) (Bound.atMost (fun _ => f + 2)) (Bound.atMost (fun _ => 1))
      (fun alg _ => (crashModel f).colours alg) 2 := by
  intro alg hag hac w hadm hcol
  obtain ⟨⟨n, hn⟩, c₀⟩ := w
  obtain ⟨C, hC, e, hnot⟩ :=
    MobilityMatters.Theorems.RingCrash.no_perpetual_exploration f hn alg c₀
  intro hsol
  have hsol' : ∀ C : Finset (Fin (f + 2)), C.card ≤ f →
      ∀ e : Execution alg C c₀, ExploresPerpetually e := by
    intro C hC e
    exact hsol C hC e
  exact hnot (hsol' C hC e)

end MobilityMatters.Formalization.Proved
