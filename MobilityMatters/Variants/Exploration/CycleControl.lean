module

public import MobilityMatters.Variants.Exploration.Stop

@[expose] public section

/-!
# Circumference-independent control on oriented cycles

Survey linkage (audit of hub task 333, 22 Nov 2026): class (c), results in the `MooreAgent` model of `Variants/Exploration/Stop.lean` (which it imports); no file uses it and no generated row is proved through it. Catalogue records `exploration/stop/lower_bound/Dieudonne2012Tokens#6d9ac0b8a9983c5271d9835c80f5181db5c13652dd442b99250384ed028c9579` and `exploration/stop/lower_bound/Dieudonne2012Tokens#36ba05b886770dd0f4f40202aac4a0308147f7d67b755010fdbc28b9155bceb7`, rows `Claims.exploration.obligation_lb_Dieudonne2012Tokens_stop_0` and `_stop_1`; these are proved natively over the generated model in `Survey/Exploration/Proofs.lean`, without this file. Unreachable from the root (allowlisted).

Dieudonné–Pelc 2012, pp. 467–468, use the identical local observations on oriented cycles to
show that no one deterministic agent explores all cycle sizes with stop.  This module exposes
that finite-prefix argument and some operational facts about cycle runs.  All statements use
the arbitrary-state `MooreAgent` model in `ExplorationKnownN`; no finite-state assumption is
needed unless explicitly stated.  These are consequences of the source-level model, not a new
literature claim.

| source / proof step | Lean declarations | status |
|---|---|---|
| Dieudonné–Pelc 2012, p.468, common control and halt times | `halt_status_independent`, `halts_on_cycle_iff`, `least_halt_time_equal`, `other_cycle_stationary` | PROVED |
| Same finite-prefix obstruction, explicit sizes | `halt_time_forces_large_cycle_failure`, `infinitely_many_cycle_sizes_fail`, `explorer_has_explicit_larger_counterexample` | PROVED |
| ExplorationKnownN report §2, transition lower bound | `terminating_cycle_needs_n_sub_one_moves` | PROVED |
| Operational autonomous-control support | `controlStates_add`, `controlStates_repeat_propagates`, `controlStates_period_from_repeat`, `controlStates_stable_after_halt`, `no_repeat_straddles_first_halt` | PROVED |
| Operational state-equivalence transport | `encodeAgent_step`, `encodeAgent_run`, `encodeAgent_pos`, `encodeAgent_halt_at`, `encodeAgent_explores_iff` | PROVED |
| ExplorationKnownN report §4.1, exact counter execution | `clockwise_first_halt_time`, `clockwise_prefix_no_repeat`, `clockwise_prefix_card`, `clockwise_run_all_times`, `clockwise_visited_prefix` | PROVED |

The state-renaming and autonomous-control rows are support results, not additional results
attributed to the paper. The existing `Stop.no_uniform_cycle_explorer` headline is reused
rather than restated. No bridge from this model to the generated model is proved (see `Stop`); the
generated rows are proved natively in `Survey/Exploration/Proofs.lean`.
-/

namespace MobilityMatters.Variants.Exploration.CycleControl

open MobilityMatters.Theorems.ExplorationKnownN
open MobilityMatters.Variants.Exploration.Stop

variable {S : Type}

/-- Halt status at a fixed time is independent of the cycle size and start node. -/
theorem halt_status_independent (A : MooreAgent S) {n m : ℕ}
    (v : Fin n) (w : Fin m) (t : ℕ) :
    A.halt (A.st (orientedCycle n) v t) = A.halt (A.st (orientedCycle m) w t) := by
  rw [run_state_is_circumference_independent, run_state_is_circumference_independent]

/-- Existence of a halting time on a cycle is independent of the circumference. -/
theorem halts_on_cycle_iff (A : MooreAgent S) {n m : ℕ}
    (v : Fin n) (w : Fin m) :
    (∃ t, A.halt (A.st (orientedCycle n) v t) = true) ↔
    (∃ t, A.halt (A.st (orientedCycle m) w t) = true) := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, (halt_status_independent A v w t).symm.trans ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, (halt_status_independent A v w t).trans ht⟩

/-- The least halting time, whenever it exists, is the same on every oriented cycle. -/
theorem least_halt_time_equal (A : MooreAgent S) {n m : ℕ}
    (v : Fin n) (w : Fin m) (hn : ∃ t, A.halt (A.st (orientedCycle n) v t) = true) :
    Nat.find hn = Nat.find (halts_on_cycle_iff A v w |>.mp hn) := by
  apply le_antisymm
  · apply Nat.find_min'
    rw [halt_status_independent A v w]
    exact Nat.find_spec (halts_on_cycle_iff A v w |>.mp hn)
  · apply Nat.find_min'
    rw [← halt_status_independent A v w]
    exact Nat.find_spec hn

/-- Once a state is halting at a given time on one cycle, the run on any other cycle is
stationary from that same time. -/
theorem other_cycle_stationary (A : MooreAgent S) {n m : ℕ}
    (v : Fin n) (w : Fin m) {t : ℕ}
    (h : A.halt (A.st (orientedCycle n) v t) = true) :
    ∀ k, A.run (orientedCycle m) w (t + k) = A.run (orientedCycle m) w t := by
  apply MooreAgent.run_stable
  exact (halt_status_independent A v w t).symm.trans h

/-- A halting time `T` on one oriented cycle precludes exploration with stop on every larger
cycle. A run of `T` transitions can visit at most `T + 1` nodes, and after time `T` it is
stationary. -/
theorem halt_time_forces_large_cycle_failure (A : MooreAgent S) {m : ℕ}
    (v : Fin m) (T : ℕ) (hhalt : A.halt (A.st (orientedCycle m) v T) = true) :
    ∀ n, T + 1 < n → ¬ ExploresWithStop A (orientedCycle n) := by
  intro n hn hex
  let w : Fin n := ⟨0, by omega⟩
  have hhaltN : A.halt (A.st (orientedCycle n) w T) = true :=
    (halt_status_independent A v w T).symm.trans hhalt
  obtain ⟨h, hh, cover⟩ := hex w
  have hstable : ∀ t, T ≤ t → A.run (orientedCycle n) w t = A.run (orientedCycle n) w T := by
    intro t ht
    have hs := MooreAgent.run_stable A (orientedCycle n) w hhaltN (t - T)
    rwa [Nat.add_sub_of_le ht] at hs
  have hcover : Function.Surjective (A.pos (orientedCycle n) w) := by
    intro x
    obtain ⟨t, _, hp⟩ := cover x
    exact ⟨t, hp⟩
  have hstablePos : ∀ t, T ≤ t → A.pos (orientedCycle n) w t = A.pos (orientedCycle n) w T :=
    fun t ht => congrArg Prod.fst (hstable t ht)
  have hcard := MobilityMatters.Common.FiniteTrace.card_le_of_stable_of_surjective
    (A.pos (orientedCycle n) w) T hstablePos hcover
  have hncard : Fintype.card (Fin n) = n := Fintype.card_fin n
  omega

/-- If an arbitrary-state agent halts on one oriented cycle, there are infinitely many cycle
sizes it cannot explore with stop. -/
theorem infinitely_many_cycle_sizes_fail (A : MooreAgent S) {m : ℕ}
    (v : Fin m) (T : ℕ) (hhalt : A.halt (A.st (orientedCycle m) v T) = true) :
    ∀ B, ∃ n, B ≤ n ∧ ¬ ExploresWithStop A (orientedCycle n) := by
  intro B
  refine ⟨max B (T + 2), le_max_left _ _, ?_⟩
  apply halt_time_forces_large_cycle_failure A v T hhalt
  omega

/-- If an agent explores with stop the oriented `n`-cycle from a start node, its halting time
there is at least `n - 1`. -/
theorem terminating_cycle_needs_n_sub_one_moves {n : ℕ} (hn : 1 ≤ n)
    (A : MooreAgent S) (v : Fin n) (T : ℕ)
    (h : A.halt (A.st (orientedCycle n) v T) = true ∧
      ∀ x : Fin n, ∃ t ≤ T, A.pos (orientedCycle n) v t = x) :
    n - 1 ≤ T := by
  have hcover : Function.Surjective (A.pos (orientedCycle n) v) := by
    intro x
    obtain ⟨t, _, hp⟩ := h.2 x
    exact ⟨t, hp⟩
  have hstable : ∀ t, T ≤ t → A.pos (orientedCycle n) v t = A.pos (orientedCycle n) v T := by
    intro t ht
    have hs := MooreAgent.run_stable A (orientedCycle n) v h.1 (t - T)
    have hsum : T + (t - T) = t := by omega
    rw [← hsum]
    exact congrArg Prod.fst hs
  have hcard := MobilityMatters.Common.FiniteTrace.card_le_of_stable_of_surjective
    (A.pos (orientedCycle n) v) T hstable hcover
  have hcardN : Fintype.card (Fin n) = n := Fintype.card_fin n
  omega

/-- Restarting the autonomous control sequence at time `a` gives the same states as starting
from its state at `a`. -/
theorem controlStates_add (A : MooreAgent S) (a b : ℕ) :
    controlStates A (a + b) =
      (Nat.iterate (controlStep A) b) (controlStates A a) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, controlStates]
    rw [ih]
    simp [Function.iterate_succ_apply']

/-- Equality of states at two times propagates to all later offsets in the control sequence. -/
theorem controlStates_repeat_propagates (A : MooreAgent S) (a b k : ℕ)
    (h : controlStates A a = controlStates A b) :
    controlStates A (a + k) = controlStates A (b + k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by omega,
        show b + (k + 1) = (b + k) + 1 by omega,
        controlStates, controlStates, ih]

/-- Equality of control states at times `a < b` makes the later control sequence periodic
from time `a` with period `b - a`. -/
theorem controlStates_period_from_repeat (A : MooreAgent S) {a b t : ℕ}
    (hab : a < b) (h : controlStates A a = controlStates A b) (hbt : b ≤ t) :
    controlStates A (t - (b - a)) = controlStates A t := by
  have hprop := controlStates_repeat_propagates A a b (t - b) h
  have hb : b + (t - b) = t := by omega
  have ha : a + (t - b) = t - (b - a) := by omega
  rw [hb, ha] at hprop
  exact hprop

/-- Re-indexing an agent's states by an equivalence preserves its dynamics. -/
def encodeAgent {T : Type} (e : S ≃ T) (A : MooreAgent S) : MooreAgent T where
  init := e A.init
  lambda := fun s => A.lambda (e.symm s)
  delta := fun s p d => e (A.delta (e.symm s) p d)
  halt := fun s => A.halt (e.symm s)

/-- State renaming commutes with one graph transition, including halt and invalid-port cases. -/
theorem encodeAgent_step {T : Type} (e : S ≃ T) (A : MooreAgent S) {n : ℕ}
    (G : PortGraph n) (c : Fin n × S) :
    (encodeAgent e A).step G (c.1, e c.2) =
      ((A.step G c).1, e (A.step G c).2) := by
  rcases c with ⟨v, s⟩
  by_cases hh : A.halt s = true
  · simp [MooreAgent.step, encodeAgent, hh]
  · have hf : A.halt s = false := bool_ne_true_eq_false hh
    cases hport : G.port v (A.lambda s) <;>
      simp [MooreAgent.step, encodeAgent, hf, hport]

/-- The encoded run is exactly the original run with its state renamed. -/
theorem encodeAgent_run {T : Type} (e : S ≃ T) (A : MooreAgent S) {n : ℕ}
    (G : PortGraph n) (v : Fin n) (t : ℕ) :
    (encodeAgent e A).run G v t = ((A.run G v t).1, e (A.run G v t).2) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (encodeAgent e A).step G ((encodeAgent e A).run G v t) = _
    rw [ih, encodeAgent_step]
    rfl

/-- Renaming states leaves the node visited at each time unchanged. -/
theorem encodeAgent_pos {T : Type} (e : S ≃ T) (A : MooreAgent S) {n : ℕ}
    (G : PortGraph n) (v : Fin n) (t : ℕ) :
    (encodeAgent e A).pos G v t = A.pos G v t := by
  rw [MobilityMatters.Theorems.ExplorationKnownN.MooreAgent.pos,
      encodeAgent_run]
  rfl

/-- State renaming preserves the halt observation at each time. -/
theorem encodeAgent_halt_at {T : Type} (e : S ≃ T) (A : MooreAgent S) {n : ℕ}
    (G : PortGraph n) (v : Fin n) (t : ℕ) :
    (encodeAgent e A).halt ((encodeAgent e A).st G v t) =
      A.halt (A.st G v t) := by
  rw [MobilityMatters.Theorems.ExplorationKnownN.MooreAgent.st,
      MobilityMatters.Theorems.ExplorationKnownN.MooreAgent.st, encodeAgent_run]
  simp [encodeAgent]

/-- Renaming states preserves and reflects termination on every instance. -/
theorem encodeAgent_explores_iff {T : Type} (e : S ≃ T) (A : MooreAgent S) {n : ℕ}
    (G : PortGraph n) :
    ExploresWithStop (encodeAgent e A) G ↔ ExploresWithStop A G := by
  constructor <;> intro h v
  · obtain ⟨t, ht, hv⟩ := h v
    refine ⟨t, ?_, ?_⟩
    · exact (encodeAgent_halt_at e A G v t).symm.trans ht
    · intro w
      obtain ⟨k, hk, hp⟩ := hv w
      exact ⟨k, hk, by simpa [encodeAgent_pos] using hp⟩
  · obtain ⟨t, ht, hv⟩ := h v
    refine ⟨t, ?_, ?_⟩
    · exact (encodeAgent_halt_at e A G v t).trans ht
    · intro w
      obtain ⟨k, hk, hp⟩ := hv w
      exact ⟨k, hk, by simpa [encodeAgent_pos] using hp⟩

/-- The known-size clockwise witness first halts exactly after `n - 1` transitions. -/
theorem clockwise_first_halt_time (n : ℕ) (hn : 3 ≤ n) (v : Fin n) :
    (clockwiseAgent n (by omega)).halt
      ((clockwiseAgent n (by omega)).run (orientedCycle n) v (n - 1)).2 = true ∧
    ∀ t, t < n - 1 →
      (clockwiseAgent n (by omega)).halt
        ((clockwiseAgent n (by omega)).run (orientedCycle n) v t).2 = false := by
  constructor
  · rw [clockwiseAgent_run n (by omega) v (n - 1) (by omega)]
    simp [clockwiseAgent]
  · intro t ht
    rw [clockwiseAgent_run n (by omega) v t (by omega)]
    simp [clockwiseAgent]
    omega

/-- Before its first halt, the clockwise witness visits distinct nodes at distinct times. -/
theorem clockwise_prefix_no_repeat (n : ℕ) (hn : 3 ≤ n) (v : Fin n)
    {t t' : ℕ} (ht : t < n) (ht' : t' < n)
    (h : (clockwiseAgent n (by omega)).pos (orientedCycle n) v t =
      (clockwiseAgent n (by omega)).pos (orientedCycle n) v t') : t = t' := by
  have hr := clockwiseAgent_run n (by omega) v t (by omega)
  have hr' := clockwiseAgent_run n (by omega) v t' (by omega)
  have hp : finSuccN n t v = finSuccN n t' v := by
    simpa [MooreAgent.pos, hr, hr'] using h
  exact finSuccN_injective n (by omega) v t t' ht ht' hp

/-- The clockwise witness visits exactly `t + 1` distinct nodes through time `t`, for each
`t < n`; its explored prefix is therefore sharp. -/
theorem clockwise_prefix_card (n : ℕ) (hn : 3 ≤ n) (v : Fin n) (t : ℕ) (ht : t < n) :
    ((Finset.range (t + 1)).image
      ((clockwiseAgent n (by omega)).pos (orientedCycle n) v)).card = t + 1 := by
  calc
    _ = (Finset.range (t + 1)).card := by
      apply Finset.card_image_iff.mpr
      intro a ha b hb hab
      have ha' : a < n := by have h := Finset.mem_range.mp ha; omega
      have hb' : b < n := by have h := Finset.mem_range.mp hb; omega
      exact clockwise_prefix_no_repeat n hn v ha' hb' hab
    _ = t + 1 := Finset.card_range (t + 1)


/-- If an agent explores one oriented cycle with stop, the finite-prefix obstruction produces
an explicit larger cycle on which it fails. -/
theorem explorer_has_explicit_larger_counterexample (A : MooreAgent S) {m : ℕ}
    (v : Fin m) (hex : ExploresWithStop A (orientedCycle m)) :
    ∃ T, ∃ n, T + 1 < n ∧ ¬ ExploresWithStop A (orientedCycle n) := by
  obtain ⟨T, hhalt, _⟩ := hex v
  refine ⟨T, T + 2, by omega, ?_⟩
  exact halt_time_forces_large_cycle_failure A v T hhalt (T + 2) (by omega)

/-- A halting state of the autonomous control sequence remains fixed at every later time. -/
theorem controlStates_stable_after_halt (A : MooreAgent S) {t : ℕ}
    (h : A.halt (controlStates A t) = true) (k : ℕ) :
    controlStates A (t + k) = controlStates A t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show t + (k + 1) = (t + k) + 1 by omega, controlStates, ih]
    simp [controlStep, h]

/-- The exact run of the known-size clockwise agent at arbitrary times: it advances up to
`n - 1` and retains both that node and the terminal counter state thereafter. -/
theorem clockwise_run_all_times (n : ℕ) (hn : 3 ≤ n) (v : Fin n) (t : ℕ) :
    (clockwiseAgent n (by omega)).run (orientedCycle n) v t =
      (finSuccN n (min t (n - 1)) v, ⟨min t (n - 1), by omega⟩) := by
  by_cases ht : t ≤ n - 1
  · simpa [Nat.min_eq_left ht] using clockwiseAgent_run n (by omega) v t ht
  · have hhalt := (clockwise_first_halt_time n hn v).1
    have hs := MooreAgent.run_stable (clockwiseAgent n (by omega))
      (orientedCycle n) v hhalt (t - (n - 1))
    rw [show n - 1 + (t - (n - 1)) = t by omega] at hs
    rw [hs, clockwiseAgent_run n (by omega) v (n - 1) (by omega)]
    simp [Nat.min_eq_right (by omega : n - 1 ≤ t)]

/-- The clockwise agent's visited prefix contains a node exactly when that node is one of
its first `min (t + 1) n` clockwise successors. -/
theorem clockwise_visited_prefix (n : ℕ) (hn : 3 ≤ n) (v w : Fin n) (t : ℕ) :
    (∃ k ≤ t, (clockwiseAgent n (by omega)).pos (orientedCycle n) v k = w) ↔
      ∃ k < min (t + 1) n, finSuccN n k v = w := by
  constructor
  · rintro ⟨k, hk, hp⟩
    refine ⟨min k (n - 1), by omega, ?_⟩
    simpa [MooreAgent.pos, clockwise_run_all_times n hn v k] using hp
  · rintro ⟨k, hk, hp⟩
    refine ⟨k, by omega, ?_⟩
    rw [MooreAgent.pos, clockwiseAgent_run n (by omega) v k (by omega)]
    exact hp

/-- No two control states at distinct times up to the first halt are equal: a repeat
would propagate a halting state to an earlier time. -/
theorem no_repeat_straddles_first_halt (A : MooreAgent S) (h : ∃ t,
    A.halt (controlStates A t) = true) {a b : ℕ} (hab : a < b)
    (hrep : controlStates A a = controlStates A b)
    (ha : a < Nat.find h) (hb : b ≤ Nat.find h) : False := by
  have hper := controlStates_period_from_repeat A hab hrep hb
  have hfirst := Nat.find_spec h
  have hlt : Nat.find h - (b - a) < Nat.find h := by omega
  have hhaltA : A.halt (controlStates A (Nat.find h - (b - a))) = true := by
    rw [hper]
    exact hfirst
  exact (Nat.find_min h hlt) hhaltA

end MobilityMatters.Variants.Exploration.CycleControl
