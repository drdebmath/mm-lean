module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Find
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic
public import MobilityMatters.Theorems.ExplorationKnownN

@[expose] public section

/-!
# Finite deterministic orbit: first-hit bound

Linkage (audit task 327): class (d), dead: no proof of a generated row uses it. Its only user
is `GraphAgentFiniteCoverage.lean`, itself class (d). Neither file is imported by
`MobilityMatters.lean`; both are listed in `scripts/unreachable_allowlist.txt`. No record of
`data/statement-catalogue.json` is linked to it.

A standalone prerequisite for finite-state execution arguments: if a deterministic
orbit ever reaches a predicate, its first hit occurs before the cardinality of the
state space. This is not an ASYNC scheduler inclusion, a source-result export, or a
proof of an exploration theorem. In particular a robot system must first supply an
appropriate finite state space and a deterministic transition before applying it.

Canonical formalization plan note (`docs/canonical-formalization-plan.md`, packets C2 "ring
structural consolidation" and C3 "exact source contracts and exports"): this does not close
C2 or C3, certify either
reviewed ring bridge, or resolve their source and execution-model gaps. The result
is independent of those bridges and makes no claim about fairness or coverage.
`firstHit_injective` and `exists_hit_lt_card` establish the finite-orbit fact;
`graphAgent_run_eq_iterate` and `graphAgent_halt_lt_configurations` apply it to the
existing Moore-agent model. The latter is conditional only on eventual halting and
bounds time by the number of node/state configurations. Here a step at a halting
state is stationary; an unavailable exit port also makes the configuration stationary,
but does not count as halting. The initial configuration is time zero. The graph
and agent are fixed throughout the deterministic run. `graphAgent_exploresWithStop_bounded`
strengthens an existing exploration-with-stop witness to a bounded witness, using
stationarity after halting; `orientedCycle_bounded_exploration` instantiates it with
an existing correct agent. The generic application does not establish eventual
halting or exploration without its hypothesis, source-model equivalence, or a survey
lower bound.
-/

namespace MobilityMatters.Theorems.FiniteDeterministicOrbit

/-- A deterministic orbit cannot revisit a state strictly before its first hit:
otherwise the suffix from the later occurrence would give an earlier hit. -/
theorem firstHit_injective {α : Type} (f : α → α) (x : α) (P : α → Prop)
    [DecidablePred P] (hex : ∃ t, P (f^[t] x)) :
    Function.Injective (fun t : Fin (Nat.find hex + 1) => f^[t.val] x) := by
  let h := Nat.find hex
  have hh : P (f^[h] x) := Nat.find_spec hex
  have hmin : ∀ t < h, ¬ P (f^[t] x) := fun t ht => Nat.find_min hex ht
  intro i j hij
  apply Fin.ext
  by_contra hne
  have earlier : ∀ a b : ℕ, a < b → b ≤ h → f^[a] x = f^[b] x → False := by
    intro a b hab hbh heq
    have hshift : f^[a + (h - b)] x = f^[h] x := by
      rw [Nat.add_comm a, Function.iterate_add_apply, heq,
        ← Function.iterate_add_apply, Nat.sub_add_cancel hbh]
    exact hmin (a + (h - b)) (by omega) (hshift ▸ hh)
  rcases lt_or_gt_of_ne hne with hijlt | hjilt
  · exact earlier i.val j.val hijlt (by omega) hij
  · exact earlier j.val i.val hjilt (by omega) hij.symm

/-- If a predicate is ever reached, some hit occurs at a time strictly smaller
than the number of states. No fairness or stopping hypothesis is needed. -/
theorem exists_hit_lt_card {α : Type} [Fintype α] (f : α → α) (x : α)
    (P : α → Prop) [DecidablePred P] (hex : ∃ t, P (f^[t] x)) :
    ∃ t < Fintype.card α, P (f^[t] x) := by
  have hc := Fintype.card_le_of_injective _ (firstHit_injective f x P hex)
  simp only [Fintype.card_fin] at hc
  exact ⟨Nat.find hex, by omega, Nat.find_spec hex⟩

/-- The graph-agent run is the orbit of its deterministic configuration step. -/
theorem graphAgent_run_eq_iterate {n : ℕ} {S : Type}
    (A : ExplorationKnownN.MooreAgent S) (G : ExplorationKnownN.PortGraph n)
    (v : Fin n) (t : ℕ) :
    A.run G v t = (A.step G)^[t] (v, A.init) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [ExplorationKnownN.MooreAgent.run, ih, Function.iterate_succ_apply']

/-- In the existing Moore-agent model, if a run ever enters a halting state, it
enters one at some time strictly less than `n * card S`. Time zero is allowed.
This counts complete configurations (node and state), not just agent states, and
assumes neither exploration nor a graph-class property. The conclusion asserts an
earlier hit, not that the particular witness in the hypothesis is bounded. -/
theorem graphAgent_halt_lt_configurations {n : ℕ} {S : Type} [Fintype S]
    (A : ExplorationKnownN.MooreAgent S) (G : ExplorationKnownN.PortGraph n)
    (v : Fin n) (hex : ∃ t, A.halt (A.st G v t) = true) :
    ∃ t < n * Fintype.card S, A.halt (A.st G v t) = true := by
  classical
  let P : Fin n × S → Prop := fun c => A.halt c.2 = true
  have hex' : ∃ t, P ((A.step G)^[t] (v, A.init)) := by
    obtain ⟨t, ht⟩ := hex
    exact ⟨t, by simpa [P, ExplorationKnownN.MooreAgent.st, graphAgent_run_eq_iterate] using ht⟩
  obtain ⟨t, ht, hp⟩ := exists_hit_lt_card (A.step G) (v, A.init) P hex'
  refine ⟨t, ?_, ?_⟩
  · simpa using ht
  · simpa [P, ExplorationKnownN.MooreAgent.st, graphAgent_run_eq_iterate] using hp

/-- Exploration with stop in the existing Moore-agent model has a bounded
witness from every start: by the first bounded halt, every node has already
been visited. This uses the model's stationary halting semantics. -/
theorem graphAgent_exploresWithStop_bounded {n : ℕ} {S : Type} [Fintype S]
    (A : ExplorationKnownN.MooreAgent S) (G : ExplorationKnownN.PortGraph n)
    (hex : ExplorationKnownN.ExploresWithStop A G) :
    ∀ v : Fin n, ∃ h < n * Fintype.card S,
      A.halt (A.st G v h) = true ∧
      ∀ w : Fin n, ∃ t ≤ h, A.pos G v t = w := by
  intro v
  obtain ⟨H, hH, hcover⟩ := hex v
  obtain ⟨h, hbound, hhalt⟩ := graphAgent_halt_lt_configurations A G v ⟨H, hH⟩
  refine ⟨h, hbound, hhalt, ?_⟩
  intro w
  obtain ⟨t, _, ht⟩ := hcover w
  by_cases hth : t ≤ h
  · exact ⟨t, hth, ht⟩
  · have hstable := ExplorationKnownN.MooreAgent.run_stable A G v
      (show A.halt (A.run G v h).2 = true from hhalt) (t - h)
    have hpos : A.pos G v t = A.pos G v h := by
      unfold ExplorationKnownN.MooreAgent.pos
      rw [← Nat.add_sub_of_le (by omega : h ≤ t), hstable]
    exact ⟨h, le_rfl, hpos.symm.trans ht⟩

/-- Nonvacuity: the bounded-witness theorem applies to the existing clockwise
agent on every oriented cycle with at least three nodes. -/
theorem orientedCycle_bounded_exploration (n : ℕ) (hn : 3 ≤ n) :
    ∀ v : Fin n, ∃ h < n * n,
      (ExplorationKnownN.clockwiseAgent n (by omega)).halt
        ((ExplorationKnownN.clockwiseAgent n (by omega)).st
          (ExplorationKnownN.orientedCycle n) v h) = true ∧
      ∀ w : Fin n, ∃ t ≤ h,
        (ExplorationKnownN.clockwiseAgent n (by omega)).pos
          (ExplorationKnownN.orientedCycle n) v t = w := by
  simpa using graphAgent_exploresWithStop_bounded
    (ExplorationKnownN.clockwiseAgent n (by omega)) (ExplorationKnownN.orientedCycle n)
    (ExplorationKnownN.orientedCycle_explored n hn)

end MobilityMatters.Theorems.FiniteDeterministicOrbit
