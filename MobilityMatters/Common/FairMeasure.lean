module

public import MobilityMatters.Common.Schedule

@[expose] public section

/-!
# Progress under fairness with a well-founded measure

A generic convergence principle for round-based systems: a measure into a well-founded order that
never increases along a round, together with a *witness* robot whose activation makes the measure
drop, forces every fair execution into an absorbing goal.

| Source item | Lean declaration | Status |
|---|---|---|
| Lane F, non-increasing sequences in a well-founded order are eventually constant | `eventually_constant_of_antitone` | proved |
| Lane F, progress under fairness | `fair_measure_reaches_goal` | proved |

The first statement is given in the brief for a preorder; it is false there (two distinct
elements that are below each other make `<` empty, hence well-founded, while the alternating
sequence is non-increasing and never constant), so it is stated for a partial order, which is all
the second theorem needs.
-/

namespace MobilityMatters.Schedule

/-- A non-increasing sequence in a well-founded partial order is eventually constant. -/
theorem eventually_constant_of_antitone {α : Type*} [PartialOrder α] [WellFoundedLT α]
    (f : ℕ → α) (hf : ∀ t, f (t + 1) ≤ f t) : ∃ T, ∀ t ≥ T, f t = f T := by
  have hanti : Antitone f := antitone_nat_of_succ_le hf
  obtain ⟨a, ⟨T, rfl⟩, hmin⟩ :=
    (wellFounded_lt (α := α)).has_min (Set.range f) (Set.range_nonempty f)
  refine ⟨T, fun t ht => ?_⟩
  have hle : f t ≤ f T := hanti ht
  have hnlt : ¬ f t < f T := hmin (f t) ⟨t, rfl⟩
  by_contra hne
  exact hnlt (lt_of_le_of_ne hle hne)

/-- **Progress under fairness.** A round-based system with a state invariant `Inv`, a goal `Goal`
that is absorbing, a measure `μ` into a well-founded linear order that never increases along a
round, and a *witness* predicate `W c i` ("the activation of robot `i` in the configuration `c`
makes progress") that exists outside the goal, is kept by rounds that leave the measure unchanged,
and makes the measure drop when its robot is active: under a fair schedule, every execution reaches
the goal and stays there. -/
theorem fair_measure_reaches_goal {n : ℕ} {S : Type*} {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (σ : RoundSchedule (Fin n)) (hfair : σ.Fair)
    (Step : ℕ → S → S → Prop) (cfg : ℕ → S) (hstep : ∀ t, Step t (cfg t) (cfg (t + 1)))
    (Inv Goal : S → Prop) (μ : S → α) (W : S → Fin n → Prop)
    (hinv : ∀ t c c', Inv c → Step t c c' → Inv c')
    (hgoal : ∀ t c c', Goal c → Step t c c' → Goal c')
    (hmono : ∀ t c c', Inv c → Step t c c' → μ c' ≤ μ c)
    (hex : ∀ c, Inv c → ¬ Goal c → ∃ i, W c i)
    (hstable : ∀ t c c' i, Inv c → W c i → Step t c c' → μ c' = μ c → W c' i)
    (hprog : ∀ t c c' i, Inv c → W c i → i ∈ σ t → Step t c c' → μ c' < μ c)
    (h0 : Inv (cfg 0)) : ∃ T, ∀ t ≥ T, Goal (cfg t) := by
  -- The invariant holds along the whole execution.
  have hInv : ∀ t, Inv (cfg t) := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih => exact hinv t _ _ ih (hstep t)
  -- The measure is non-increasing, hence eventually constant.
  have hdec : ∀ t, μ (cfg (t + 1)) ≤ μ (cfg t) := fun t => hmono t _ _ (hInv t) (hstep t)
  obtain ⟨T, hT⟩ := eventually_constant_of_antitone (fun t => μ (cfg t)) hdec
  -- The goal holds at `T`.
  have hGoalT : Goal (cfg T) := by
    by_contra hnot
    obtain ⟨i, hi⟩ := hex _ (hInv T) hnot
    -- The witness survives while the measure stays constant.
    have hW : ∀ d, W (cfg (T + d)) i := by
      intro d
      induction d with
      | zero => simpa using hi
      | succ d ih =>
        have hconst : μ (cfg (T + d + 1)) = μ (cfg (T + d)) := by
          have h1 : μ (cfg (T + d + 1)) = μ (cfg T) := hT (T + d + 1) (by omega)
          have h2 : μ (cfg (T + d)) = μ (cfg T) := hT (T + d) (by omega)
          rw [h1, h2]
        have := hstable (T + d) _ _ i (hInv (T + d)) ih (hstep (T + d)) hconst
        simpa [Nat.add_assoc] using this
    -- Fairness activates the witness, and the measure drops: contradiction.
    obtain ⟨u, hu, hiu⟩ := hfair i T
    obtain ⟨d, rfl⟩ : ∃ d, u = T + d := ⟨u - T, by omega⟩
    have hlt := hprog (T + d) _ _ i (hInv (T + d)) (hW d) hiu (hstep (T + d))
    have h1 : μ (cfg (T + d + 1)) = μ (cfg T) := hT (T + d + 1) (by omega)
    have h2 : μ (cfg (T + d)) = μ (cfg T) := hT (T + d) (by omega)
    rw [h1, h2] at hlt
    exact lt_irrefl _ hlt
  -- The goal is absorbing.
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, t = T + d := ⟨t - T, by omega⟩
  induction d with
  | zero => simpa using hGoalT
  | succ d ih =>
    have := hgoal (T + d) _ _ (ih (by omega)) (hstep (T + d))
    simpa [Nat.add_assoc] using this

end MobilityMatters.Schedule
