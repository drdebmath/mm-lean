module

public import MobilityMatters.Search.Domains

@[expose] public section

/-!
# Problem specifications: search in geometric domains

A strategy gives each robot a trajectory for every possible position of the hidden
point (exit or target). Strategies must not see the future: two hidden points that no
robot has reached yet produce the same movements (`Causal`, the wireless reading:
news travels instantly once a robot finds the point). Each specification is tagged
`-- problem: <id>`.
-/

namespace MobilityMatters.Specs

open MobilityMatters.Search

variable {X : Type*} {k : ℕ}

/-- Robot `i` has reached `x` by time `t`. -/
def Reached (γ : Fin k → ℝ → X) (x : X) (t : ℝ) : Prop :=
  ∃ i, ∃ s, 0 ≤ s ∧ s ≤ t ∧ γ i s = x

/-- A strategy cannot react to a hidden point before some robot finds it: for hidden
points `e`, `e'`, the movements agree up to the first time either is reached. -/
def Causal (γ : X → Fin k → ℝ → X) : Prop :=
  ∀ e e' t, ¬ Reached (γ e) e t → ¬ Reached (γ e') e' t → ∀ i s, s ≤ t → γ e i s = γ e' i s

-- problem: evacuation
/-- **Evacuation within time `T`**: for every exit position in `B`, every robot reaches
the exit by time `T`. -/
def EvacuatesWithin (γ : X → Fin k → ℝ → X) (B : Set X) (T : ℝ) : Prop :=
  Causal γ ∧ ∀ e ∈ B, ∀ i, ∃ t, 0 ≤ t ∧ t ≤ T ∧ γ e i t = e

/-- **Priority evacuation**: only the queen `q` must reach the exit. -/
def QueenEvacuatesWithin (γ : X → Fin k → ℝ → X) (B : Set X) (q : Fin k) (T : ℝ) : Prop :=
  Causal γ ∧ ∀ e ∈ B, ∃ t, 0 ≤ t ∧ t ≤ T ∧ γ e q t = e

theorem EvacuatesWithin.queen {γ : X → Fin k → ℝ → X} {B : Set X} {T : ℝ} (q : Fin k)
    (h : EvacuatesWithin γ B T) : QueenEvacuatesWithin γ B q T :=
  ⟨h.1, fun e he => h.2 e he q⟩

-- problem: linear-search
/-- **Linear search** on the line with competitive ratio `ρ`: a target at any `x` with
`|x| ≥ 1` is found by some robot by time `ρ · |x|`. -/
def SearchesLineWithin (γ : ℝ → Fin k → ℝ → ℝ) (ρ : ℝ) : Prop :=
  Causal γ ∧ (∀ x i, SpeedBounded 1 (γ x i) ∧ γ x i 0 = 0) ∧
    ∀ x, 1 ≤ |x| → Reached (γ x) x (ρ * |x|)

-- problem: patrolling
/-- **Patrolling** with idle time `T` by robots of speeds `v`: every point of the fence
is visited in every time window of length `T`. -/
def PatrolsWithin [PseudoMetricSpace X] (v : Fin k → ℝ) (γ : Fin k → ℝ → X) (fence : Set X)
    (T : ℝ) : Prop :=
  (∀ i, SpeedBounded (v i) (γ i)) ∧ Idle γ fence T

-- problem: chauffeuring
/-- **Chauffeuring**: the active robot (trajectory `γ`, speed `v`) finds the crashed
robot at `q`, then carries it at speed `v'` to one of the exits `E` by time `T`. -/
def Chauffeurs [PseudoMetricSpace X] (v v' : ℝ) (γ : ℝ → X) (q : X) (E : Set X) (T : ℝ) :
    Prop :=
  SpeedBounded v γ ∧ ∃ s, 0 ≤ s ∧ s ≤ T ∧ γ s = q ∧ γ T ∈ E ∧
    ∀ a b, s ≤ a → a ≤ b → dist (γ a) (γ b) ≤ v' * (b - a)

end MobilityMatters.Specs
