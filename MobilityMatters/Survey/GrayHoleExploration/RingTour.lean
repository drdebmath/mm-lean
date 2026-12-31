module

public import MobilityMatters.Assemble.GrayHole

@[expose] public section

/-!
# Declarations shared by the ring rows with a tour (hub task #6435)

The rows `Rows/RingF2fUpper` and `Rows/RingPebblesUpper` of `gray-hole-exploration` repeated these
declarations word for word; they mention neither the states nor the protocol of a row.

| Content | Lean name | Status |
|---|---|---|
| the actions stay and move through a port | `stay`, `go` | DEFINED |
| agent `i` acts in round `t`; its view | `Up`, `V` | DEFINED |
| an acting agent is alive; a live agent off the hole acts; survival means acting | `Up.alive`, `up_of_safe`, `up_prev` | PROVED |
| not acting persists | `not_up_mono` | PROVED |
| every safe node is visited again and again; the coordinate of the tour | `Explored`, `tz` | DEFINED |

No survey row is stated here.
-/

namespace MobilityMatters.Survey.GrayHoleExploration.RingTour

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GrayHole

/-- Stay. -/
def stay : Action := ⟨none, none, .keep⟩

/-- Move through the port `p`. -/
def go (p : ℕ) : Action := ⟨some p, none, .keep⟩

section Run

variable {n D : ℕ} {E : Env n D 3} {c0 : Config n 3}

/-- Agent `i` acts in round `t`. -/
def Up (E : Env n D 3) (c0 : Config n 3) (t : ℕ) (i : Fin 3) : Prop :=
  E.up t (E.run c0 t) i = true

/-- The view of agent `i` in round `t`. -/
def V (E : Env n D 3) (c0 : Config n 3) (t : ℕ) (i : Fin 3) : View := E.view t (E.run c0 t) i

/-- An agent that acts in round `t` (`Up E c0 t i`) is alive at the start of round `t`. -/
theorem Up.alive {t : ℕ} {i : Fin 3} (h : Up E c0 t i) : (E.run c0 t).alive i = true := by
  unfold Up Env.up at h
  simp only [Bool.and_eq_true] at h
  exact h.1

/-- An agent alive at the start of round `t` and not at the hole `E.g` acts in round `t`. -/
theorem up_of_safe {t : ℕ} {i : Fin 3} (ha : (E.run c0 t).alive i = true)
    (hp : (E.run c0 t).pos i ≠ E.g) : Up E c0 t i := by
  simp [Up, Env.up, ha, hp]

/-- If agent `i` is alive at the start of round `t + 1`, then it acted in round `t`: survival to the next round requires acting in the previous round. -/
theorem up_prev {t : ℕ} {i : Fin 3} (h : (E.run c0 (t + 1)).alive i = true) : Up E c0 t i := by
  have h' : (E.up t (E.run c0 t) i && _) = true := h
  simp only [Bool.and_eq_true] at h'
  exact h'.1

/-- Not acting is monotone in time: if agent `i` does not act in round `s` and `s ≤ t`, then it does not act in round `t` either. -/
theorem not_up_mono {s t : ℕ} {i : Fin 3} (hs : ¬ Up E c0 s i) (hst : s ≤ t) :
    ¬ Up E c0 t i := by
  induction hst with
  | refl => exact hs
  | step _ ih => exact fun h => ih (up_prev h.alive)

/-- Every safe node is visited again and again. -/
def Explored (E : Env n D 3) (c0 : Config n 3) : Prop :=
  ∀ y, y ≠ E.g → ∀ T, ∃ t', T ≤ t' ∧ ∃ i, (E.run c0 t').alive i = true ∧ (E.run c0 t').pos i = y

end Run

/-- The coordinate of the tour in its step `m`, for the hole `δ`. -/
def tz (n δ m : ℕ) : ℕ := if m ≤ n - 2 then δ + n - 1 - m else δ + n - 1 - (2 * (n - 2) - m)

end MobilityMatters.Survey.GrayHoleExploration.RingTour
