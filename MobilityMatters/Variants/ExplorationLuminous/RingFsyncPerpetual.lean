module

public import MobilityMatters.Variants.ExplorationLuminous.Model
public import MobilityMatters.Papers.Ooshita2022Ring

@[expose] public section

/-!
# Ring, FSYNC, perpetual exploration, `φ = 1`

The survey variant is the anonymous unoriented ring with visibility one, a deterministic light,
strong multiplicity detection, and FSYNC. The algorithm chooses its initial positions and colours.
The generated model's assumptions are checked in `Model.ringFsyncPerpetual_assumptions_are_survey_record`.
The paper results below use Ooshita and Tixeuil's explicit LCM model (ring nodes in `ZMod n`,
robots with public persistent colours, and the scheduler's choice for symmetric views).

| source (statement, page) | Lean name | status |
|---|---|---|
| Ooshita–Tixeuil 2022, Theorem 3, p. 7 | `algorithm1_two_robot_perpetual` | PROVED for the adjacent `GW`/`WG` starts and `n ≥ 3` |
| Ooshita–Tixeuil 2022, one-robot lower bound, §3.1, p. 7 | `one_robot_lower_bound` | PROVED for all well-defined algorithms, any colours, `n ≥ 6` |
| Ooshita–Tixeuil 2022, Lemma 6, p. 8 | `same_colour_adjacent_start_is_unsolvable` | PROVED for a two-robot adjacent start with equal colours, `n ≥ 6` |
| Ooshita–Tixeuil 2022, Theorem 12, p. 11 | `two_robot_ssync_lower_bound` | PROVED for SSYNC, any colours, `n ≥ 6`; this stronger-scheduler result is background and does not imply the FSYNC two-robot lower bound |
| Ooshita–Tixeuil 2022, Theorem 7, p. 8 | `theorem7_fails` (source module) | FALSE AS STATED for the source algorithm when tower starts are included; the counterexample is recorded in the paper module |
| Ooshita–Tixeuil 2022, colour lower bound in this module's paper model (every two-robot start) | — | STATED ONLY in this module, which proves the adjacent equal-colour case only (`same_colour_adjacent_start_is_unsolvable`). This is not the status of the generated row: `obligation_lb_Ooshita2022Ring_ring_fsync_perpetual_1` is PROVED elsewhere (linkage section below) |

The one-robot impossibility and Theorem 3 establish the tight two-robot count in the explicit
paper model. The colour statement is conditional on the paper's two-robot setting and its stated
starting configurations; it is not asserted as a lower bound for every team size, since the
survey also records a one-colour, three-robot algorithm. The paper's ASYNC and SSYNC results are
not silently transferred to FSYNC.

## Survey linkage (artifact audit, hub task 334, 22 Nov 2026)

Classification: **(c) results in the paper's own model** (`Papers/Ooshita2022Ring.lean`), not used
by any generated row. Catalogue records `exploration-luminous/ring-fsync-perpetual/result/Ooshita2022Ring`
and the two `.../ring-fsync-perpetual/lower_bound/Ooshita2022Ring` occurrences (declarations
`Claims.exploration_luminous.obligation_Ooshita2022Ring_ring_fsync_perpetual_0`,
`obligation_lb_Ooshita2022Ring_ring_fsync_perpetual_0`, `..._1`) are PROVED without this file
(tracker `verify/survey/exploration-luminous.md`): row `..._perpetual_0` by
`GeneratedRing.result_perpetual` and row `lb_..._perpetual_0` by `GeneratedRing.lb_perpetual`
(`Survey/ExplorationLuminous/GeneratedRing.lean`), row `lb_..._perpetual_1` (colours) by
`RingOneColour.lb_colours_perpetual` (`Survey/ExplorationLuminous/RingOneColour.lean`); earlier
sub-family proofs are in `Survey/ExplorationLuminous/PaperRing.lean` and
`Formalization/ObligationsRing.lean`. What
differs: the explicit LCM ring model of the paper versus the generated luminous-ring engine; the only
link proved here is `assumptions_match_survey` (assumption records agree). Reachable only from the root.
-/

namespace MobilityMatters.Variants.ExplorationLuminous.RingFsyncPerpetual

open MobilityMatters.Papers.Ooshita2022Ring

/-- The axes for this variant are the assumptions recorded by the survey. -/
theorem assumptions_match_survey : Model.ringFsyncPerpetual.assumptions =
    Claims.exploration_luminous.assumptions_ring_fsync_perpetual :=
  Model.ringFsyncPerpetual_assumptions_are_survey_record

/-- A pair with two colours perpetually explores in FSYNC from the adjacent `GW` or `WG`
pattern. This is Ooshita and Tixeuil's Algorithm 1 and Theorem 3. -/
theorem algorithm1_two_robot_perpetual {n : ℕ} (hn : 3 ≤ n) (y ε : ZMod n)
    (hε : ε = 1 ∨ ε = -1) :
    ∀ e : Execution algorithm1 (gwConf y ε),
      e.IsFSYNC → ExploresPerpetually e :=
  theorem3 hn y ε hε

/-- One isolated robot's view is symmetric. The adversary chooses each move so the robot stays
within the two nodes `x` and `x + 1`. -/
def bounceNext {n : ℕ} (A : Algo Colour) (x : ZMod n)
    (c : Config (ZMod n) Colour 1) : Config (ZMod n) Colour 1 :=
  fun _ => newPos A c 0 (if (c 0).1 = x then 1 else -1)

/-- Repeatedly apply `bounceNext` from a one-robot configuration. -/
def bounceRun {n : ℕ} (A : Algo Colour) (x : ZMod n)
    (c₀ : Config (ZMod n) Colour 1) : ℕ → Config (ZMod n) Colour 1
  | 0 => c₀
  | t + 1 => bounceNext A x (bounceRun A x c₀ t)

lemma bounceNext_confined {n : ℕ} (h1 : (1 : ZMod n) ≠ 0) (A : Algo Colour)
    (hA : WellDefined A) (x : ZMod n) (c : Config (ZMod n) Colour 1)
    (hpos : (c 0).1 = x ∨ (c 0).1 = x + 1) :
    (bounceNext A x c 0).1 = x ∨ (bounceNext A x c 0).1 = x + 1 := by
  have hiso : ∀ j : Fin 1,
      (c j).1 ≠ (c 0).1 + 1 ∧ (c j).1 ≠ (c 0).1 - 1 := by
    intro j
    fin_cases j
    exact ⟨ne_add_one h1 (c 0).1, ne_sub_one h1 (c 0).1⟩
  have hm := newPos_isolated hA.respectsSymmetry hiso
    (if (c 0).1 = x then 1 else -1) (i := 0)
  rcases hpos with hp | hp
  · simpa [bounceNext, hp] using hm
  · have hneq : (c 0).1 ≠ x := by
      rw [hp]
      exact (ne_add_one h1 x).symm
    have hnot : x + 1 ≠ x := (ne_add_one h1 x).symm
    have hm' : (bounceNext A x c 0).1 = x + 1 ∨
        (bounceNext A x c 0).1 = x := by
      simpa [bounceNext, hp, hnot] using hm
    rcases hm' with hm' | hm'
    · exact Or.inr hm'
    · exact Or.inl hm'

/-- The deterministic execution against the bounce scheduler, which activates the single robot
in every round. -/
def bounceExecution {n : ℕ} (A : Algo Colour) (x : ZMod n)
    (c₀ : Config (ZMod n) Colour 1) : Execution A c₀ where
  conf := bounceRun A x c₀
  active := fun _ _ => true
  dir := fun t _ => if (bounceRun A x c₀ t 0).1 = x then 1 else -1
  start := rfl
  step := by
    intro t
    funext i
    fin_cases i
    rfl
  dir_range := by
    intro t i
    by_cases h : (bounceRun A x c₀ t 0).1 = x <;> simp [h]
  nonempty := by
    intro t
    exact ⟨0, rfl⟩
  fair := by
    intro i t
    exact ⟨t, le_rfl, rfl⟩

/-- For every well-defined one-robot algorithm on a ring with at least six nodes, there is a
fair FSYNC execution that visits at most the two nodes next to its start. This proves the
one-robot lower bound in §3.1 without relying on an obligation whose model fixes the team. -/
theorem one_robot_lower_bound {n : ℕ} (hn : 6 ≤ n) (A : Algo Colour)
    (hA : WellDefined A) (c₀ : Config (ZMod n) Colour 1) :
    ∃ e : Execution A c₀, e.IsFSYNC ∧ ¬ ExploresPerpetually e := by
  let x : ZMod n := (c₀ 0).1
  let e := bounceExecution A x c₀
  have h1 : (1 : ZMod n) ≠ 0 := by
    simpa using (small_ne_zero hn (m := 1) (by norm_num) (by norm_num))
  have hconf : ∀ t, (e.conf t 0).1 = x ∨ (e.conf t 0).1 = x + 1 := by
    intro t
    induction t with
    | zero => exact Or.inl rfl
    | succ t ih =>
        simpa [e, bounceExecution, bounceRun] using
          bounceNext_confined h1 A hA x (e.conf t) ih
  obtain ⟨y, hy⟩ := exists_not_mem_list [x, x + 1] (by simp; omega)
  have hy' : y ≠ x ∧ y ≠ x + 1 := by simpa using hy
  have hmiss : ∀ t i, (e.conf t i).1 ≠ y := by
    intro t i
    fin_cases i
    rcases hconf t with h | h
    · intro hypos
      exact hy'.1 (hypos.symm.trans h)
    · intro hypos
      exact hy'.2 (hypos.symm.trans h)
  refine ⟨e, ?_, not_perpetual_of_unvisited hmiss⟩
  intro t i
  rfl

/-- Lemma 6: a tower-free adjacent pair with equal colours cannot perpetually explore under
FSYNC when `n ≥ 6`. -/
theorem same_colour_adjacent_start_is_unsolvable {n : ℕ} (hn : 6 ≤ n)
    (A : Algo Colour) (hA : WellDefined A) (c₀ : Config (ZMod n) Colour 2)
    (u : ZMod n)
    (hpos : (c₀ 0).1 = u ∧ (c₀ 1).1 = u + 1 ∨
      (c₀ 0).1 = u + 1 ∧ (c₀ 1).1 = u)
    (hcol : (c₀ 0).2 = (c₀ 1).2) :
    ∃ e : Execution A c₀, e.IsFSYNC ∧ ¬ ExploresPerpetually e := by
  obtain ⟨e, he, x, hx⟩ := lemma6 hn hA c₀ u hpos hcol
  exact ⟨e, he, not_perpetual_of_unvisited hx⟩

/-- Theorem 12: two robots cannot perpetually explore under fair SSYNC for `n ≥ 6`, regardless
of the number of colours. -/
theorem two_robot_ssync_lower_bound {n : ℕ} (hn : 6 ≤ n)
    (A : Algo Colour) (hA : RespectsSymmetry A) (c₀ : Config (ZMod n) Colour 2) :
    ¬ SolvesSSYNC A c₀ ExploresPerpetually :=
  theorem12_unsolvable hn hA c₀

end MobilityMatters.Variants.ExplorationLuminous.RingFsyncPerpetual
