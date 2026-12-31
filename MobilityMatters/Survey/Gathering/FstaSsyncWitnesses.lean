module

public import MobilityMatters.Formalization.Bound.Gathering.FstaSsync
public import MobilityMatters.Assemble.Plane.ComposeFacts

@[expose] public section

/-!
# gathering/fsta_ssync: non-vacuity witnesses of the class rows (subtask of hub task 917)

Repair 3 of the formalisation audit credits a row on a class of instances only together with a
proof that the class has a member admitted by the variant's model `model_fsta_ssync` for some
program. The witness of both rows is the idle one-colour program (`idleU`) on `world3`: three
robots at the pairwise distinct points `(0, 0)`, `(10, 0)`, `(30, 0)` (team of 3 = the least team
of the model, `three-plus`). Every uniform program is admitted on every well-formed instance of a
`composeT` model (`Compose.composeT_admits`).

* [Terai2023Gathering] Theorem 8 (p.33), `D`-distant starts (p.23: distinct robots are at least
  `D` apart): with `D = 2 = 2δ` the start is `D`-distant, its pairwise distances being 10, 20, 30.
* [Otaka2026TwoState] Theorem 3 (p.14), all starts but two excluded configurations: with
  `(d, ε) = (2, 1)` the start is not a 2-point configuration (its range has three points) and not
  an excluded 3-point configuration (that needs `3 ≤ |ac| < 4`, while every distance is ≥ 10).

| Source item | Lean declaration | Status |
|---|---|---|
| the class of Terai2023 Thm 8 (`D`-distant, `D ≤ 2δ`) holds an admitted instance | `terai_inhabited` (`Claims.gathering.obligation_Terai2023Gathering_fsta_ssync_0_at_model_inhabited`) | PROVED |
| the class of Otaka2026 Thm 3 (non-excluded starts) holds an admitted instance | `otaka_inhabited` (`Claims.gathering.obligation_Otaka2026TwoState_fsta_ssync_1_at_model_inhabited`) | PROVED |
-/

namespace MobilityMatters.Survey.Gathering.FstaSsyncWitnesses

/-- The first coordinates of the witness start. -/
noncomputable def xs : Fin 3 → ℝ := ![0, 10, 30]

/-- The witness start: three robots at `(0, 0)`, `(10, 0)`, `(30, 0)`. -/
noncomputable def start3 : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  fun i => EuclideanSpace.single 0 (xs i)

theorem xs_sep : ∀ i j : Fin 3, i ≠ j → (10 : ℝ) ≤ |xs i - xs j| := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [xs, abs_of_neg, abs_of_pos]

theorem dist_start3 (i j : Fin 3) : dist (start3 i) (start3 j) = |xs i - xs j| := by
  rw [start3, start3, EuclideanSpace.dist_single_same, Real.dist_eq]

/-- Distinct robots of the witness start are at least 10 apart. -/
theorem start3_sep (i j : Fin 3) (h : i ≠ j) : (10 : ℝ) ≤ dist (start3 i) (start3 j) := by
  rw [dist_start3]; exact xs_sep i j h

theorem start3_ne (i j : Fin 3) (h : i ≠ j) : start3 i ≠ start3 j := by
  intro he
  have := start3_sep i j h
  rw [he, dist_self] at this
  norm_num at this

/-- Two points of the range of the witness start that differ are at least 10 apart. -/
theorem range_sep (a c : EuclideanSpace ℝ (Fin 2)) (ha : a ∈ Set.range start3)
    (hc : c ∈ Set.range start3) (hac : a ≠ c) : (10 : ℝ) ≤ dist a c := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hc
  exact start3_sep i j (fun hij => hac (by rw [hij]))

/-- The range of the witness start is not a set of two points. -/
theorem range_ne_pair (a b : EuclideanSpace ℝ (Fin 2)) : Set.range start3 ≠ {a, b} := by
  intro hr
  have hm : ∀ i, start3 i = a ∨ start3 i = b := fun i => by
    have : start3 i ∈ ({a, b} : Set _) := hr ▸ Set.mem_range_self i
    simpa using this
  have h01 := start3_ne 0 1 (by decide)
  have h02 := start3_ne 0 2 (by decide)
  have h12 := start3_ne 1 2 (by decide)
  rcases hm 0 with h0 | h0 <;> rcases hm 1 with h1 | h1 <;> rcases hm 2 with h2 | h2 <;>
    simp_all

open MobilityMatters.Survey.Gathering.Models MobilityMatters.Assemble.Plane in
/-- The admitted instance of three robots on `start3`. -/
noncomputable def world3 : model_fsta_ssync.World :=
  ⟨⟨3, ⟨start3, 0⟩⟩, by
    exact ⟨show 3 ≤ 3 by norm_num, trivial, trivial⟩⟩

open MobilityMatters.Survey.Gathering.Models MobilityMatters.Assemble.Plane in
/-- The idle program: the robots stay where they are (one colour). -/
noncomputable def idleU : model_fsta_ssync.Algo :=
  ⟨PlaneUniformProgram.ofProgram (PlaneProgram.ofAlgo (idlePlaneAlgo axes_fsta_ssync 3)),
    Compose.Parts.uniform_admissible parts_fsta_ssync axes_fsta_ssync goal_fsta_ssync rfl _⟩

open MobilityMatters.Survey.Gathering.Models MobilityMatters.Assemble.Plane in
theorem idleU_admits : model_fsta_ssync.admits idleU world3 :=
  Compose.composeT_admits parts_fsta_ssync rfl idleU world3

theorem world3_start : world3.1.2.start = start3 := rfl

/-- The `D`-distant class of [Terai2023Gathering] Theorem 8 holds an admitted instance. -/
theorem terai_inhabited :
    Claims.gathering.obligation_Terai2023Gathering_fsta_ssync_0_at_model_inhabited := by
  refine ⟨⟨2, by norm_num, le_refl _⟩, idleU, world3, idleU_admits, ?_⟩
  intro i j h
  rw [world3_start] at h ⊢
  have := start3_sep i j (fun hij => h (by rw [hij]))
  show (2 : ℝ) ≤ _
  linarith

/-- The non-excluded class of [Otaka2026TwoState] Theorem 3 holds an admitted instance. -/
theorem otaka_inhabited :
    Claims.gathering.obligation_Otaka2026TwoState_fsta_ssync_1_at_model_inhabited := by
  refine ⟨⟨(1 / 5, 1 / 10), by norm_num, by norm_num, by norm_num⟩, idleU, world3, idleU_admits, ?_, ?_⟩
  · rintro ⟨a, b, -, hr, -, -⟩
    rw [world3_start] at hr
    exact range_ne_pair a b hr
  · rintro ⟨a, b, c, -, -, hac, hr, -, h2, -⟩
    rw [world3_start] at hr
    rw [Set.ext_iff] at hr
    have ha : a ∈ Set.range start3 := (hr a).2 (by simp)
    have hc : c ∈ Set.range start3 := (hr c).2 (by simp)
    have := range_sep a c ha hc hac
    have h2' : dist a c < 2 * (1 / 5 : ℝ) := h2
    linarith

end MobilityMatters.Survey.Gathering.FstaSsyncWitnesses
