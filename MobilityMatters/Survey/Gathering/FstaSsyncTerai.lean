module

public import MobilityMatters.Formalization.Bound.Gathering.FstaSsync
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Survey.Gathering.FstaSsyncOtakaUpper

@[expose] public section

/-!
# gathering/fsta_ssync: [Terai2023Gathering] Theorem 8 (subtask of hub task 917)

The row is derived from the row of [Otaka2026TwoState] Theorem 3 (coordinator ruling on hub task
1696, 27 Nov 2026). For `0 < D ≤ 2` take `(d, ε) = (D/16, D/32)`, so that `4 d < 1`, the scope of
that row: a `D`-distant start is neither of its two excluded configurations.

| Source item | Lean declaration | Status |
|---|---|---|
| [Terai2023Gathering] Theorem 8 (p.32) | `terai_fsta_two_colours` | PROVED |
| [Terai2023Gathering] Algorithms 4-6 and their lemmas | - | NOT STATED (another program) |
-/

namespace MobilityMatters.Survey.Gathering.FstaSsyncTerai

/-- The witness start: three robots at `(0, 0)`, `(10, 0)`, `(30, 0)`. -/
noncomputable def start3 : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  fun i => EuclideanSpace.single 0 ((![0, 10, 30] : Fin 3 → ℝ) i)

theorem xs_sep : ∀ i j : Fin 3, i ≠ j →
    (10 : ℝ) ≤ |(![0, 10, 30] : Fin 3 → ℝ) i - (![0, 10, 30] : Fin 3 → ℝ) j| := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [abs_of_neg, abs_of_pos]

theorem start3_sep (i j : Fin 3) (h : i ≠ j) : (10 : ℝ) ≤ dist (start3 i) (start3 j) := by
  rw [start3, start3, PiLp.dist_single_same, Real.dist_eq]
  exact xs_sep i j h

/-- An instance of `model_fsta_ssync`: three robots on `start3`. -/
noncomputable def world3 : MobilityMatters.Survey.Gathering.Models.model_fsta_ssync.World :=
  ⟨⟨3, ⟨start3, 0⟩⟩, by exact ⟨show 3 ≤ 3 by norm_num, trivial, trivial⟩⟩

/-- **Class inclusion**: with `d = D/16`, `ε = D/32`, a `D`-distant start (`D > 0`) is neither
excluded configuration of [Otaka2026TwoState] Theorem 3. -/
theorem distant_not_excluded (D : ℝ) (hD : 0 < D) (w : MobilityMatters.Survey.Gathering.Models.model_fsta_ssync.World)
    (hw : ∀ i j, w.1.2.start i ≠ w.1.2.start j → D ≤ dist (w.1.2.start i) (w.1.2.start j)) :
    ¬ (∃ a b, a ≠ b ∧ Set.range w.1.2.start = {a, b} ∧
        D / 16 - 2 * (D / 32) ≤ dist a b ∧ dist a b < D / 16) ∧
      ¬ (∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ Set.range w.1.2.start = {a, b, c} ∧
        2 * (D / 16) - D / 32 ≤ dist a c ∧ dist a c < 2 * (D / 16) ∧ dist a b = dist b c) := by
  have key : ∀ a c, a ∈ Set.range w.1.2.start → c ∈ Set.range w.1.2.start → a ≠ c →
      D ≤ dist a c := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ h
    exact hw i j h
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, hab, hr, -, h2⟩
    have := key a b (hr ▸ by simp) (hr ▸ by simp) hab
    linarith
  · rintro ⟨a, b, c, -, -, hac, hr, -, h2, -⟩
    have := key a c (hr ▸ by simp) (hr ▸ by simp) hac
    linarith

/-- **[Terai2023Gathering] Theorem 8** from **[Otaka2026TwoState] Theorem 3**: for every
`0 < D ≤ 2`, the program of Theorem 3 with `(d, ε) = (D/16, D/32)` gathers every `D`-distant
start. -/
theorem of_otaka (h : Claims.gathering.obligation_Otaka2026TwoState_fsta_ssync_1_at_model) :
    Claims.gathering.obligation_Terai2023Gathering_fsta_ssync_0_at_model := by
  rintro ⟨D, hD0, hD2⟩
  obtain ⟨alg, C, ⟨-, hc, hb, ht, hs⟩⟩ :=
    h ⟨(D / 16, D / 32), show 0 < D / 32 by positivity, show D / 32 < D / 16 by linarith,
      show 4 * (D / 16) < 1 by linarith⟩
  have hincl : ∀ w, (MobilityMatters.Formalization.Covers MobilityMatters.Survey.Gathering.Models.model_fsta_ssync MobilityMatters.Formalization.Bound.finite C alg w ∧
      ∀ i j, w.1.2.start i ≠ w.1.2.start j → D ≤ dist (w.1.2.start i) (w.1.2.start j)) →
      (MobilityMatters.Formalization.Covers MobilityMatters.Survey.Gathering.Models.model_fsta_ssync MobilityMatters.Formalization.Bound.finite C alg w ∧
        (¬ (∃ a b, a ≠ b ∧ Set.range w.1.2.start = {a, b} ∧
          D / 16 - 2 * (D / 32) ≤ dist a b ∧ dist a b < D / 16) ∧
        ¬ (∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ Set.range w.1.2.start = {a, b, c} ∧
          2 * (D / 16) - D / 32 ≤ dist a c ∧ dist a c < 2 * (D / 16) ∧ dist a b = dist b c))) :=
    fun w hw => ⟨hw.1, distant_not_excluded D hD0 w hw.2⟩
  refine ⟨alg, C, ⟨world3, ⟨MobilityMatters.Assemble.Plane.Compose.composeT_admits MobilityMatters.Survey.Gathering.Models.parts_fsta_ssync rfl alg world3, trivial⟩,
    fun i j hij => ?_⟩, hc.mono hincl, hb.mono hincl, MobilityMatters.Formalization.TimeHoldsOn.mono hincl ht,
    fun w hw => hs w (hincl w hw)⟩
  have := start3_sep i j (fun e => hij (by rw [e]))
  show D ≤ dist (start3 i) (start3 j)
  linarith

/-- **[Terai2023Gathering] Theorem 8**: for every `0 < D ≤ 2δ` (δ = 1), two colours gather every `D`-distant start. -/
theorem terai_fsta_two_colours :
    Claims.gathering.obligation_Terai2023Gathering_fsta_ssync_0_at_model := by
  exact of_otaka FstaSsyncOtakaUpper.otaka_fsta_two_colours

end MobilityMatters.Survey.Gathering.FstaSsyncTerai
