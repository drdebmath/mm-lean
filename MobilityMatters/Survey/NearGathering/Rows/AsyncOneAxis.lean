module

public import MobilityMatters.Survey.NearGathering.OneAxis.Program

/-!
# Near-gathering, ASYNC, one common axis: [Pagli2015Near] Corollary 5 and the survey rows

Hub task 6836.  Model and deviations: `AsyncOneAxisModel.lean`.

The program here is **Figure 2 with a corrected stop test**.  The changed line is, on p. 10,
"If ∀r1, r2 ∈ Z, dist(Pos[r1], Pos[r2]) ≤ ε0 Then Terminate".  The correction asks that the *box* of
the visible robots, with sides parallel to the axes of Figure 2, has diagonal at most `ε0`
(`BoxStop`).  Theorem 4 (p. 22) is not proved as printed: `OneAxis/Figure2.lean` refutes it.

| source | Lean name | status |
|---|---|---|
| Figure 2, p. 10, with a corrected stop test, turned (p. 23) | `correctedProg` | DEFINED |
| Theorem 4, p. 22, for the corrected program and one common axis | `corrected_near_gathers` | PROVED (CORRECTED TEST) |
| Theorem 4, p. 22, as printed | `OneAxis.printed_run` in `OneAxis/Figure2.lean` | REFUTED |
| Corollary 5, p. 23, every `σ > 0` and `ε > 0` | `corollary5` | PROVED |
| row `Pagli2015Near_async_one_axis_0` (`σ = 1/4`) | `obligation_Pagli2015Near_async_one_axis_0` | PROVED |
| row `optimal_colours_async_one_axis` | `obligation_optimal_colours_async_one_axis` | PROVED (lower half trivial) |
| a bound on the epochs | none | NOT STATED (the paper gives none) |
| the conjecture without a common axis, p. 23 | none | NOT STATED (open in the paper) |

Corollary 5 only says that the problem is solvable, so the corrected program proves it as stated.
The proof of Lemma 5 (pp. 20-22) is repaired, see `OneAxis/Runs.lean`.
-/

@[expose] public section

namespace MobilityMatters.Survey.NearGathering.RowsAsyncOneAxis

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.Assumptions
open MobilityMatters.Survey.NearGathering.AsyncOneAxisModel
open MobilityMatters.Survey.NearGathering.OneAxis

noncomputable section

variable {δ : ℝ} {k : ℕ} {w : PlaneInstance k}

/-! ## Corollary 5 -/

/-- The corrected stop test does not depend on the order of the axes. -/
theorem boxStop_swap (ε : ℝ) (Z : Finset (ℝ × ℝ)) : BoxStop ε (Z.image Prod.swap) ↔ BoxStop ε Z := by
  have key : ∀ Z : Finset (ℝ × ℝ), BoxStop ε Z → BoxStop ε (Z.image Prod.swap) := by
    intro Z h a' ha' b' hb' c' hc' d' hd'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hc'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hd'
    have := h c hc d hd a ha b hb
    simp only [Prod.fst_swap, Prod.snd_swap]
    linarith
  exact ⟨fun h => by simpa only [image_swap_swap] using key _ h, key Z⟩

/-- **Figure 2 with a corrected stop test**, turned by 45 degrees. -/
def correctedProg (σ ε : ℝ) : PlaneUniformProgram (axesAt 1) :=
  prog (rho σ) (BoxStop (eps0 σ ε))

/-- **[Pagli2015Near] Theorem 4 (p. 22) for one common axis, with the corrected stop test**: in every
admitted run no two robots ever meet, every robot terminates, and from some time on nobody moves and
the box of the team, with sides at 45 degrees to the common axis, has diagonal at most `ε`. -/
theorem corrected_near_gathers {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (hδ : 0 < δ)
    (hk : 0 < k) (hw : Function.Injective w.start)
    (hc : (VisibilityGraph (1 - σ) w.start).Connected) {r d}
    (h : AdmittedRun σ δ (correctedProg σ ε) w r d) :
    (∀ t, Function.Injective (r.posAt t)) ∧ (∀ i, r.Halts i) ∧
      ∃ T, (∀ t ≥ T, r.posAt t = r.posAt T) ∧ Box ε fun i => tilt (r.posAt T i) := by
  have h0 : 0 < rho σ := lt_min (by norm_num) hσ
  have h1 : rho σ ≤ 1 / 4 := min_le_left _ _
  have e0 : 0 < eps0 σ ε := lt_min hε (by linarith)
  have e1 : eps0 σ ε ≤ rho σ / 2 := min_le_right _ _
  have hSt := boxStop_swap (eps0 σ ε)
  obtain ⟨R, hL⟩ := run_turned h0 h1 hSt hk hw h
  have hcr : ∀ i, i ∉ d.crashed := by
    have hb : d.crashed = ∅ := (Set.ncard_eq_zero h.2.2.1.1).1 (Nat.le_zero.1 h.2.2.1.2)
    intro i; rw [hb]; exact Set.notMem_empty i
  have hf := fun i => h.2.2.2.1 i (hcr i)
  have hends : ∀ t i, Ends (algAt (correctedProg σ ε) δ w) (r.adv t) (r.state t).seen i ↔
      BoxStop (eps0 σ ε) (rel (fun j => tilt (r.posAt t j)) i) := fun t i => by
    obtain ⟨f1, f2, f3⟩ := frames_of_admitted h t i
    exact (look_step (w := w) (δ := δ) h0 h1 hSt (r.adv t) (r.state t).seen i f1 f2 f3).1
  have hx : r.posAt 0 = w.start := funext fun i => congrArg (fun c => ((c i).1.1 : P)) h.1
  have hadj : ∀ i j, (VisibilityGraph (1 - σ) w.start).Adj i j →
      InR (rho σ) (tilt (r.posAt 0 i) - tilt (r.posAt 0 j)) := by
    intro i j hij
    have h2 := ((visibilityGraph_adj (c := w.start) (1 - σ) i j).1 hij).2
    have h3 := tilt_sq (r.posAt 0 i) (r.posAt 0 j)
    rw [hx] at h3 ⊢
    have h4 : dist (w.start i) (w.start j) ≤ 1 - rho σ := h2.trans (by
      linarith [min_le_right (1 / 4) σ, show rho σ = min (1 / 4) σ from rfl])
    have h5 : dist (w.start i) (w.start j) ^ 2 ≤ (1 - rho σ) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg h4 2
    refine ⟨abs_le_of_sq_le_sq ?_ (by linarith), abs_le_of_sq_le_sq ?_ (by linarith), ?_⟩
    · nlinarith [sq_nonneg (tilt (w.start i) - tilt (w.start j)).2]
    · nlinarith [sq_nonneg (tilt (w.start i) - tilt (w.start j)).1]
    · rw [h3]; nlinarith
  have hfair : ∀ i T, (∃ t, LookAt (BoxStop (eps0 σ ε)) (rho σ) δ (fun t i => tilt (r.posAt t i))
      (fun t i => tilt (pend r t i)) t i ∧
        BoxStop (eps0 σ ε) (rel (fun j => tilt (r.posAt t j)) i)) ∨
      ∃ t ≥ T, LookAt (BoxStop (eps0 σ ε)) (rho σ) δ (fun t i => tilt (r.posAt t i))
        (fun t i => tilt (pend r t i)) t i := by
    intro i T
    rcases halts_or_looks r (hf i) T with hh | ⟨t, ht, hl⟩
    · obtain ⟨s, hs, he⟩ := ends_of_halts r hh
      exact Or.inl ⟨s, hL s i hs, (hends s i).1 he⟩
    · exact Or.inr ⟨t, ht, hL t i hl⟩
  obtain ⟨c1, c2, T, c3, c4⟩ := R.near_gathers h0 h1 hδ e0 e1 hc hadj hfair
  refine ⟨fun t i j hij => c1 t (congrArg tilt hij), fun i => ?_, T,
    fun t ht => funext fun i => tilt_injective (congrFun (c3 t ht) i), fun a b c d => ?_⟩
  · rcases halts_or_looks r (hf i) 0 with hh | -
    · exact hh
    · obtain ⟨t, g1, g2⟩ := c2 i
      by_contra hn
      -- a later Look of `i` sees a stopped team
      obtain ⟨T', hT'⟩ : ∃ T', ∀ t ≥ T', Box (eps0 σ ε) fun i => tilt (r.posAt t i) :=
        ⟨T, fun t ht => R.box_mono h0 h1 ht c4⟩
      obtain ⟨s, hs, hl⟩ := (halts_or_looks r (hf i) T').resolve_left hn
      exact hn (halts_of_ends rfl r (hf i) hl ((hends s i).2 ((hT' s hs).stop i)))
  · exact (c4 a b c d).trans (pow_le_pow_left₀ e0.le (min_le_left _ _) 2)

/-- **[Pagli2015Near] Corollary 5 (p. 23)** for every margin `σ > 0` and every precision `ε > 0`. -/
theorem corollary5 {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) : Corollary5At σ ε := by
  refine ⟨correctedProg σ ε, fun δ hδ k w hk hw hc r d h => ?_⟩
  obtain ⟨h1, h2, T, h3, h4⟩ := corrected_near_gathers hσ hε hδ hk hw hc h
  refine ⟨h1, h2, T, h3, fun i j => ?_⟩
  have := h4 i j i j
  have h5 := tilt_sq (r.posAt T i) (r.posAt T j)
  simp only [Prod.fst_sub, Prod.snd_sub] at h5
  rw [h5] at this
  exact (sq_le_sq₀ dist_nonneg hε.le).1 this

/-- **Row `Pagli2015Near_async_one_axis_0`** (Corollary 5, p. 23), at the model with `σ = 1/4`. -/
theorem obligation_Pagli2015Near_async_one_axis_0 :
    Claims.near_gathering.obligation_Pagli2015Near_async_one_axis_0
      model_async_one_axis model_async_one_axis_assumptions :=
  row_of_corollary5 le_rfl (corollary5 (by norm_num) one_pos)

/-- **The survey's optimality row for the colours**: no colours; the lower half `0 ≤ colours` is
trivial. -/
theorem obligation_optimal_colours_async_one_axis :
    Claims.near_gathering.obligation_optimal_colours_async_one_axis
      model_async_one_axis model_async_one_axis_assumptions :=
  colours_of_row obligation_Pagli2015Near_async_one_axis_0

end

end MobilityMatters.Survey.NearGathering.RowsAsyncOneAxis
