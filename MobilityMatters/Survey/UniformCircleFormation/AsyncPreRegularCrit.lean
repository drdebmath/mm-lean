module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularIntercept
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCover

@[expose] public section

/-!
# Uniform circle formation in ASYNC: critical points intercepting Pre-regular configurations

Source: [Flocchini2017Uniform] (arXiv version), §4.2 and §5.1–5.2. Subtask of #732.

Construct one similarity-equivariant rule on finite point sets. The three fields of
`CritOk` require an open-annulus stop, a finite envelope of commanded points over each
fixed radial phase, and interception of a Pre-regular successor of such a phase.
Use the same rule in all three proofs. For the six-robot companion case, consult
Lemma 5.2.31, where a waiting companion's position can determine a critical point.

The proof combines two subtasks. `exists_critCover_std` (§5.2, `AsyncPreRegularCover`, #1068)
gives the rule, its equivariance, the annulus stop, the finite stops, and the cover property.
The cover property says that a Pre-regular configuration first formed during a cautious move
lies in every critical set computed during that move. `intercept_of_cover` (Thm 5.1.2,
Lemma 5.1.3 and Cor 5.1.5 over event runs, `AsyncPreRegularIntercept`, #1067) turns cover into
freezing. The configuration is new because no configuration with a cautious job is Pre-regular
(`not_preRegular_of_cautiousJob`).

| Source | Lean statement | Status |
| --- | --- | --- |
| §4.2 (test order of Algorithm UCF) | `not_preRegular_of_cautiousJob` | PROVED |
| §4.2 and §5.1–5.2 | `exists_critOk_std` | PROVED (via `intercept_of_cover` #1067 and `exists_critCover_std` #1068, both sorry-free) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- A configuration with a cautious job is not Pre-regular: Algorithm UCF tests Pre-regular
before any cautious procedure (§4.2, p. 32). -/
theorem not_preRegular_of_cautiousJob {W : WalkerRule} {Fs : FinishRule} {S : Finset P}
    {j : Bool × Finset P} (h : cautiousJob W Fs S = some j) : ¬ IsPreRegular S := by
  intro hP
  unfold cautiousJob at h
  by_cases hR : IsRegular S
  · simp [hR] at h
  · simp [hR, hP] at h

theorem exists_critOk_std :
    ∃ Cr : CritRule, CritEquivariant Cr ∧ ∀ n, 5 < n → CritOk stdWalker stdFinish Cr n := by
  obtain ⟨Cr, hEq, hC⟩ := exists_critCover_std
  refine ⟨Cr, hEq, fun n hn => ⟨(hC n hn).annulus_stop, (hC n hn).finite_stops, ?_⟩⟩
  intro tg hT r start t dir movers hF hp hI hP
  refine intercept_of_cover hn hT r hF hp hI
    (fun s h1 h2 => (hC n hn).cover hT r hF hp hI hP s h1 h2) ?_
  intro s h1 h2 heq
  exact not_preRegular_of_cautiousJob (hp.2 s h1 h2).1 (heq ▸ hP)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
