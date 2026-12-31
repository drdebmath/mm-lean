module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveFinishCorr

@[expose] public section

/-!
# Uniform circle formation in ASYNC, five robots: correspondence with the finish set

Source: [Flocchini2017Uniform] (arXiv version), Proposition 4.1.20 and Theorem 5.4.3 (p. 74).

| Source | Lean name | Status |
|---|---|---|
| Prop. 4.1.20 / Thm. 5.4.3 (p. 74), five robots: the finish set admits a correspondence | `fiveFinish_has_corr` | PROVED (from `fiveFinish_corr`, #1258/#1312) |

Proof: `IsReady` gives a nonempty internal set (the witness relocation class contains its
representative); for an internal `x`, `fiveFinish S x` lies on the SEC, so `fiveFinish S x ≠ x`,
which rules out the fallback branch of `fiveFinish` and yields the chosen correspondence.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The five-robot finish set admits a correspondence for every Valid and Ready configuration. -/
theorem fiveFinish_has_corr {S : Finset P} (hn : S.card = 5) (hS : IsValid S) (hR : IsReady S) :
    ∃ g, IsFinishCorr S g (finishSet5 S) := by
  obtain ⟨R, ⟨f, -, hRf⟩, y, hy, hRcl⟩ := hR.2
  have hyR : y ∈ R := by rw [hRcl]; exact Finset.mem_filter.2 ⟨hy, rfl⟩
  obtain ⟨x, hx, -⟩ := Finset.mem_image.1 (hRf ▸ hyR)
  have hon := (fiveFinish_corr S hn hS hR).2 x hx
  have hne : fiveFinish S x ≠ x := fun h => (fc_int_mem hx).2 (h ▸ hon)
  unfold fiveFinish at hne
  split at hne
  next h =>
    obtain ⟨g, hg, -⟩ := Classical.choose_spec h.exists
    exact ⟨g, hg⟩
  next => exact (hne rfl).elim

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
