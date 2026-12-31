module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03

@[expose] public section

/-!
# Shared: the clockwise angle between two points seen from a reference point

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, §4.1 and Lemmas 5.3.11 (pp. 66–68), Thm 5.4.3 (pp. 73–75) (helper) | `ucf_cw_cases` | PROVED |

Replaces the identical proofs `fasf_cw_cases` (AsyncFiveAsymSymFinish), `fsuo_cw_cases`
(AsyncFiveSymUnlockedOrdLanding), `acc_cw_cases` (AsyncManyLinkConcordance), `mslc_cw_cases`
(AsyncManyLinkSymLandingCorr) and `mwo_cw_cases` (AsyncManyLinkSymWalkerOrder), which are now thin
applications of `ucf_cw_cases`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The two possible relations between the clockwise angles from `b` to `x` and from `b` to `w` about `c`, and the corresponding value of `cw c x w`. Either `cw c b x ≤ cw c b w` and `cw c x w = cw c b w - cw c b x`, or `cw c b w < cw c b x` and `cw c x w = cw c b w - cw c b x + 2 * Real.pi`, the extra turn accounting for going clockwise past the reference direction. No distinctness hypothesis is needed. -/
theorem ucf_cw_cases (c b x w : P) :
    (cw c b x ≤ cw c b w ∧ cw c x w = cw c b w - cw c b x) ∨
    (cw c b w < cw c b x ∧ cw c x w = cw c b w - cw c b x + 2 * Real.pi) := by
  obtain ⟨hx0, hx1⟩ := ucf_cw_mem c b x
  obtain ⟨hw0, hw1⟩ := ucf_cw_mem c b w
  rw [ucf_cw_trans c b x w]
  rcases le_or_gt (cw c b x) (cw c b w) with h | h
  · exact Or.inl ⟨h, ucf_tm_nonneg (by linarith) (by linarith)⟩
  · exact Or.inr ⟨h, ucf_tm_neg (by linarith) (by linarith)⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
