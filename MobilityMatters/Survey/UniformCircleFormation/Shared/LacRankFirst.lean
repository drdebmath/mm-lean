module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03

@[expose] public section

/-!
# Shared fact: rank from the least clockwise angle is rank from that point

Source: elementary clockwise-angle arithmetic. The statement `lac_rank_first` was proved identically
in eight files of `Survey/UniformCircleFormation`, each for its own private `lacRank`; this lemma
states it on the underlying filter cardinality (cleanup task #5007).

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no paper statement) | `ucf_lac_rank_first` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
open MobilityMatters.Plane

/-- If `p` has the least clockwise angle from `b` among the points of `A`, the number of points of
`A` with smaller angle from `b` than `x` is the number of points with smaller angle from `p`. -/
theorem ucf_lac_rank_first {A : Finset P} {c b p : P} (hc : center A = c)
    (hp : ∀ z ∈ A, cw c b p ≤ cw c b z) {x : P} (hx : x ∈ A) :
    (A.filter fun y => cw c b y < cw c b x).card =
      (A.filter fun z => cw (center A) p z < cw (center A) p x).card := by
  have hangle : ∀ z ∈ A, cw c p z = cw c b z - cw c b p := by
    intro z hz
    obtain ⟨hp0, hp1⟩ := ucf_cw_mem c b p
    obtain ⟨hz0, hz1⟩ := ucf_cw_mem c b z
    have h := hp z hz
    rw [ucf_cw_trans c b p z, ucf_tm_nonneg (by linarith) (by linarith)]
  congr 1
  apply Finset.filter_congr
  intro z hz
  rw [hc, hangle z hz, hangle x hx, sub_lt_sub_iff_right]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
