module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacRankFirst
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01

@[expose] public section

/-!
# Shared fact: the rank-preserving order isomorphism between two non-co-radial sets

Source: elementary clockwise-angle arithmetic. The statement `lac_sorted_iso` was proved
identically in eight files of `Survey/UniformCircleFormation`, each for its own private
`lacRank` (the number of points with smaller clockwise angle from the cut); this lemma
states it on the underlying filter cardinalities (cleanup task #5152). The order
isomorphism itself is the `acc_iso` form supplied by the caller, reindexed by
`ucf_lac_rank_first`; the caller supplies its own `acc_iso` and `mlg_iso_congr`
(some files carry private copies, so this module imports neither).

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no paper statement) | `ucf_lac_sorted_iso` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
open MobilityMatters.Plane

/-- Two non-co-radial sets with the same centre and the same cardinality admit an order
isomorphism preserving the rank from a common cut `b`: the `i`-th point of `A` in
clockwise order from `b` is sent to the `i`-th point of `B`. -/
theorem ucf_lac_sorted_iso {A B : Finset P} {c b : P} (hcA : center A = c)
    (hcB : center B = c) (hCA : ¬ IsCoRadial A) (hCB : ¬ IsCoRadial B)
    (hcard : B.card = A.card) (hne : A.Nonempty)
    (hiso : ∀ {x y : P}, x ∈ A → y ∈ B → IsOrderIso A B (fun z =>
      cwSeq B y ((A.filter fun w => cw (center A) x w < cw (center A) x z).card)))
    (hcongr : ∀ {f g : P → P}, IsOrderIso A B f → (∀ x ∈ A, f x = g x) → IsOrderIso A B g) :
    ∃ g, IsOrderIso A B g ∧ ∀ x ∈ A,
      (B.filter fun y => cw c b y < cw c b (g x)).card =
        (A.filter fun y => cw c b y < cw c b x).card := by
  have hneB : B.Nonempty := Finset.card_pos.1 (hcard ▸ Finset.card_pos.2 hne)
  obtain ⟨p, hp, hpmin⟩ := Finset.exists_min_image A (cw c b) hne
  obtain ⟨t, ht, htmin⟩ := Finset.exists_min_image B (cw c b) hneB
  let g := fun x => cwSeq B t ((A.filter fun y => cw c b y < cw c b x).card)
  have hg : IsOrderIso A B g :=
    hcongr (hiso hp ht) (fun x hx => by
      dsimp [g]
      rw [ucf_lac_rank_first hcA hpmin hx])
  refine ⟨g, hg, ?_⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := ucf_seq_surj hCA hp hx
  have hR : (A.filter fun y => cw c b y < cw c b (cwSeq A p i)).card = i := by
    rw [ucf_lac_rank_first hcA hpmin (fc_seq_mem hp i), fc_seq_rank hCA hp i hi]
  show (B.filter fun y => cw c b y < cw c b
      (cwSeq B t ((A.filter fun y => cw c b y < cw c b (cwSeq A p i)).card))).card =
    (A.filter fun y => cw c b y < cw c b (cwSeq A p i)).card
  rw [hR, ucf_lac_rank_first hcB htmin (fc_seq_mem ht i)]
  exact fc_seq_rank hCB ht i (by omega)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
