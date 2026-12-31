module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleAlgorithm
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFsroPrefOne
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFsroPrefDir

@[expose] public section

/-!
# Order-preserving correspondence from a relocation

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform arXiv, sorting argument in Proposition 4.1.20, PDF p. 30 | `fro_finish_corr` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- If `w` follows `z` before the anchor `a` clockwise from `z`, then `w` is above `z` from `a`. -/
theorem fro_pref_one {c a w z : P} (hz : argAt c a ≠ argAt c z) (hzw : cw c z w < cw c z a) :
    cw c a z ≤ cw c a w := dup_fsro_pref_one hz hzw

theorem fro_pref_dir {c a e w z : P} (hz : argAt c a ≠ argAt c z) (hza : cw c z w < cw c z a)
    (hze : cw c z w < cw c z e) :
    (cw c a z < cw c a e ↔ cw c a w < cw c a e) := dup_fsro_pref_dir hz hza hze

/-- Two points of one main sector of `E` have the same external points above them, clockwise
from any anchor `a ∈ E`. -/
theorem fro_pref {c a : P} {E : Finset P} (ha : a ∈ E) {z w : P}
    (hz : argAt c a ≠ argAt c z) (hw : argAt c a ≠ argAt c w) (h : SameSector c E z w)
    {e : P} (he : e ∈ E) : (cw c a z < cw c a e ↔ cw c a w < cw c a e) := dup_fsro_pref ha hz hw h he

theorem fro_sector_of_pref_dir {c a : P} {E : Finset P} {p q : P}
    (hp : ∀ e ∈ E, argAt c e ≠ argAt c p) (hpq : cw c a p ≤ cw c a q)
    (hiff : ∀ e ∈ E, (cw c a p < cw c a e ↔ cw c a q < cw c a e)) :
    ∀ e ∈ E, cw c p q < cw c p e := dup_fsro_sector_of_pref_dir hp hpq hiff

/-- Conversely, two points off the rays of `E` with the same external points above them
(clockwise from a fixed anchor) lie in the same main sector of `E`. -/
theorem fro_sector_of_pref {c a : P} {E : Finset P} {p q : P}
    (hp : ∀ e ∈ E, argAt c e ≠ argAt c p) (hq : ∀ e ∈ E, argAt c e ≠ argAt c q)
    (hiff : ∀ e ∈ E, (cw c a p < cw c a e ↔ cw c a q < cw c a e)) : SameSector c E p q := dup_fsro_sector_of_pref hp hq hiff

theorem fro_rank_lt {A : Finset P} {c a x y : P} (hx : x ∈ A) (h : cw c a x < cw c a y) :
    (A.filter fun z => cw c a z < cw c a x).card <
      (A.filter fun z => cw c a z < cw c a y).card := dup_fsro_rank_lt hx h

/-- Clockwise order from an anchor is the order of the ranks. -/
theorem fro_rank_iff {A : Finset P} {c a x y : P} (hx : x ∈ A) (hy : y ∈ A) :
    cw c a x < cw c a y ↔
      (A.filter fun z => cw c a z < cw c a x).card <
        (A.filter fun z => cw c a z < cw c a y).card := dup_fsro_rank_iff hx hy

/-- The clockwise sequence from `a` runs through all of a non-co-radial set. -/
theorem fro_seq_surj {A : Finset P} (hC : ¬ IsCoRadial A) {a : P} (ha : a ∈ A) {x : P}
    (hx : x ∈ A) : ∃ i < A.card, cwSeq A a i = x := dup_fsro_seq_surj hC ha hx

/-- A relocation admits an order-preserving within-sector correspondence. -/
theorem fro_finish_corr {S F : Finset P} (hS : IsValid S) (hF : IsRelocation S F) :
    ∃ g, IsFinishCorr S g F := dup_fsro_finish_corr hS hF

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
