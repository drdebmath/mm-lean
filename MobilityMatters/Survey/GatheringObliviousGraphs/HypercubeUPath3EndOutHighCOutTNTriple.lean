module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BoutDestFlip
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GoodNone
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Doutviewbit
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3TNShared

@[expose] public section

/-!
# Hypercubes, round robin: geometry of the move that reduces three sites

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2025Gathering], Corollary 1 p.8 (helper for #1455) | `tn_triple_guard` | PROVED |

Proof: the frame is chosen from the shape of the three occupied words. If the two other
sites are far apart (Hamming distance at least `3`, or `2` when `forbidTwo` is false), any
frame works, since they both stay. Otherwise they are one flip apart (or two, when
`forbidTwo`). If the active site `s` has both other sites as neighbours (`s` the centre of a
`P₃`), the frame that maps the reference directions `a, b` to theirs gives the view of `hC`;
if it has exactly one neighbour `p` and `q` is a neighbour of `p`, the frame gives the view of
`hE`; if `q` is two flips from `p`, the hook view of `hHook`. If `s` has no occupied
neighbour, nothing can be landed on. The frames are built from `Equiv.swap`; views are
compared through their occupied relative words (`frame_match`).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTNTriple

open MobilityMatters.Formalization

open MobilityMatters.Assemble.ObliviousGraphGathering

open MobilityMatters.Survey.GatheringObliviousGraphs
export MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3TNShared (flipR Good hd flipR_at flipR_ne flipR_flipR_self flipR_comm flipR_inj hdest_some hview_none' view_match frame_eq_iff frame_match ex3 ex_cov dec_perm perm2 perm3 q_of_mem q_of_not_mem near1 near2 inj_update good_of_two good_of_far good_none good_both good_one_E good_one_hook core tn_triple_guard)

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTNTriple
