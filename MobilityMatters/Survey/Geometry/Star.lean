module

public import MobilityMatters.Techniques.Search.Star

@[expose] public section

/-! Compatibility import for the original star geometry API (task 447).
New proofs import `MobilityMatters.Techniques.Search.Star` directly. -/

namespace MobilityMatters.Survey.Geometry.Star

export MobilityMatters.Techniques.Search.Star
  (rayPoint_zero dist_rayPoint_same dist_rayPoint_zero norm_rayPoint
   kap kap' kap_lt_one kap_lt_kap'
   kap'_lt_one cos_dich cos_other sep
   sep_continuous sep_rayPoint sep_self sep_zero
   eq_zero_of_sep sep_other_neg sep_self_pos rayPoint_ne
   rayPoint_ne_zero continuousOn_of_lip crossing)

end MobilityMatters.Survey.Geometry.Star
