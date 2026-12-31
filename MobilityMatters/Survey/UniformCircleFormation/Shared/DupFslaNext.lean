module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases

@[expose] public section

/-!
# Five robots in ASYNC: the clockwise successor read from angles at a fixed point

Shared by `AsyncFiveSymLockedAngles` and `AsyncFiveSymLockedTargets` (hub #6651). Source:
Flocchini2017Uniform, proof of Theorem 5.4.3, pp. 73-75.

| Source | Lean statement | Status |
| --- | --- | --- |
| helper: clockwise successor read from angles at a fixed point | `fsla_next` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The clockwise successor of `y` in `S`, read from the clockwise angles at a fixed point `e`:
the point `m` with the next larger angle. -/
theorem fsla_next {S : Finset P} (hC : ¬ IsCoRadial S) {e y m : P} (hy : y ∈ S) (hm : m ∈ S)
    (hlt : cw (center S) e y < cw (center S) e m)
    (hmin : ∀ z ∈ S, cw (center S) e y < cw (center S) e z →
      cw (center S) e m ≤ cw (center S) e z) :
    cwNext S y = m := by
  have hmy : m ≠ y := by
    rintro rfl
    exact lt_irrefl _ hlt
  refine fc_next_eq hC (Finset.mem_erase.2 ⟨hmy, hm⟩) (fun z hz => ?_)
  obtain ⟨hzy, hzS⟩ := Finset.mem_erase.1 hz
  rw [mht_cw_ge hlt.le]
  rcases lt_trichotomy (cw (center S) e z) (cw (center S) e y) with h | h | h
  · rw [mht_cw_lt h]
    linarith [(fc_cw_mem (center S) e m).2, (fc_cw_mem (center S) e z).1]
  · exact absurd (fc_theta_inj hC hzS hy h) hzy
  · rw [mht_cw_ge h.le]
    linarith [hmin z hzS h]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
