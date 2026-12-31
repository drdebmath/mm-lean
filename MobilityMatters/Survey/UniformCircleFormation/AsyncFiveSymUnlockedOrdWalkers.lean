module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FsfFootSelf
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveAsymClassify

@[expose] public section

/-!
# Five robots in ASYNC, ordinary unlocked walkers: the walkers are walkersOnSEC

Source: Flocchini2017Uniform (arXiv), proof of Thm 5.4.3, p. 73 (the walkers for `n = 5`).
A Valid chain link lies on `SEC`, so every footprint is the point itself and `footSet A = A`.
An axis of symmetry gives `alphaMin A = betaMin A` (`fac_axis_min`), so `A` is not Uni-aperiodic;
the Bi-aperiodic walker case is excluded by `hb`. Hence `walkersOnSEC5 A = walkersOnSEC A`, a
subset of `A` (`pickClass` returns a filter of `A` or `∅`), and the filter is the whole set.

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 73–75 (subtask of #1657) | `fsuo_walkers` | PROVED |
| helper: a point on `SEC` is its own footprint | `fsuow_foot_self` | PROVED (thin application of `mlg_foot_self`, AsyncManyLinkGeometry) |
| helper: `walkersOnSEC S ⊆ S` | `fsuow_walkers_sub` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- A point on `SEC(S)` of a set with positive radius is its own footprint: `foot S x = x`.
In `fsuo_walkers` this gives `footSet A = A` for a Valid chain link and lets the walker
filter of `fiveWalker` be read on the points themselves. -/
theorem fsuow_foot_self {S : Finset P} {x : P} (hr : 0 < radius S) (h : OnSEC S x) :
    foot S x = x :=
  mlg_foot_self hr h

/-- The standard walkers are points of the set: `walkersOnSEC S ⊆ S`, since every branch is
`∅` or a `pickClass` filter of `S`. Used in `fsuo_walkers` for the inclusion
`walkersOnSEC A ⊆ fiveWalker A`. -/
theorem fsuow_walkers_sub (S : Finset P) : walkersOnSEC S ⊆ S := by
  intro x hx
  unfold walkersOnSEC pickClass at hx
  split_ifs at hx <;> first | exact (Finset.mem_filter.1 hx).1 | simp at hx

/-- Thm 5.4.3 (p. 73), ordinary unlocked walkers: for a Valid chain link `A` (five points on
`SEC`) with an axis `v`, outside the Bi-aperiodic walker case `hb`, the five-robot walkers are
the standard ones, `fiveWalker A = walkersOnSEC A`. The axis excludes the Uni-aperiodic
branches of `walkersOnSEC5` (`fac_axis_min`); `hb` excludes the Bi-aperiodic branch. -/
theorem fsuo_walkers {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v) (hb : ¬ FiveBiWalkerCase (footSet A)) :
    fiveWalker A = walkersOnSEC A := by
  obtain ⟨hcard, hA, hsec, -, -⟩ := h
  have hr := ft_radius_pos hA
  have hne : A.Nonempty := Finset.card_pos.1 (by omega)
  have hfootA : footSet A = A := by
    unfold footSet
    conv_rhs => rw [← Finset.image_id (s := A)]
    exact Finset.image_congr (fun x hx => fsuow_foot_self hr (hsec x hx))
  have hw5 : walkersOnSEC5 A = walkersOnSEC A := by
    unfold walkersOnSEC5
    have hb' : ¬ FiveBiWalkerCase A := by rwa [hfootA] at hb
    rw [ite_eq_right (fun h => h.2.2 (fac_axis_min hA hne ⟨v, hvA⟩)),
      ite_eq_right (fun h => hb' h.2)]
  unfold fiveWalker
  rw [hfootA, hw5]
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hf⟩
    rwa [fsuow_foot_self hr (hsec x hx)] at hf
  · intro hx
    have hxA := fsuow_walkers_sub A hx
    exact ⟨hxA, by rw [fsuow_foot_self hr (hsec x hxA)]; exact hx⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
