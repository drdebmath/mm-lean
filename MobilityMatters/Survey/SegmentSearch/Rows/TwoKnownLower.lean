module

public import MobilityMatters.Formalization.Bound.SegmentSearch.TwoKnown
public import MobilityMatters.Survey.SegmentSearch.Lemmas.ShorelineTwoLower
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Two robots, known distance: the lower bound `1 + √3 + π/6` (task #6829)

[Kranakis2026Segment] Theorem 2.1 (p. 3), lower half: for every known `d > 0`, no two robots of speed
at most one that start at `O` see every target at distance `d` before time `(1 + √3 + π/6) d`.

**The row is conditional.** The source derives it (pp. 6-7) from Lemma 2.5, proved there, and
Theorem 2.4 (p. 6), cited without proof from [Dobrev2020Shoreline] Theorem 3 (p. 89). That theorem is
the explicit hypothesis `ShorelineTwoLower` (`Lemmas/ShorelineTwoLower.lean`). Until it is proved, the
row stays STATED ONLY.

Proof. Theorem 2.4 gives a direction `u` whose tangent line `⟪u, x⟫ = d` no robot touches before time
`(1 + √3 + π/6 - ε) d`. When the target `d u` is seen, a robot is on or beyond that line, so by
continuity a robot has touched the line by then (Lemma 2.5).

The model is `modelKnown .all 2 d`: the pair of paths may depend on `d` but not on the target, and the
cost is the first detection time divided by `d`. The row speaks of solvers only, since a missed target
has ratio `+∞` in the source. Solvers exist (`TwoKnownUpper.two_known_upper`, task #6822);
`known_ray_witness` has an admitted instance, a target detected at cost one and a team that fails.

## Table (source → Lean name → status)

| Source | Lean name | Status |
|---|---|---|
| [Kranakis2026Segment] Thm 2.4 (p. 6) = [Dobrev2020Shoreline] Thm 3 (p. 89) | `ShorelineTwoLower` | STATED ONLY (the hypothesis) |
| [Kranakis2026Segment] Lemma 2.5 (p. 6) | `tangent_touched_of_seenAt` | PROVED (private; same content as `contact_of_seenAt` in `Rows/AnyLower.lean`) |
| [Kranakis2026Segment] Thm 2.1 (p. 3), lower bound, row `obligation_lb_Kranakis2026Segment_two_known_0_at_model` | `Claims.segment_search.obligation_lb_Kranakis2026Segment_two_known_0_of_shoreline` | PROVED (CONDITIONAL: [Dobrev2020Shoreline] Theorem 3, p. 89) |
| [Kranakis2026Segment] Thm 2.1 (p. 3), upper bound | — | NOT FORMALISED here (task #6822) |
-/

namespace MobilityMatters.Assemble.SegmentSearch
open Set
open scoped RealInnerProductSpace

/-- [Kranakis2026Segment] Lemma 2.5 (p. 6): if the target `d • u` is seen at time `t`, a robot has
touched the line `⟪u, x⟫ = d`, tangent at the target, by time `t`. -/
private theorem tangent_touched_of_seenAt {T : Team 2} {u : P} {d t : ℝ} (hd : 0 < d)
    (hu : ‖u‖ = 1) (ht : 0 ≤ t) (h : seenAt .all T (d • u) t) :
    ∃ i, ∃ s ∈ Icc (0 : ℝ) t, ⟪u, (T i).pos s⟫ = d := by
  obtain ⟨i, j, _, a, ha, hx⟩ := h
  have hsum : d = (1 - a) * ⟪u, (T i).pos t⟫ + a * ⟪u, (T j).pos t⟫ := by
    have := congrArg (fun z => ⟪u, z⟫) hx
    simpa [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu] using this
  obtain ⟨m, hm⟩ : ∃ m, d ≤ ⟪u, (T m).pos t⟫ := by
    by_contra! hlt
    have h1 := hlt i
    have h2 := hlt j
    rcases ha.1.eq_or_lt with h0 | h0
    · rw [← h0] at hsum; linarith
    · nlinarith [mul_pos h0 (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 ha.2) (sub_pos.2 h1).le]
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc ht
    (continuous_const.inner (T m).lip.continuous).continuousOn
    (show d ∈ Icc ⟪u, (T m).pos 0⟫ ⟪u, (T m).pos t⟫ from ⟨by simpa [(T m).start] using hd.le, hm⟩)
  exact ⟨m, s, hs, hs'⟩

end MobilityMatters.Assemble.SegmentSearch

namespace Claims.segment_search
open MobilityMatters.Assemble.SegmentSearch

/-- PROVED (CONDITIONAL: [Dobrev2020Shoreline] Theorem 3, p. 89). [Kranakis2026Segment] Theorem 2.1
(p. 3), lower bound: for every known `d > 0`, every pair of robots that sees all targets at distance
`d` sees some of them no earlier than time `(1 + √3 + π/6 - ε) d`. -/
theorem obligation_lb_Kranakis2026Segment_two_known_0_of_shoreline (h : ShorelineTwoLower) :
    obligation_lb_Kranakis2026Segment_two_known_0_at_model := by
  intro d hd M T hsol ε hε
  obtain ⟨u, hu, hline⟩ := h d hd (T 0) (T 1) ε hε
  have hx : ‖d • u‖ = d := by rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hd]
  obtain ⟨ht, hseen⟩ := (detTime_isLeast (hsol ⟨d • u, hx⟩)).1
  obtain ⟨i, s, hs, hhit⟩ := tangent_touched_of_seenAt hd hu ht hseen
  refine ⟨⟨d • u, hx⟩, (hline s hs.1 ?_).trans (div_le_div_of_nonneg_right hs.2 hd.le)⟩
  fin_cases i
  · exact Or.inl hhit
  · exact Or.inr hhit

end Claims.segment_search
