module

public import MobilityMatters.Formalization.Bound.LinearSearch.LineEmerging
public import MobilityMatters.Survey.LinearSearch.Proofs

@[expose] public section

/-!
# Rows of the variant `line-emerging`: one robot, a target that emerges at an unknown time

[Georgiou2026Emerging] (arXiv v1), Theorem 1 (Section 3, with Lemma 3, pp. 9-10), for one robot and the fully-informed ratio
(time over `max{|x|, τ}`).  The model is `EmergingModels.model_line_emerging` (audit: hub task #869).

| Source | Lean name | Status |
|---|---|---|
| Theorem 1, upper bound `9` | `obligation_Georgiou2026Emerging_line_emerging_0_at_model` | PROVED |
| Theorem 1, lower bound `9` (the adversary takes `τ = 0`, [BaezaYates1993Searching]) | `obligation_lb_Georgiou2026Emerging_line_emerging_0_at_model` | PROVED |
| Theorem 1, the ratio `9` is optimal | `obligation_optimal_time_line_emerging_at_model` | PROVED |
| Theorem 1, the emergence-aware ratio | none | NOT STATED here (the rows are booked on the fully-informed ratio) |

**The strategy.** The robot walks the doubling path of [BaezaYates1993Searching] and never stops: trip
`j` turns at the distance `2^j`, on the right for even `j` and on the left for odd `j`.  A target `x`
that emerges at `s` is found on the outward leg of a trip `j` of its side, at the time
`2 (2^j - 1) + |x|`.  Let `j` be the first such trip with `|x| ≤ 2^j` and that time at least `s`
(`doubling_revisits`).  If `j ≤ 1` the time is at most `2 + |x|`.  Otherwise trip `j - 2` fails one of
the two conditions: it is too short, and the time is below `9 |x|`, or it passed `x` before `s`, and
the time is at most `9 s`.

**The lower bound** is the classical one, moved by `Emergence.rneeds_of_present`; the lower bound of
the classical model is attained by the argument of `Proofs.nine_le_T`.

**Deviations.** Those of the model: `|x| ≥ 1`, deterministic strategies only, and a target that the
robot recognises exactly when it stands on it at a time `≥ τ`.  The zig-zag of Lemma 3 (base `b = 2`)
has a turn at `(-2)^i` for every integer `i`; the path here has the turns `i ≥ 0` only, which is enough
for `|x| ≥ 1`.  The bound is proved directly, not through the ratio `1 + 2b²/(b - 1)` of a general base.
-/

namespace MobilityMatters.Survey.LinearSearch.Rows.LineEmerging

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Emergence
open MobilityMatters.Assemble.Search.Compose (dist_start_hidden hidden_eq_linePoint)
open MobilityMatters.Survey.LinearSearch
open MobilityMatters.Survey.LinearSearch.Proofs

/-- Trips `j` and `j + 2` are on the same side. -/
theorem tripSide_add_two_mul (i m : ℕ) : tripSide (i + 2 * m) = tripSide i := by
  simp [tripSide, Nat.even_add]

/-- Every point lies on the side of trip `0` or of trip `1`. -/
theorem exists_tripSide (x : ℝ) : ∃ i : ℕ, i ≤ 1 ∧ tripSide i * |x| = x := by
  rcases le_total 0 x with h | h
  · exact ⟨0, by omega, by simp [tripSide, abs_of_nonneg h]⟩
  · exact ⟨1, le_rfl, by simp [tripSide, abs_of_nonpos h]⟩

/-- **The doubling path returns to every point in time**: for a point `x` with `|x| ≥ 1` and every
time `s ≥ 0`, the robot is at `x` at some time between `s` and `9 max{|x|, s}`. -/
theorem doubling_revisits (x s : ℝ) (hx : 1 ≤ |x|) :
    ∃ t, 0 ≤ t ∧ s ≤ t ∧ t ≤ 9 * max |x| s ∧ doublingPos t = x := by
  classical
  obtain ⟨i, hi, hside⟩ := exists_tripSide x
  have hex : ∃ m : ℕ, |x| ≤ turnDist (i + 2 * m) ∧ s ≤ tripStart (i + 2 * m) + |x| := by
    obtain ⟨m, hm⟩ := exists_nat_gt (max |x| s)
    have h1 := (le_max_left |x| s).trans_lt hm
    have h2 := (le_max_right |x| s).trans_lt hm
    have hp : (m : ℝ) + 1 ≤ turnDist (i + 2 * m) := by
      have h := two_pow_ge (i + 2 * m)
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      push_cast at h
      show (m : ℝ) + 1 ≤ (2 : ℝ) ^ (i + 2 * m)
      linarith
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    refine ⟨m, by linarith, ?_⟩
    simp only [tripStart]
    linarith
  obtain ⟨hd, hs⟩ := Nat.find_spec hex
  have hmin : ∀ n < Nat.find hex, ¬ _ := fun n hn => Nat.find_min hex hn
  generalize Nat.find hex = m at hd hs hmin
  have h0 := tripStart_nonneg (i + 2 * m)
  have hl := le_max_left |x| s
  have hr := le_max_right |x| s
  refine ⟨tripStart (i + 2 * m) + |x|, by linarith, hs, ?_, ?_⟩
  · rcases m with _ | n
    · have hj : tripStart (i + 2 * 0) ≤ 2 := by
        have h := tripStart_mono (i := i + 2 * 0) (j := 1) (by omega)
        have h1 : tripStart 1 = 2 := by norm_num [tripStart, turnDist]
        linarith
      linarith
    · have hP : (1 : ℝ) ≤ turnDist (i + 2 * n) := one_le_pow₀ (by norm_num)
      have h4 : turnDist (i + 2 * (n + 1)) = 4 * turnDist (i + 2 * n) := by
        simp only [turnDist]
        rw [show i + 2 * (n + 1) = i + 2 * n + 2 by ring, pow_add]
        ring
      have hf := hmin n (Nat.lt_succ_self n)
      simp only [tripStart, h4] at hf ⊢
      by_cases hc : |x| ≤ turnDist (i + 2 * n)
      · have hlt := not_le.1 fun h => hf ⟨hc, h⟩
        linarith
      · have hlt := not_le.1 hc
        linarith
  · rw [doublingPos_out _ (by linarith) (i + 2 * m) (by linarith) (by linarith),
      tripSide_add_two_mul, add_sub_cancel_left]
    exact hside

/-- **The doubling strategy revisits every target** of the parts of the line, within nine times
`max{|x|, s}` after every time `s`. -/
theorem doubling_revisits_parts :
    Revisits .search Models.parts_line doublingSearchStrategy := by
  intro w hw _ _ s _
  have hcard : w.faulty.card ≤ 0 := hw.card_faulty
  have hempty : w.faulty = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
  obtain ⟨-, -, hdom, -, -, -⟩ := hw
  obtain ⟨hh1, hlex, -, hstart, -⟩ := hdom
  have hx : 1 ≤ |w.hidden 0| := hlex
  obtain ⟨t, -, hst, htD, htx⟩ := doubling_revisits (w.hidden 0) s hx
  refine ⟨⟨0, Nat.one_pos⟩, t, by simp [hempty], hst, ?_, ?_⟩
  · rw [dist_start_hidden w hstart hh1]
    exact htD
  · show !₂[doublingPos t, 0] = w.hidden
    rw [hidden_eq_linePoint hh1, htx]

/-- **A well-formed instance of the line has its target at distance at least `1`.** -/
theorem one_le_dist (w : SearchInstance) (hw : Compose.WellFormed Models.parts_line w) :
    1 ≤ dist w.start w.hidden := by
  obtain ⟨-, -, hdom, -, -, -⟩ := hw
  obtain ⟨hh1, hlex, -, hstart, -⟩ := hdom
  rw [dist_start_hidden w hstart hh1]
  exact hlex

/-- Some emerging instance is admitted by the doubling strategy: the target at `1`, present from the
start. -/
theorem exists_admitted : ∃ e : EmergingInstance,
    Compose.WellFormed Models.parts_line e.w ∧ e.w.k = doublingSearchStrategy.k :=
  have hw := lineInst_wellFormed (y := 1) (by norm_num)
  ⟨⟨lineInst 1, 0, le_rfl, one_le_dist _ hw⟩, hw, rfl⟩

/-- **[Georgiou2026Emerging], Theorem 1, upper bound**: one robot finds the emerging target within
nine times `max{|x|, τ}`, by the doubling strategy. -/
theorem obligation_Georgiou2026Emerging_line_emerging_0_at_model :
    Claims.linear_search.obligation_Georgiou2026Emerging_line_emerging_0_at_model :=
  rclaim_of_revisits doublingSearchStrategy doublingSearchStrategy_admissible
    (fun _ _ _ => rfl) doubling_revisits_parts exists_admitted

/-- **[Georgiou2026Emerging], Theorem 1, lower bound**: no strategy of one robot has a ratio below
`9`, since the adversary may let the target be present from the start. -/
theorem obligation_lb_Georgiou2026Emerging_line_emerging_0_at_model :
    Claims.linear_search.obligation_lb_Georgiou2026Emerging_line_emerging_0_at_model :=
  rneeds_of_present one_le_dist (fun _ _ => Iff.rfl)
    (fun _ _ => rfl)
    obligation_lb_BaezaYates1993Searching_line_0

/-- **[Georgiou2026Emerging], Theorem 1**: the ratio `9` is optimal for one robot and an emerging
target. The doubling strategy has the ratio exactly `9`, and no strategy does better. -/
theorem obligation_optimal_time_line_emerging_at_model :
    Claims.linear_search.obligation_optimal_time_line_emerging_at_model := by
  refine ⟨?_, obligation_lb_Georgiou2026Emerging_line_emerging_0_at_model⟩
  obtain ⟨e, he, hk⟩ := exists_admitted
  exact ⟨⟨EStrategy.ofStrategy doublingSearchStrategy,
      admissibleE_ofStrategy doublingSearchStrategy_admissible fun _ _ _ => rfl⟩,
    trivial, trivial, trivial, fun _ => rfl, ⟨⟨e, he⟩, hk⟩,
    fun w hw => withinInformed_of_revisits doubling_revisits_parts w.1 w.2 hw⟩

end MobilityMatters.Survey.LinearSearch.Rows.LineEmerging
