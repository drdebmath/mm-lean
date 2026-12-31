module

public import MobilityMatters.Formalization.Bound.LinearSearch.LineThreeEmerging
public import MobilityMatters.Techniques.LinePlan.Motions

@[expose] public section

/-!
# Rows of the variant `line-three-emerging`: three wireless robots, lower bound `3.2822`

[Georgiou2026Emerging] (arXiv v1), Theorem 10 (Section 5.3, with Lemmas 14-16, pp. 47-50), for three
wireless robots and the fully-informed ratio (time over `max{|x|, τ}`).  The model is
`EmergingModels.model_line_three_emerging` (audit: hub task #870).

| Source | Lean name | Status |
|---|---|---|
| Theorem 10, fully-informed ratio at least `3.2822` | `obligation_lb_Georgiou2026Emerging_line_three_emerging_0_at_model` | PROVED |
| Lemma 14, at `C = 3.2822`, `r = 7.02` | `exists_outward` | PROVED |
| Lemmas 15 and 16, at the constants below | `no_paths_of_outward` | PROVED |
| Lemmas 14-16 for general constants | none | NOT STATED |
| Theorem 10, the exact root `α ≈ 3.282305` of `C³ - C² + 5C - 41` | none | NOT STATED (the survey's row has the rounded value) |
| Theorem 10, emergence-aware ratio | none | NOT STATED here (the row is booked on the fully-informed ratio) |

**From the model to three paths** (`exists_paths`).  Before the first detection the robots follow the
paths `p i` of one reference run, whose target emerges at the time `100`.  On the input `(x, τ)` let `d`
be the first detection.  Some path is at `x` at the time `d`, and robot `i` still has to walk from
`p i d` to `x`, so `d + |p i d - x| ≤ C max{|x|, τ}` (`Meets`).

**The contradiction**, with `C = 3.2822` and exact rational constants.
1. The inputs `(±7.02, 0)`: the robot that is first at one of the two points is there by the time
   `(C - 2) 7.02`, so on its side `σ` it has `σ p i t ≥ t - 1.981044` up to the time `7.02`.
2. The input `(-σ 5.2822, 0)` is detected before the time `7.02`, by another robot `j`, and
   `σ p j t ≤ -t + 1.73584042` up to the time `5.2822`.
3. The inputs `(σ 1.0183, 3)` and `(-σ 1.2639, 3)`: neither `i` nor `j` is at one of the two targets
   between the times `3` and `5.2822`.  If both were detected before `5.2822`, the third robot would walk
   the distance `2.2822` in less than that time.  So one of them is detected at `5.2822` or later, when
   `j` or `i` is too far away.

These are the paper's choices with `λ = 3`, `A λ = 1.0183`, `B λ = 1.2639`, `S = 3 + (A + B) λ`,
`R = 7.02`.  Lemma 14 is proved here without its limit `ε → 0`, by comparing the inputs `(7.02, 0)` and
`(-7.02, 0)`.

**Deviations.** Those of the model: `|x| ≥ 1`, deterministic strategies, and the evacuation goal asks
every robot to be at the target at some time between `τ` and the deadline, not all at one time.  The
lower bound is therefore over a class of strategies at least as large as the paper's.
-/

namespace MobilityMatters.Survey.LinearSearch.Rows.LineThreeEmergingLower

open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Emergence
open MobilityMatters.Survey.LinearSearch.EmergingModels

/-! ## Three paths on the line -/

/-- The paths `p` **meet the ratio `3.2822`** on the input `(x, τ)`: at some time `d ≥ τ` one of them
is at `x`, and every robot can walk from its place at the time `d` to `x` by the deadline. -/
def Meets (p : Fin 3 → ℝ → ℝ) (x τ : ℝ) : Prop :=
  ∃ (d : ℝ) (j : Fin 3), τ ≤ d ∧ p j d = x ∧ ∀ i, d + |p i d - x| ≤ 32822 / 10000 * max |x| τ

/-- **[Georgiou2026Emerging], Lemma 14** for `C = 3.2822` and `r = 7.02`: some robot walks outward on
one side with a delay of at most `(C - 3) r = 1.981044`. -/
theorem exists_outward {p : Fin 3 → ℝ → ℝ} (h0 : ∀ i, p i 0 = 0)
    (hp : ∀ i s t, 0 ≤ s → s ≤ t → |p i s - p i t| ≤ t - s)
    (h1 : Meets p (702 / 100) 0) (h2 : Meets p (-(702 / 100)) 0) :
    ∃ i, (∀ t, 0 ≤ t → t ≤ 702 / 100 → t - 1981044 / 1000000 ≤ p i t) ∨
      (∀ t, 0 ≤ t → t ≤ 702 / 100 → t - 1981044 / 1000000 ≤ -p i t) := by
  obtain ⟨d, j, hd, hj, hi⟩ := h1
  obtain ⟨d', j', hd', hj', hi'⟩ := h2
  rw [abs_of_nonneg (by norm_num), max_eq_left (by norm_num)] at hi
  rw [abs_neg, abs_of_nonneg (by norm_num), max_eq_left (by norm_num)] at hi'
  have e1 := abs_le.1 (hp j 0 d le_rfl hd)
  have e2 := abs_le.1 (hp j' 0 d' le_rfl hd')
  rw [h0, hj] at e1
  rw [h0, hj'] at e2
  rcases le_total d d' with h | h
  · have a1 := le_abs_self (p j d' - -(702 / 100))
    have a2 := hi' j
    have a3 := abs_le.1 (hp j d d' hd h)
    rw [hj] at a3
    refine ⟨j, Or.inl fun t ht htR => ?_⟩
    have a4 := abs_le.1 (hp j t d ht (by linarith))
    rw [hj] at a4
    linarith
  · have a1 := neg_abs_le (p j' d - 702 / 100)
    have a2 := hi j'
    have a3 := abs_le.1 (hp j' d' d hd' h)
    rw [hj'] at a3
    refine ⟨j', Or.inr fun t ht htR => ?_⟩
    have a4 := abs_le.1 (hp j' t d' ht (by linarith))
    rw [hj'] at a4
    linarith

/-- **[Georgiou2026Emerging], Lemmas 15 and 16** at the constants of the file: three paths, one of
which walks outward on the positive side, do not meet the ratio `3.2822` on the three further inputs. -/
theorem no_paths_of_outward {p : Fin 3 → ℝ → ℝ} (h0 : ∀ i, p i 0 = 0)
    (hp : ∀ i s t, 0 ≤ s → s ≤ t → |p i s - p i t| ≤ t - s) {i : Fin 3}
    (hi : ∀ t, 0 ≤ t → t ≤ 702 / 100 → t - 1981044 / 1000000 ≤ p i t)
    (h1 : Meets p (-(52822 / 10000)) 0) (h2 : Meets p (10183 / 10000) 3)
    (h3 : Meets p (-(12639 / 10000)) 3) : False := by
  obtain ⟨d, j, hd, hj, hall⟩ := h1
  rw [abs_neg, abs_of_nonneg (by norm_num), max_eq_left (by norm_num)] at hall
  have hdS : 52822 / 10000 ≤ d := by
    have a := abs_le.1 (hp j 0 d le_rfl hd)
    rw [h0, hj] at a
    linarith
  -- the input on the other side is detected before the time `7.02`
  have hdR : d < 702 / 100 := by
    by_contra hc
    have hc := not_lt.1 hc
    have a1 := hall i
    have a2 := le_abs_self (p i d - -(52822 / 10000))
    have a3 := abs_le.1 (hp i _ d (by norm_num) hc)
    have a4 := hi _ (by norm_num) le_rfl
    linarith
  have hdi := hi d hd hdR.le
  have hd2 : 2 * d ≤ 32822 / 10000 * (52822 / 10000) - 52822 / 10000 + 1981044 / 1000000 := by
    have a1 := hall i
    have a2 := le_abs_self (p i d - -(52822 / 10000))
    linarith
  -- hence robot `j` walks outward on the negative side
  have hjS : ∀ t, 0 ≤ t → t ≤ 52822 / 10000 → p j t ≤ -t + 173584042 / 100000000 := by
    intro t ht htS
    have a := abs_le.1 (hp j t d ht (htS.trans hdS))
    rw [hj] at a
    linarith
  have hij : i ≠ j := by
    rintro rfl
    have a := hjS 3 (by norm_num) (by norm_num)
    have b := hi 3 (by norm_num) (by norm_num)
    linarith
  obtain ⟨u, k, hu, hk, hu'⟩ := h2
  obtain ⟨v, l, hv, hl, hv'⟩ := h3
  rw [abs_of_nonneg (by norm_num), max_eq_right (by norm_num)] at hu'
  rw [abs_neg, abs_of_nonneg (by norm_num), max_eq_right (by norm_num)] at hv'
  -- both late inputs are detected before the time `5.2822`
  have huS : u < 52822 / 10000 := by
    by_contra hc
    have hc := not_lt.1 hc
    have a1 := hu' j
    have a2 := neg_abs_le (p j u - 10183 / 10000)
    have a3 := abs_le.1 (hp j _ u (by norm_num) hc)
    have a4 := hjS _ (by norm_num) le_rfl
    linarith
  have hvS : v < 52822 / 10000 := by
    by_contra hc
    have hc := not_lt.1 hc
    have a1 := hv' i
    have a2 := le_abs_self (p i v - -(12639 / 10000))
    have a3 := abs_le.1 (hp i _ v (by norm_num) hc)
    have a4 := hi (52822 / 10000) (by norm_num) (by norm_num)
    linarith
  -- neither `i` nor `j` detects them
  have hki : k ≠ i := by
    rintro rfl
    have := hi u (by linarith) (by linarith)
    linarith
  have hkj : k ≠ j := by
    rintro rfl
    have := hjS u (by linarith) huS.le
    linarith
  have hli : l ≠ i := by
    rintro rfl
    have := hi v (by linarith) (by linarith)
    linarith
  have hlj : l ≠ j := by
    rintro rfl
    have := hjS v (by linarith) hvS.le
    linarith
  have hkl : k = l := by omega
  subst hkl
  -- so the third robot is at both targets within less than their distance
  rcases le_total u v with h | h
  · have a := abs_le.1 (hp k u v (by linarith) h)
    rw [hk, hl] at a
    linarith
  · have a := abs_le.1 (hp k v u (by linarith) h)
    rw [hk, hl] at a
    linarith

/-- Reflection of the line. -/
theorem Meets.neg {p : Fin 3 → ℝ → ℝ} {x τ : ℝ} (h : Meets p x τ) :
    Meets (fun i t => -p i t) (-x) τ := by
  obtain ⟨d, j, hd, hj, hi⟩ := h
  refine ⟨d, j, hd, by simp only [hj], fun i => ?_⟩
  rw [abs_neg, show -p i d - -x = -(p i d - x) by ring, abs_neg]
  exact hi i

/-- **No three paths of unit speed meet the ratio `3.2822`** on all targets at distances from `1` to `8`
and all emergence times up to `3`. -/
theorem no_paths {p : Fin 3 → ℝ → ℝ} (h0 : ∀ i, p i 0 = 0)
    (hp : ∀ i s t, 0 ≤ s → s ≤ t → |p i s - p i t| ≤ t - s)
    (h : ∀ x τ, 1 ≤ |x| → |x| ≤ 8 → 0 ≤ τ → τ ≤ 3 → Meets p x τ) : False := by
  have hm : ∀ x τ : ℝ, 1 ≤ x → x ≤ 8 → 0 ≤ τ → τ ≤ 3 → Meets p x τ ∧ Meets p (-x) τ := by
    intro x τ h1 h8 ht ht3
    have hx : |x| = x := abs_of_nonneg (by linarith)
    exact ⟨h x τ (by rwa [hx]) (by rwa [hx]) ht ht3,
      h (-x) τ (by rwa [abs_neg, hx]) (by rwa [abs_neg, hx]) ht ht3⟩
  have m1 := hm (702 / 100) 0 (by norm_num) (by norm_num) le_rfl (by norm_num)
  have m2 := hm (52822 / 10000) 0 (by norm_num) (by norm_num) le_rfl (by norm_num)
  have m3 := hm (10183 / 10000) 3 (by norm_num) (by norm_num) (by norm_num) le_rfl
  have m4 := hm (12639 / 10000) 3 (by norm_num) (by norm_num) (by norm_num) le_rfl
  obtain ⟨i, hi | hi⟩ := exists_outward h0 hp m1.1 m1.2
  · exact no_paths_of_outward h0 hp hi m2.2 m3.1 m4.2
  · refine no_paths_of_outward (p := fun i t => -p i t) (fun i => by simp only [h0, neg_zero]) ?_ hi m2.1.neg ?_ m4.1.neg
    · intro i s t hs hst
      rw [show -p i s - -p i t = -(p i s - p i t) by ring, abs_neg]
      exact hp i s t hs hst
    · simpa using m3.2.neg

/-! ## The paths of a strategy -/

/-- Three robots at the origin of the line, no faulty robot, and the target at `x`. -/
noncomputable def inst (x : ℝ) : SearchInstance where
  k := 3
  carrySpeed := 0
  hidden := linePoint x
  exits := {linePoint x}
  domain := lineAxis
  start := 0
  fence := lineAxis
  queen := 0
  active := 0
  rays := 0
  ray := 0
  radius := 0
  len := 0
  faulty := ∅
  crashed := 0

/-- The instance is well formed when `|x| ≥ 1`. -/
theorem inst_wellFormed {x : ℝ} (hx : 1 ≤ |x|) :
    Compose.WellFormed parts_line_three_emerging (inst x) := by
  refine ⟨rfl, ?_, ⟨rfl, hx, rfl, rfl, Finset.mem_singleton_self _⟩, Nat.succ_pos _,
    Nat.succ_pos _, Nat.zero_le _, trivial, fun h => nomatch h⟩
  show ({linePoint x} : Finset _).card = 1
  exact Finset.card_singleton _

/-- The target of `inst x` is at the distance `|x|`. -/
theorem inst_dist {x : ℝ} (hx : 1 ≤ |x|) : dist (inst x).start (inst x).hidden = |x| :=
  (EvacuationRows.LinePlan.line_facts rfl (inst_wellFormed hx)).2.1

/-- The target at `x` that emerges at the time `τ`. -/
noncomputable def einst (x τ : ℝ) (hx : 1 ≤ |x|) (hτ : 0 ≤ τ) : EmergingInstance :=
  ⟨inst x, τ, hτ, by rw [inst_dist hx]; exact hx⟩

/-- **From a strategy of ratio at most `3.2822` to three paths**: the paths of the run whose target
emerges at the time `100` meet the ratio on every input with `|x| ≤ 8` and `τ ≤ 3`. -/
theorem exists_paths (a : EStrategy) (ha : AdmissibleE parts_line_three_emerging a)
    (hT : a.base.T ≤ 32822 / 10000)
    (hsol : ∀ x τ (hx : 1 ≤ |x|) (hτ : 0 ≤ τ),
      withinInformed .evacuation a (einst x τ hx hτ)) :
    ∃ p : Fin 3 → ℝ → ℝ, (∀ i, p i 0 = 0) ∧
      (∀ i s t, 0 ≤ s → s ≤ t → |p i s - p i t| ≤ t - s) ∧
      ∀ x τ, 1 ≤ |x| → |x| ≤ 8 → 0 ≤ τ → τ ≤ 3 → Meets p x τ := by
  obtain ⟨hadm, hcausal⟩ := ha
  obtain ⟨⟨k, speed, senders, coins, γ, T, fenceB, raysB, speedB, startB, shapeB, reports, dd⟩, γE⟩ := a
  have hk : k = 3 := (hadm 0 le_rfl).1
  subst hk
  set a : EStrategy := ⟨⟨3, speed, senders, coins, γ, T, fenceB, raysB, speedB, startB, shapeB, reports, dd⟩, γE⟩ with ha
  have h1 : (1 : ℝ) ≤ |1| := by simp
  -- the runs start at the origin and have unit speed
  have hstart : ∀ x τ (hx : 1 ≤ |x|) (hτ : 0 ≤ τ) (i : Fin 3),
      a.traj (einst x τ hx hτ) i 0 = 0 := fun x τ hx hτ i =>
    (hadm τ hτ).2.1 _ (inst_wellFormed hx) coins i
  have hspeed : ∀ x τ (hx : 1 ≤ |x|) (hτ : 0 ≤ τ) (i : Fin 3) (s t : ℝ), 0 ≤ s → s ≤ t →
      dist (a.traj (einst x τ hx hτ) i s) (a.traj (einst x τ hx hτ) i t) ≤ t - s := by
    intro x τ hx hτ i s t hs hst
    have h := (hadm τ hτ).2.2.1 _ (inst_wellFormed hx) i s t hs hst
    rwa [one_mul] at h
  have hcoord : ∀ P Q : EuclideanSpace ℝ (Fin 2), |P 0 - Q 0| ≤ dist P Q := fun P Q => by
    simpa only [Real.dist_eq] using PiLp.dist_apply_le P Q 0
  let e₀ : EmergingInstance := einst 1 100 h1 (by norm_num)
  refine ⟨fun i t => a.traj e₀ i t 0, ?_, ?_, ?_⟩
  · intro i
    show a.traj e₀ i 0 0 = 0
    rw [hstart]
    rfl
  · intro i s t hs hst
    exact (hcoord _ _).trans (hspeed _ _ _ _ i s t hs hst)
  intro x τ hx hx8 hτ hτ3
  let e : EmergingInstance := einst x τ hx hτ
  have hm8 : max |x| τ ≤ 8 := max_le hx8 (by linarith)
  have hm0 : 0 ≤ max |x| τ := hτ.trans (le_max_right _ _)
  have hdead : T * max |x| τ ≤ 32822 / 10000 * max |x| τ := mul_le_mul_of_nonneg_right hT hm0
  -- every robot is at the target by the deadline
  have hev : ∀ i : Fin 3, ∃ t, τ ≤ t ∧ t ≤ 32822 / 10000 * max |x| τ ∧
      a.traj e i t = linePoint x := by
    intro i
    obtain ⟨t, h1, h2, h3⟩ := hsol x τ hx hτ i (Finset.notMem_empty _)
    refine ⟨t, h1, ?_, h3⟩
    have h2' : t ≤ T * max (dist (inst x).start (inst x).hidden) τ := h2
    rw [inst_dist hx] at h2'
    exact h2'.trans hdead
  -- the first detection
  let D : Set ℝ := ⋃ i : Fin 3, Set.Ici τ ∩ a.traj e i ⁻¹' {linePoint x}
  have hcont : ∀ i : Fin 3, ContinuousOn (a.traj e i) (Set.Ici τ) := by
    intro i
    refine LipschitzOnWith.continuousOn (K := 1) (LipschitzOnWith.of_dist_le_mul ?_)
    intro s hs t ht
    have hs0 : 0 ≤ s := hτ.trans hs
    have ht0 : 0 ≤ t := hτ.trans ht
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total s t with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
      exact hspeed x τ hx hτ i s t hs0 h
    · rw [abs_of_nonneg (sub_nonneg.2 h), dist_comm]
      exact hspeed x τ hx hτ i t s ht0 h
  have hclosed : IsClosed D := isClosed_iUnion_of_finite fun i =>
    (hcont i).preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  have hbdd : BddBelow D := ⟨τ, fun t ht => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ht
    exact hi.1⟩
  have hvisit : ∀ (i : Fin 3) (t : ℝ), τ ≤ t → a.traj e i t = linePoint x → sInf D ≤ t :=
    fun i t h1 h2 => csInf_le hbdd (Set.mem_iUnion.2 ⟨i, h1, h2⟩)
  have hne : D.Nonempty := by
    obtain ⟨t, h1, -, h3⟩ := hev 0
    exact ⟨t, Set.mem_iUnion.2 ⟨0, h1, h3⟩⟩
  obtain ⟨j, hjτ, hj⟩ := Set.mem_iUnion.1 (hclosed.csInf_mem hne hbdd)
  have hjτ : τ ≤ sInf D := hjτ
  have hj : a.traj e j (sInf D) = linePoint x := hj
  have hd100 : sInf D < 100 := by
    obtain ⟨t, h1, h2, h3⟩ := hev 0
    have := hvisit 0 t h1 h3
    linarith
  -- up to the first detection the run is the reference run
  have hshape : SameShape e.w e₀.w := by simp [SameShape, e, e₀, einst, inst]
  have hagree : ∀ i : Fin 3, a.traj e₀ i (sInf D) = a.traj e i (sInf D) := by
    intro i
    by_contra hne
    obtain ⟨s, hs, hdet | hdet⟩ := hcausal e e₀ hshape i (sInf D) fun h => hne h.symm
    · obtain ⟨l, u, -, hus, hτu, hu⟩ := hdet
      exact absurd (hvisit l u hτu hu) (not_le.2 (hus.trans_lt hs))
    · exact not_detected_of_lt (show s < 100 from hs.trans hd100) hdet
  refine ⟨sInf D, j, hjτ, ?_, fun i => ?_⟩
  · show a.traj e₀ j (sInf D) 0 = x
    rw [hagree, hj]
    rfl
  · obtain ⟨t, h1, h2, h3⟩ := hev i
    have hdt := hvisit i t h1 h3
    have hs := (hcoord _ _).trans (hspeed x τ hx hτ i _ t (hτ.trans hjτ) hdt)
    have h3' : a.traj (einst x τ hx hτ) i t 0 = x := by
      rw [show a.traj (einst x τ hx hτ) i t = linePoint x from h3]
      rfl
    rw [h3'] at hs
    show sInf D + |a.traj e₀ i (sInf D) 0 - x| ≤ _
    rw [hagree]
    have hs' : |a.traj e i (sInf D) 0 - x| ≤ t - sInf D := hs
    linarith

/-! ## The row -/

/-- **[Georgiou2026Emerging], Theorem 10, fully-informed ratio**: no strategy of three wireless robots
brings all of them to every emerging target within a ratio below `3.2822`. -/
theorem obligation_lb_Georgiou2026Emerging_line_three_emerging_0_at_model :
    Claims.linear_search.obligation_lb_Georgiou2026Emerging_line_three_emerging_0_at_model := by
  refine RNeeds.of_attained (M := model_line_three_emerging) ?_
  intro a hsol
  have hx : (1 : ℝ) ≤ |1| := by simp
  refine ⟨⟨einst 1 0 hx le_rfl, inst_wellFormed hx⟩, ?_⟩
  show (32822 : ℝ) / 10000 ≤ a.1.base.T
  by_contra hc
  have hk : a.1.base.k = 3 := (a.2.1 0 le_rfl).1
  obtain ⟨p, h0, hp, hm⟩ := exists_paths a.1 a.2 (not_le.1 hc).le
    fun x τ hx hτ => hsol ⟨einst x τ hx hτ, inst_wellFormed hx⟩ hk.symm
  exact no_paths h0 hp hm

end MobilityMatters.Survey.LinearSearch.Rows.LineThreeEmergingLower
