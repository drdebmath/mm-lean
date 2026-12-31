module

public import MobilityMatters.Techniques.LinePlan.Motions
public import MobilityMatters.Techniques.LineSearch.Doubling
public import MobilityMatters.Survey.Evacuation.Models.LinePriorityF2f
public import MobilityMatters.Survey.Evacuation.Models.LinePriorityWireless
public import MobilityMatters.Survey.Evacuation.Models.LineSr
public import MobilityMatters.Survey.Evacuation.Models.LineWeightedF2f
public import MobilityMatters.Survey.Evacuation.Models.LineWeightedWireless
public import MobilityMatters.Formalization.Claims.Evacuation.LineSr
public import MobilityMatters.Formalization.Claims.Evacuation.LinePriorityF2f
public import MobilityMatters.Formalization.Claims.Evacuation.LinePriorityWireless
public import MobilityMatters.Formalization.Claims.Evacuation.LineWeightedF2f
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.LineWeightedF2f
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.LinePriorityF2f
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.LineSr
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.LinePriorityWireless

@[expose] public section

/-!
# Line rows: priority, sender/receiver and weighted evacuation of two robots

Upper bounds over the generated line models, by the line plans of `LinePlan`:

* **the split plan** (wireless): robot `A` walks right at unit speed, robot `B` walks left at
  the speed `ρ`; the finder stays at the exit and the other one, told at once, walks to it
  and stays.  `A` is at the exit from `tA = x` (exit at `x ≥ 0`) or `2|x|/ρ + |x|` (`x < 0`),
  `B` from `tB = (2 + ρ)x` or `|x|/ρ`.
  - [Georgiou2023WeightedLine] Theorem 6.1, wireless: `B` the queen, `ρ = √2 - 1`:
    `tB = (1 + √2)|x|` in both cases (`Georgiou2023WeightedLine_line_priority_wireless_0`).
  - [Georgiou2023WeightedLine] Theorem 3.2: `A` light, `B` heavy, `ρ = s₀(W) = √(2+2/W) - 1`:
    `(tA + W tB)/(1 + W) = (1 + √(2W/(1+W)))|x|` (`weighted_wireless_per_weight`; this is the
    survey's bound for **one weight at a time**, see `WeightedLower` for why the generated row,
    one algorithm for every weight with a constant measure, cannot be proved).
* **priority, face-to-face** ([Georgiou2023WeightedLine] Theorem 6.2): queen at speed
  `r = √5 - 2` to the left, servant at unit speed to the right; the queen that finds the exit
  stops (`|x|/r = (2+√5)|x|`); the servant that finds it at `x` turns back, meets the queen at
  `M = 2x/(1-r)`, and the queen walks to the exit: `x + (1+r)M = (2+√5)x`.
* **sender/receiver** ([Czyzowicz2021GroupEvacuation] Theorem 1): the receiver walks left at
  unit speed, the sender right at `√2 - 1`; a sender that finds the exit transmits and the
  receiver walks to it (`(3+2√2)x`); a receiver that finds it at `-d` catches the sender at
  `M = 2d/(2-√2)` and both walk to the exit: `(3+2√2)d`.
* **the stopped doubling plan**: both robots on the doubling path of `LinearSearch` until a
  time at which it is at the exit (`≤ 9|x|`), and stay there; weighted time `≤ 9|x|` in every
  communication model (`Georgiou2023WeightedLine_line_weighted_f2f_0_weakened`, a solvability lemma; and
  the solvers of the weighted lower bounds).
-/

namespace MobilityMatters.Survey.EvacuationRows.LineRows

open Classical
open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationRows.LinePlan

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The two robots of a team of two. -/
def r0 : Fin 2 := ⟨0, by norm_num⟩
/-- The second robot of a team of two, of index `1` in `Fin 2` (the first robot is `r0`). -/
def r1 : Fin 2 := ⟨1, by norm_num⟩

/-! ## The split plan (wireless) -/

/-- The time of the discovery in the split plan: `x` (by `A`) or `|x|/ρ` (by `B`). -/
noncomputable def splitF (ρ x : ℝ) : ℝ := if 0 ≤ x then x else -x / ρ

/-- The **split plan**: the robots `i` with `isB q i` walk left at the speed `ρ W`, the
others right at unit speed, until the discovery; then everyone walks to the exit and stays. -/
noncomputable def splitPos (ρ : ℝ → ℝ) (isB : ℕ → Fin 2 → Prop) :
    ℝ → ℕ → ℝ → Fin 2 → ℝ → ℝ :=
  fun W q x i => if isB q i then follow (fun t => (-ρ W) * t) (splitF (ρ W) x) x
    else follow (fun t => 1 * t) (splitF (ρ W) x) x

/-- The reference motion of the split plan. -/
noncomputable def splitRef (ρ : ℝ → ℝ) (isB : ℕ → Fin 2 → Prop) : ℝ → ℕ → Fin 2 → ℝ → ℝ :=
  fun W q i => if isB q i then (fun t => (-ρ W) * t) else (fun t => 1 * t)

/-- The discovery time `splitF ρ x` of the split plan is nonnegative when the `B`-robot speed `ρ` is positive: it is `x` when `0 ≤ x` and `-x / ρ` when `x < 0`, and both cases are nonnegative under `0 < ρ`. -/
theorem splitF_nonneg {ρ x : ℝ} (hρ : 0 < ρ) : 0 ≤ splitF ρ x := by
  unfold splitF
  split_ifs with h
  · exact h
  · exact div_nonneg (by linarith [not_le.mp h]) hρ.le

/-- For a weight `W` with `0 < ρ W ≤ 1`, the split-plan position of robot `i` (for queen index `q` and exit at `x`) is `1`-Lipschitz: the `B` robots move left at speed `ρ W ≤ 1` and the others right at unit speed, and `follow` preserves the `1`-Lipschitz bound. -/
theorem split_lip {ρ : ℝ → ℝ} {isB : ℕ → Fin 2 → Prop} {W : ℝ} (hρ : 0 < ρ W ∧ ρ W ≤ 1)
    (q : ℕ) (x : ℝ) (i : Fin 2) : Lip1 (splitPos ρ isB W q x i) := by
  unfold splitPos
  split_ifs
  · exact follow_lip (lip1_linear (by rw [abs_neg, abs_of_pos hρ.1]; exact hρ.2)) _ _
  · exact follow_lip (lip1_linear (by norm_num)) _ _

/-- With `0 < ρ W`, every robot of the split plan starts at the origin at time `0`: the discovery time `splitF (ρ W) x` is nonnegative by `splitF_nonneg`, so neither `follow` leg has moved yet. -/
theorem split_origin {ρ : ℝ → ℝ} {isB : ℕ → Fin 2 → Prop} {W : ℝ} (hρ : 0 < ρ W)
    (q : ℕ) (x : ℝ) (i : Fin 2) : splitPos ρ isB W q x i 0 = 0 := by
  unfold splitPos
  split_ifs
  · rw [follow_le (splitF_nonneg hρ)]; ring
  · rw [follow_le (splitF_nonneg hρ)]; ring

/-- In the split plan, the robot `B` is at the exit from `tB` on. -/
theorem split_B_stay {ρ : ℝ → ℝ} {isB : ℕ → Fin 2 → Prop} {W : ℝ} {q : ℕ} {x : ℝ} {i : Fin 2}
    (hρ : 0 < ρ W) (hi : isB q i) {t : ℝ}
    (ht : (if 0 ≤ x then (2 + ρ W) * x else -x / ρ W) ≤ t) :
    splitPos ρ isB W q x i t = x := by
  have hne := hρ.ne'
  simp only [splitPos, if_pos hi]
  by_cases hx : 0 ≤ x
  · rw [if_pos hx] at ht
    rw [show splitF (ρ W) x = x from if_pos hx]
    apply follow_arrive (by nlinarith)
    rw [show x - -ρ W * x = (1 + ρ W) * x by ring,
      abs_of_nonneg (mul_nonneg (by linarith) hx)]
    linarith
  · rw [if_neg hx] at ht
    rw [show splitF (ρ W) x = -x / ρ W from if_neg hx]
    apply follow_arrive ht
    rw [show -ρ W * (-x / ρ W) = x by field_simp, sub_self, abs_zero]
    linarith

/-- In the split plan, the robot `A` is at the exit from `tA` on. -/
theorem split_A_stay {ρ : ℝ → ℝ} {isB : ℕ → Fin 2 → Prop} {W : ℝ} {q : ℕ} {x : ℝ} {i : Fin 2}
    (hρ : 0 < ρ W) (hi : ¬ isB q i) {t : ℝ}
    (ht : (if 0 ≤ x then x else 2 * (-x / ρ W) + -x) ≤ t) :
    splitPos ρ isB W q x i t = x := by
  simp only [splitPos, if_neg hi]
  by_cases hx : 0 ≤ x
  · rw [if_pos hx] at ht
    rw [show splitF (ρ W) x = x from if_pos hx]
    apply follow_arrive ht
    rw [one_mul, sub_self, abs_zero]
    linarith
  · rw [if_neg hx] at ht
    rw [show splitF (ρ W) x = -x / ρ W from if_neg hx]
    have hx' : x < 0 := not_le.mp hx
    have hF : 0 < -x / ρ W := div_pos (by linarith) hρ
    apply follow_arrive (by linarith)
    rw [one_mul, abs_of_neg (by linarith)]
    linarith

/-- A robot of the split plan that is not on its reference motion has passed the discovery. -/
theorem split_div {ρ : ℝ → ℝ} {isB : ℕ → Fin 2 → Prop} {W : ℝ} {q : ℕ} {x : ℝ} (i : Fin 2)
    (s : ℝ) (h : splitPos ρ isB W q x i s ≠ splitRef ρ isB W q i s) : splitF (ρ W) x < s := by
  unfold splitPos splitRef at h
  split_ifs at h
  · exact follow_ne h
  · exact follow_ne h

/-- A robot `i` that is not a `B` robot (`¬ isB q i`) finds the exit at `x` at the discovery time when `0 ≤ x`: then `splitF (ρ W) x = x`, and its unit-speed rightward motion reaches `x` exactly then. -/
theorem split_found_A {ρ : ℝ → ℝ} {isB : ℕ → Fin 2 → Prop} {W : ℝ} {q : ℕ} {x : ℝ}
    {i : Fin 2} (hi : ¬ isB q i) (hx : 0 ≤ x) :
    splitPos ρ isB W q x i (splitF (ρ W) x) = x := by
  simp only [splitPos, if_neg hi]
  rw [follow_le le_rfl, show splitF (ρ W) x = x from if_pos hx, one_mul]

/-- A `B` robot `i` (`isB q i`) finds the exit at `x` at the discovery time when `x < 0` and `0 < ρ W`: then `splitF (ρ W) x = -x / ρ W`, and its leftward motion at speed `ρ W` reaches `x` exactly then. -/
theorem split_found_B {ρ : ℝ → ℝ} {isB : ℕ → Fin 2 → Prop} {W : ℝ} {q : ℕ} {x : ℝ}
    {i : Fin 2} (hi : isB q i) (hx : x < 0) (hρ : 0 < ρ W) :
    splitPos ρ isB W q x i (splitF (ρ W) x) = x := by
  have hne := hρ.ne'
  simp only [splitPos, if_pos hi]
  rw [follow_le le_rfl, show splitF (ρ W) x = -x / ρ W from if_neg (not_le.mpr hx)]
  field_simp

/-- **The split plan is admissible** in a fault-free wireless line variant with equal speeds,
when both roles are filled. -/
theorem split_admissible (ρ : ℝ → ℝ) (isB : ℕ → Fin 2 → Prop) (T : ℝ) (S : Set (Fin 2))
    (P : Parts) (hline : P.domain = Family.Domain.Line.meaning)
    (hspeeds : P.speeds = Model.Speeds.Equal.meaning)
    (hfaults : P.faults = Model.Faults.None.meaning) (hrob : P.robots.ok 2)
    (hc : P.communication = Model.Communication.Wireless.meaning)
    (hρ : ∀ w, WellFormed P w → 0 < ρ w.weight ∧ ρ w.weight ≤ 1)
    (hAB : ∀ w, WellFormed P w → (∃ a, ¬ isB w.queen a) ∧ (∃ b, isB w.queen b))
    (hstart : P.goal.startOk = Goal.commonStart) (hcoins : P.algorithm.AdmitsCoinFree) :
    Admissible P (linePlan (splitPos ρ isB) T S) := by
  refine linePlan_admissible _ T S P hline hspeeds hfaults hrob
    (fun w hw i => split_origin (hρ w hw).1 _ _ i)
    (fun w hw i => split_lip (hρ w hw) _ _ i) ?_ hstart hcoins
  intro w w' hw hw'
  refine commOk_parts hfaults (Or.inr (Or.inr ⟨rfl, hc⟩)) ?_
  refine linePlan_commOk _ T S P .wireless hline (splitRef ρ isB) ?_ w w' hw hw'
  intro v hv i s h
  have hρv := (hρ v hv).1
  have hF := split_div i s h
  by_cases hx : 0 ≤ v.hidden 0
  · obtain ⟨a, ha⟩ := (hAB v hv).1
    exact ⟨a, splitF (ρ v.weight) (v.hidden 0), splitF_nonneg hρv, hF.le,
      split_found_A ha hx, hF.le⟩
  · obtain ⟨b, hb⟩ := (hAB v hv).2
    exact ⟨b, splitF (ρ v.weight) (v.hidden 0), splitF_nonneg hρv, hF.le,
      split_found_B hb (not_le.mp hx) hρv, hF.le⟩

/-! ## Constants

(Over the composed engine since task 90, 16 Nov 2026: the generic lemmas of this file,
`split_admissible`, `queen_roles`, `stoppedDoubling_admissible`, `stoppedDoubling_weighted` and
`weight_ge`, are stated over the parts, each checked equivalent to its reference statement in
`Assemble/Search/RestateCheckCleanup.lean`; the statements about a variant read
`Models.parts_<V>` and are checked equal by `rfl`.) -/

/-- Basic facts about `√2`: its square is `2`, and `1 < √2 < 2`. -/
theorem sqrt2_facts : Real.sqrt 2 * Real.sqrt 2 = 2 ∧ 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 := Real.sqrt_nonneg 2
  refine ⟨h, by nlinarith, by nlinarith⟩

/-- Basic facts about `√5`: its square is `5`, and `2 < √5 < 3`. -/
theorem sqrt5_facts : Real.sqrt 5 * Real.sqrt 5 = 5 ∧ 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h0 := Real.sqrt_nonneg 5
  refine ⟨h, by nlinarith, by nlinarith⟩

/-! ## Priority evacuation, wireless: `1 + √2` -/

/-- The speed of the queen, `√2 - 1`. -/
noncomputable def ρQ : ℝ → ℝ := fun _ => Real.sqrt 2 - 1

/-- The queen is the robot `q`. -/
def isQ : ℕ → Fin 2 → Prop := fun q i => i.val = q

/-- The strategy of [Georgiou2023WeightedLine] Theorem 6.1 (wireless). -/
noncomputable def priorityWireless : SearchStrategy :=
  linePlan (splitPos ρQ isQ) (1 + Real.sqrt 2) ∅

/-- In a well-formed instance `w` of parts `P` with exactly two robots (`hrob`), both queen roles are filled: some robot `a` is not the queen (`¬ isQ w.queen a`), and the queen robot itself, of index `w.queen`, satisfies `isQ w.queen b`. -/
theorem queen_roles {P : Parts} (hrob : P.robots = Family.Robots.Two.meaning)
    {w : SearchInstance} (hw : WellFormed P w) : (∃ a, ¬ isQ w.queen a) ∧ (∃ b, isQ w.queen b) := by
  have hk : w.k = 2 := by have := hw.1; rw [hrob] at this; exact this
  have hq : w.queen < 2 := hk ▸ hw.2.2.2.1
  refine ⟨?_, ⟨⟨w.queen, hq⟩, rfl⟩⟩
  by_cases h0 : w.queen = 0
  · exact ⟨r1, by simp [isQ, r1, h0]⟩
  · exact ⟨r0, by simp [isQ, r0]; omega⟩

/-- The queen's speed `ρQ W = √2 - 1` is positive and at most `1`, for every weight `W` (it is constant in `W`): this follows from `1 < √2 < 2` in `sqrt2_facts`. -/
theorem ρQ_facts (W : ℝ) : 0 < ρQ W ∧ ρQ W ≤ 1 := by
  obtain ⟨-, h1, h2⟩ := sqrt2_facts
  exact ⟨by simp only [ρQ]; linarith, by simp only [ρQ]; linarith⟩

/-- The wireless priority strategy `priorityWireless` (the split plan with queen speed `ρQ` and queen predicate `isQ`, claimed ratio `1 + √2`) is admissible for the generated parts `Models.parts_line_priority_wireless`, by `split_admissible` using `ρQ_facts` and `queen_roles`. -/
theorem priorityWireless_admissible :
    Admissible Models.parts_line_priority_wireless priorityWireless :=
  split_admissible ρQ isQ _ ∅ _ rfl rfl rfl (show (2 : ℕ) = 2 from rfl) rfl
    (fun w _ => ρQ_facts w.weight) (fun _ hw => queen_roles rfl hw) rfl
    Model.Algorithm.Deterministic.admitsCoinFree

/-- The algorithm packaging for the generated wireless priority model `Models.model_line_priority_wireless`: the strategy `priorityWireless` together with its admissibility proof `priorityWireless_admissible`. -/
noncomputable def priorityWirelessAlgo : Models.model_line_priority_wireless.Algo :=
  ⟨priorityWireless, priorityWireless_admissible⟩

/-- The wireless priority strategy `priorityWirelessAlgo` solves every world `w` of the generated model `Models.model_line_priority_wireless`: the queen robot (index `w.1.queen`) reaches the exit at `w.1.hidden 0` within `(1 + √2) * dist w.1.start w.1.hidden`, by `split_B_stay` with the queen speed `ρQ`. -/
theorem priorityWireless_solves (w : Models.model_line_priority_wireless.World) :
    Models.model_line_priority_wireless.Solves priorityWirelessAlgo w := by
  obtain ⟨hx1, hdist, hpt, hmem⟩ := line_facts (P := Models.parts_line_priority_wireless) rfl w.2
  have hk : w.1.k = 2 := w.2.1
  have hq : w.1.queen < 2 := hk ▸ w.2.2.2.2.1
  obtain ⟨hs, h1, h2⟩ := sqrt2_facts
  set x := w.1.hidden 0 with hxdef
  have hρ : 0 < ρQ w.1.weight := (ρQ_facts _).1
  change ∃ (i : Fin 2) (t : ℝ), i.val = w.1.queen ∧ 0 ≤ t ∧
    t ≤ (1 + Real.sqrt 2) * dist w.1.start w.1.hidden ∧ ∃ e ∈ w.1.exits,
      (!₂[splitPos ρQ isQ w.1.weight w.1.queen (w.1.hidden 0) i t, 0] : E) = e
  refine ⟨⟨w.1.queen, hq⟩, if 0 ≤ x then (2 + ρQ w.1.weight) * x else -x / ρQ w.1.weight,
    rfl, ?_, ?_, w.1.hidden, hmem, ?_⟩
  · split_ifs with hx
    · exact mul_nonneg (by linarith) hx
    · exact div_nonneg (by linarith [not_le.mp hx]) hρ.le
  · rw [hdist]
    simp only [ρQ]
    split_ifs with hx
    · rw [abs_of_nonneg hx]; exact le_of_eq (by ring)
    · have hx' : x < 0 := not_le.mp hx
      rw [abs_of_neg hx', div_le_iff₀ (by linarith)]
      exact le_of_eq (by linear_combination x * hs)
  · rw [split_B_stay hρ (show isQ w.1.queen ⟨w.1.queen, hq⟩ from rfl) le_rfl]
    exact hpt

/-- **`obligation_Georgiou2023WeightedLine_line_priority_wireless_0`** ([Georgiou2023WeightedLine]
Theorem 6.1, wireless), over the generated model: the queen's competitive ratio is at most
`1 + √2`. -/
theorem Georgiou2023WeightedLine_line_priority_wireless_0 :
    Claims.evacuation.obligation_Georgiou2023WeightedLine_line_priority_wireless_0
      Models.model_line_priority_wireless Models.model_line_priority_wireless_assumptions := by
  refine ⟨priorityWirelessAlgo, trivial, trivial, trivial, ?_,
    admits_line_instance _ _ priorityWirelessAlgo (show (2 : ℕ) = 2 from rfl) (show 1 ≤ 2 by norm_num) rfl rfl trivial
      (by first | trivial | exact fun h => nomatch h | exact fun _ => le_rfl | exact le_rfl),
    fun w _ => priorityWireless_solves w⟩
  intro w
  change priorityWireless.dist.expect (fun _ => priorityWireless.T) ≤ 1 + Real.sqrt 2
  rw [SearchDistribution.expect_const]
  exact le_rfl

/-! ## Priority evacuation, face-to-face: `2 + √5` -/

/-- The speed of the queen, `r = √5 - 2`. -/
noncomputable def r5 : ℝ := Real.sqrt 5 - 2

/-- Basic facts about the queen's speed `r5 = √5 - 2` in the face-to-face priority plan: `0 < r5 ∧ r5 < 1`, from `2 < √5 < 3` in `sqrt5_facts`. -/
theorem r5_facts : 0 < r5 ∧ r5 < 1 := by
  obtain ⟨-, h1, h2⟩ := sqrt5_facts
  exact ⟨by unfold r5; linarith, by unfold r5; linarith⟩

/-- The meeting time when the servant finds the exit at `x ≥ 0`: `2x/(1-r)`. -/
noncomputable def Mf (x : ℝ) : ℝ := 2 * x / (1 - r5)

/-- The meeting point, `-r M`. -/
noncomputable def Pf (x : ℝ) : ℝ := -r5 * Mf x

/-- The defining equation of the meeting time `Mf x = 2x/(1-r5)`: `Mf x * (1 - r5) = 2x`, using `1 - r5 ≠ 0` from `r5_facts`. -/
theorem Mf_spec (x : ℝ) : Mf x * (1 - r5) = 2 * x := by
  have h := r5_facts
  unfold Mf
  field_simp [show (1 : ℝ) - r5 ≠ 0 by linarith]

/-- For an exit at `x ≥ 0`, the meeting time `Mf x` is at least `x`: the servant needs time `x` to walk right to the exit at `x`, and the queen meets it no earlier than that. -/
theorem Mf_ge {x : ℝ} (hx : 0 ≤ x) : x ≤ Mf x := by
  have h := r5_facts
  have hM := Mf_spec x
  have hM0 : 0 ≤ Mf x := div_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg hM0 h.1.le]

/-- The queen: walks left at `r`; stops at the exit she finds; walks to the exit after the
servant has met her. -/
noncomputable def qpos (x : ℝ) : ℝ → ℝ :=
  if 0 ≤ x then follow (fun t => (-r5) * t) (Mf x) x else follow (fun t => (-r5) * t) (-x / r5) x

/-- The servant: walks right at unit speed; after finding the exit at `x`, walks back to the
meeting point `Pf x` and stays there. -/
noncomputable def spos (x : ℝ) : ℝ → ℝ :=
  if 0 ≤ x then follow (fun t => 1 * t) x (Pf x) else (fun t => 1 * t)

/-- The position function of the face-to-face priority plan, ignoring the weight: for queen index `q` and exit at `x`, the robot `i` follows `qpos x` when `i.val = q` and `spos x` otherwise. -/
noncomputable def pos87 : ℝ → ℕ → ℝ → Fin 2 → ℝ → ℝ :=
  fun _ q x i => if i.val = q then qpos x else spos x

/-- The reference motion of the face-to-face priority plan, ignoring the weight: the robot `i` walks left at speed `r5` when `i.val = q` and right at unit speed otherwise. -/
noncomputable def ref87 : ℝ → ℕ → Fin 2 → ℝ → ℝ :=
  fun _ q i => if i.val = q then (fun t => (-r5) * t) else (fun t => 1 * t)

/-- The servant reaches the meeting point at the meeting time. -/
theorem spos_meet {x : ℝ} (hx : 0 ≤ x) : spos x (Mf x) = Pf x := by
  have h := r5_facts
  have hM := Mf_spec x
  unfold spos
  rw [if_pos hx]
  apply follow_arrive (Mf_ge hx)
  have hP : Pf x - 1 * x = -(r5 * Mf x + x) := by unfold Pf; ring
  have hM0 : 0 ≤ Mf x := le_trans hx (Mf_ge hx)
  rw [hP, abs_neg, abs_of_nonneg (by nlinarith)]
  nlinarith

/-- The position function `pos87 0 q x i` of the face-to-face priority plan is `1`-Lipschitz: the queen's speed `r5` and the servant's unit speed are both at most `1`, and `follow` preserves the bound. -/
theorem pos87_lip (q : ℕ) (x : ℝ) (i : Fin 2) : Lip1 (pos87 0 q x i) := by
  have h := r5_facts
  have hv : |(-r5)| ≤ 1 := by rw [abs_neg, abs_of_pos h.1]; exact h.2.le
  unfold pos87 qpos spos
  split_ifs
  · exact follow_lip (lip1_linear hv) _ _
  · exact follow_lip (lip1_linear hv) _ _
  · exact follow_lip (lip1_linear (by norm_num)) _ _
  · exact lip1_linear (by norm_num)

/-- Every robot of the face-to-face priority plan starts at the origin at time `0`: `pos87 0 q x i 0 = 0`, since neither `follow` leg has moved yet at time `0`. -/
theorem pos87_origin (q : ℕ) (x : ℝ) (i : Fin 2) : pos87 0 q x i 0 = 0 := by
  have h := r5_facts
  unfold pos87 qpos spos
  split_ifs with h1 h2 h2
  · rw [follow_le (le_trans h2 (Mf_ge h2))]; ring
  · rw [follow_le (div_nonneg (by linarith [not_le.mp h2]) h.1.le)]; ring
  · rw [follow_le h2]; ring
  · ring

/-- The strategy of [Georgiou2023WeightedLine] Theorem 6.2 (face-to-face). -/
noncomputable def priorityF2F : SearchStrategy := linePlan pos87 (2 + Real.sqrt 5) ∅

/-- The face-to-face priority strategy `priorityF2F` is admissible for the generated parts `Models.parts_line_priority_f2f`: `linePlan_admissible` with `pos87_lip` and `pos87_origin`, and face-to-face communication via `ref87` (a robot deviating from its reference motion has met the other robot at the exit, or found the exit itself). -/
theorem priorityF2F_admissible : Admissible Models.parts_line_priority_f2f priorityF2F := by
  have h := r5_facts
  refine linePlan_admissible _ _ ∅ _ rfl rfl rfl (show (2 : ℕ) = 2 from rfl)
    (fun w _ i => pos87_origin _ _ i) (fun w _ i => pos87_lip _ _ i) ?_ rfl
    Model.Algorithm.Deterministic.admitsCoinFree
  intro w w' hw hw'
  refine commOk_parts rfl (Or.inl ⟨rfl, rfl⟩) ?_
  refine linePlan_commOk _ _ ∅ _ .f2f rfl ref87 ?_ w w' hw hw'
  intro v hv i s hdiv
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := queen_roles (P := Models.parts_line_priority_f2f) rfl hv
  set x := v.hidden 0 with hxdef
  by_cases hiq : i.val = v.queen
  · have hd : qpos x s ≠ (-r5) * s := by
      simpa only [pos87, ref87, if_pos hiq] using hdiv
    by_cases hx : 0 ≤ x
    · -- the servant has found the exit at `x` and meets the queen at `Mf x`
      have hMs : Mf x < s := by
        unfold qpos at hd; rw [if_pos hx] at hd; exact follow_ne hd
      have haq : ¬ a.val = v.queen := ha
      refine ⟨a, x, hx, (Mf_ge hx).trans hMs.le, ?_, ?_⟩
      · simp only [pos87, if_neg haq, spos, if_pos hx]
        rw [follow_le le_rfl]; ring
      · refine Or.inr ⟨Mf x, Mf_ge hx, hMs.le, ?_⟩
        simp only [pos87, if_neg haq, if_pos hiq]
        rw [spos_meet hx]
        unfold qpos; rw [if_pos hx, follow_le le_rfl]
        unfold Pf; ring_nf
    · have hx' : x < 0 := not_le.mp hx
      have hF : -x / r5 < s := by
        unfold qpos at hd; rw [if_neg hx] at hd; exact follow_ne hd
      refine ⟨i, -x / r5, div_nonneg (by linarith) h.1.le, hF.le, ?_,
        learns_self _ _ _ i hF.le⟩
      simp only [pos87, if_pos hiq, qpos, if_neg hx]
      rw [follow_le le_rfl]
      field_simp [h.1.ne']
  · have hd : spos x s ≠ 1 * s := by
      simpa only [pos87, ref87, if_neg hiq] using hdiv
    by_cases hx : 0 ≤ x
    · have hF : x < s := by
        unfold spos at hd; rw [if_pos hx] at hd; exact follow_ne hd
      refine ⟨i, x, hx, hF.le, ?_, learns_self _ _ _ i hF.le⟩
      simp only [pos87, if_neg hiq, spos, if_pos hx]
      rw [follow_le le_rfl]; ring
    · exfalso
      unfold spos at hd; rw [if_neg hx] at hd
      exact hd rfl

/-- The algorithm packaging for the generated face-to-face priority model `Models.model_line_priority_f2f`: the strategy `priorityF2F` together with its admissibility proof `priorityF2F_admissible`. -/
noncomputable def priorityF2FAlgo : Models.model_line_priority_f2f.Algo :=
  ⟨priorityF2F, priorityF2F_admissible⟩

/-- The face-to-face priority strategy `priorityF2FAlgo` solves every world `w` of the generated model `Models.model_line_priority_f2f`: the queen robot (index `w.1.queen`) reaches the exit at `w.1.hidden 0` within `(2 + √5) * dist w.1.start w.1.hidden` (in the `x < 0` case directly at `-x / r5`, and in the `x ≥ 0` case after the servant meets the queen at `Mf x`). -/
theorem priorityF2F_solves (w : Models.model_line_priority_f2f.World) :
    Models.model_line_priority_f2f.Solves priorityF2FAlgo w := by
  obtain ⟨hx1, hdist, hpt, hmem⟩ := line_facts (P := Models.parts_line_priority_f2f) rfl w.2
  have hk : w.1.k = 2 := w.2.1
  have hq : w.1.queen < 2 := hk ▸ w.2.2.2.2.1
  obtain ⟨hs, h1, h2⟩ := sqrt5_facts
  have hr := r5_facts
  set x := w.1.hidden 0 with hxdef
  change ∃ (i : Fin 2) (t : ℝ), i.val = w.1.queen ∧ 0 ≤ t ∧
    t ≤ (2 + Real.sqrt 5) * dist w.1.start w.1.hidden ∧ ∃ e ∈ w.1.exits,
      (!₂[pos87 w.1.weight w.1.queen (w.1.hidden 0) i t, 0] : E) = e
  have hpos : ∀ t, pos87 w.1.weight w.1.queen x ⟨w.1.queen, hq⟩ t = qpos x t := by
    intro t; unfold pos87; rw [if_pos rfl]
  rw [hdist]
  by_cases hx : 0 ≤ x
  · have hM := Mf_spec x
    have hMx := Mf_ge hx
    have hP0 : Pf x ≤ x := by
      unfold Pf; nlinarith [hr.1, le_trans hx hMx]
    refine ⟨⟨w.1.queen, hq⟩, Mf x + (x - Pf x), rfl, by linarith, ?_, w.1.hidden, hmem, ?_⟩
    · rw [abs_of_nonneg hx]
      refine le_of_eq ?_
      unfold Pf
      unfold r5 at hM ⊢
      linear_combination ((1 + Real.sqrt 5) / 2) * hM + (Mf x / 2) * hs
    · rw [hpos]
      unfold qpos; rw [if_pos hx]
      rw [follow_arrive (by linarith)]
      · exact hpt
      · rw [show x - -r5 * Mf x = x - Pf x by unfold Pf; ring, abs_of_nonneg (by linarith)]
        linarith
  · have hx' : x < 0 := not_le.mp hx
    refine ⟨⟨w.1.queen, hq⟩, -x / r5, rfl, div_nonneg (by linarith) hr.1.le, ?_, w.1.hidden,
      hmem, ?_⟩
    · rw [abs_of_neg hx', div_le_iff₀ hr.1]
      unfold r5
      exact le_of_eq (by linear_combination x * hs)
    · rw [hpos]
      unfold qpos; rw [if_neg hx, follow_le le_rfl]
      rw [show -r5 * (-x / r5) = x by field_simp [hr.1.ne']]
      exact hpt

/-- **`obligation_Georgiou2023WeightedLine_line_priority_f2f_0`** ([Georgiou2023WeightedLine]
Theorem 6.2), over the generated model: the queen's competitive ratio is at most `2 + √5`. -/
theorem Georgiou2023WeightedLine_line_priority_f2f_0 :
    Claims.evacuation.obligation_Georgiou2023WeightedLine_line_priority_f2f_0
      Models.model_line_priority_f2f Models.model_line_priority_f2f_assumptions := by
  refine ⟨priorityF2FAlgo, trivial, trivial, trivial, ?_,
    admits_line_instance _ _ priorityF2FAlgo (show (2 : ℕ) = 2 from rfl) (show 1 ≤ 2 by norm_num) rfl rfl trivial
      (by first | trivial | exact fun h => nomatch h | exact fun _ => le_rfl | exact le_rfl),
    fun w _ => priorityF2F_solves w⟩
  intro w
  change priorityF2F.dist.expect (fun _ => priorityF2F.T) ≤ 2 + Real.sqrt 5
  rw [SearchDistribution.expect_const]
  exact le_rfl

/-! ## One sender and one receiver: `3 + 2√2` -/

/-- The speed of the sender, `√2 - 1`. -/
noncomputable def r2 : ℝ := Real.sqrt 2 - 1

/-- Basic facts about the sender's speed `r2 = √2 - 1` in the sender/receiver plan: `0 < r2 ∧ r2 < 1`, from `1 < √2 < 2` in `sqrt2_facts`. -/
theorem r2_facts : 0 < r2 ∧ r2 < 1 := by
  obtain ⟨-, h1, h2⟩ := sqrt2_facts
  exact ⟨by unfold r2; linarith, by unfold r2; linarith⟩

/-- The time at which the receiver, having found the exit at `x < 0` at the time `-x`,
catches the sender: `2(-x)/(1-r)`. -/
noncomputable def Mr (x : ℝ) : ℝ := 2 * (-x) / (1 - r2)

/-- The meeting point, `r M`. -/
noncomputable def Pr (x : ℝ) : ℝ := r2 * Mr x

/-- The defining equation of the meeting time `Mr x = 2 * (-x) / (1 - r2)`: `Mr x * (1 - r2) = 2 * (-x)`, using `1 - r2 != 0` from `r2_facts`. -/
theorem Mr_spec (x : ℝ) : Mr x * (1 - r2) = 2 * (-x) := by
  have h := r2_facts
  unfold Mr
  field_simp [show (1 : ℝ) - r2 ≠ 0 by linarith]

/-- For an exit at `x < 0`, the meeting time `Mr x` is at least `-x`: the receiver needs time `-x` to walk left to the exit at `x`, and catches the sender no earlier than that, by `Mr_spec`. -/
theorem Mr_ge {x : ℝ} (hx : x < 0) : -x ≤ Mr x := by
  have h := r2_facts
  have hM := Mr_spec x
  have hM0 : 0 ≤ Mr x := div_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg hM0 h.1.le]

/-- The receiver's detour reaches the meeting point at the meeting time. -/
theorem Pr_reach {x : ℝ} (hx : x < 0) : |Pr x - (-1) * (-x)| ≤ Mr x - (-x) := by
  have h := r2_facts
  have hM := Mr_spec x
  have hM0 : 0 ≤ Mr x := le_trans (by linarith) (Mr_ge hx)
  have hP0 : 0 ≤ Pr x := mul_nonneg h.1.le hM0
  rw [show (-1) * (-x) = x by ring, abs_of_nonneg (by linarith)]
  unfold Pr
  nlinarith

/-- The sender (robot `0`): walks right at `√2 - 1`; stops at the exit it finds; after the
receiver has caught it, walks to the exit. -/
noncomputable def sendPos (x : ℝ) : ℝ → ℝ :=
  if 0 ≤ x then follow (fun t => r2 * t) (x / r2) x else follow (fun t => r2 * t) (Mr x) x

/-- The receiver (robot `1`): walks left at unit speed; told by the sender, walks to the exit;
after finding the exit, catches the sender and walks back with it. -/
noncomputable def recvPos (x : ℝ) : ℝ → ℝ :=
  if 0 ≤ x then follow (fun t => (-1) * t) (x / r2) x
  else leg2 (fun t => (-1) * t) (-x) (Pr x) (Mr x) x

/-- The position function of the sender/receiver plan, ignoring the weight and queen index: robot `0` follows `sendPos x` and every other robot follows `recvPos x`. -/
noncomputable def posSR : ℝ → ℕ → ℝ → Fin 2 → ℝ → ℝ :=
  fun _ _ x i => if i.val = 0 then sendPos x else recvPos x

/-- The reference motion of the sender/receiver plan, ignoring the weight and queen index: robot `0` walks right at speed `r2` and every other robot walks left at unit speed. -/
noncomputable def refSR : ℝ → ℕ → Fin 2 → ℝ → ℝ :=
  fun _ _ i => if i.val = 0 then (fun t => r2 * t) else (fun t => (-1) * t)

/-- When `i.val = 0`, robot `i` is the sender, so its position function `posSR W q x i` is `sendPos x`. -/
theorem posSR_of_eq {W : ℝ} {q : ℕ} {x : ℝ} {i : Fin 2} (h : i.val = 0) :
    posSR W q x i = sendPos x := if_pos h

/-- When `i.val != 0`, robot `i` is not the sender, so its position function `posSR W q x i` is `recvPos x`. -/
theorem posSR_of_ne {W : ℝ} {q : ℕ} {x : ℝ} {i : Fin 2} (h : ¬ i.val = 0) :
    posSR W q x i = recvPos x := if_neg h

/-- The second robot `r1` has index `1`, so `r1.val != 0`: it is not the sender. -/
theorem r1_ne : ¬ (r1.val = 0) := by decide

/-- The sender is robot `0`. -/
def senders : Set (Fin 2) := {i | i.val = 0}

/-- For an exit at `x < 0`, the receiver is still on its first leftward leg while `s <= -x`, before finding the exit at `x`: `recvPos x s = (-1) * s`. -/
theorem recvPos_le {x s : ℝ} (hx : x < 0) (hs : s ≤ -x) : recvPos x s = (-1) * s := by
  unfold recvPos
  rw [if_neg (not_le.mpr hx), leg2_le (hs.trans (Mr_ge hx)), follow_le hs]

/-- For an exit at `x < 0`, the receiver reaches the meeting point `Pr x` at the meeting time `Mr x`, via `leg2_le` and `follow_arrive` with `Mr_ge` and `Pr_reach`. -/
theorem recvPos_meet {x : ℝ} (hx : x < 0) : recvPos x (Mr x) = Pr x := by
  unfold recvPos
  rw [if_neg (not_le.mpr hx), leg2_le le_rfl, follow_arrive (Mr_ge hx) (Pr_reach hx)]

/-- The position function `posSR 0 0 x i` of the sender/receiver plan is `1`-Lipschitz: the sender speed `r2` and the receiver's unit speed are both at most `1`, and `follow` and `leg2` preserve the bound. -/
theorem posSR_lip (x : ℝ) (i : Fin 2) : Lip1 (posSR 0 0 x i) := by
  have h := r2_facts
  unfold posSR sendPos recvPos
  split_ifs with h1 h2 h2
  · exact follow_lip (lip1_linear (by rw [abs_of_pos h.1]; exact h.2.le)) _ _
  · exact follow_lip (lip1_linear (by rw [abs_of_pos h.1]; exact h.2.le)) _ _
  · exact follow_lip (lip1_linear (by norm_num)) _ _
  · exact leg2_lip (lip1_linear (by norm_num)) _ (Mr_ge (not_le.mp h2)) (Pr_reach (not_le.mp h2))

/-- Every robot of the sender/receiver plan starts at the origin at time `0`: `posSR 0 0 x i 0 = 0`, since neither `follow` leg nor `leg2` has moved yet at time `0`. -/
theorem posSR_origin (x : ℝ) (i : Fin 2) : posSR 0 0 x i 0 = 0 := by
  have h := r2_facts
  unfold posSR sendPos recvPos
  split_ifs with h1 h2 h2
  · rw [follow_le (div_nonneg h2 h.1.le)]; ring
  · rw [follow_le (le_trans (by linarith [not_le.mp h2]) (Mr_ge (not_le.mp h2)))]; ring
  · rw [follow_le (div_nonneg h2 h.1.le)]; ring
  · have hx := not_le.mp h2
    rw [leg2_le (le_trans (by linarith) (Mr_ge hx)), follow_le (by linarith)]; ring

/-- The strategy of [Czyzowicz2021GroupEvacuation] Theorem 1. -/
noncomputable def senderReceiver : SearchStrategy := linePlan posSR (3 + 2 * Real.sqrt 2) senders

/-- The sender/receiver strategy `senderReceiver` is admissible for the generated parts `Models.parts_line_sr`: `linePlan_admissible` with `posSR_origin` and `posSR_lip`, and sender/receiver communication via `refSR` (a robot deviating from its reference motion has found the exit or met the sender). -/
theorem senderReceiver_admissible : Admissible Models.parts_line_sr senderReceiver := by
  have h := r2_facts
  refine linePlan_admissible _ _ _ _ rfl rfl rfl (show (2 : ℕ) = 2 from rfl)
    (fun w _ i => posSR_origin _ i) (fun w _ i => posSR_lip _ i) ?_ rfl
    Model.Algorithm.Deterministic.admitsCoinFree
  intro w w' hw hw'
  refine commOk_parts rfl (Or.inr (Or.inl ⟨rfl, rfl⟩)) ?_
  refine linePlan_commOk _ _ _ _ .sr rfl refSR ?_ w w' hw hw'
  intro v hv i s hdiv
  set x := v.hidden 0 with hxdef
  by_cases hi0 : i.val = 0
  · have hd : sendPos x s ≠ r2 * s := by
      simpa only [posSR, refSR, if_pos hi0] using hdiv
    by_cases hx : 0 ≤ x
    · have hF : x / r2 < s := by
        unfold sendPos at hd; rw [if_pos hx] at hd; exact follow_ne hd
      refine ⟨i, x / r2, div_nonneg hx h.1.le, hF.le, ?_, learns_self _ _ _ i hF.le⟩
      rw [posSR_of_eq hi0]
      unfold sendPos; rw [if_pos hx, follow_le le_rfl]
      field_simp [h.1.ne']
    · -- the receiver has found the exit at `-x` and catches the sender at `Mr x`
      have hx' : x < 0 := not_le.mp hx
      have hMs : Mr x < s := by
        unfold sendPos at hd; rw [if_neg hx] at hd; exact follow_ne hd
      refine ⟨r1, -x, by linarith, (Mr_ge hx').trans hMs.le, ?_, ?_⟩
      · rw [posSR_of_ne r1_ne, recvPos_le hx' le_rfl]; ring
      · refine Or.inl (Or.inr ⟨Mr x, Mr_ge hx', hMs.le, ?_⟩)
        show (!₂[posSR v.weight v.queen x r1 (Mr x), 0] : E) = !₂[posSR v.weight v.queen x i (Mr x), 0]
        rw [posSR_of_ne r1_ne, posSR_of_eq hi0, recvPos_meet hx']
        unfold sendPos; rw [if_neg hx, follow_le le_rfl]
        rfl
  · have hd : recvPos x s ≠ (-1) * s := by
      simpa only [posSR, refSR, if_neg hi0] using hdiv
    by_cases hx : 0 ≤ x
    · -- the sender has found the exit and transmits
      have hF : x / r2 < s := by
        unfold recvPos at hd; rw [if_pos hx] at hd; exact follow_ne hd
      refine ⟨r0, x / r2, div_nonneg hx h.1.le, hF.le, ?_, ?_⟩
      · rw [posSR_of_eq (show r0.val = 0 from rfl)]
        unfold sendPos; rw [if_pos hx, follow_le le_rfl]
        field_simp [h.1.ne']
      · exact Or.inr ⟨rfl, hi0, hF.le⟩
    · have hx' : x < 0 := not_le.mp hx
      have hF : -x < s := by
        by_contra hc
        exact hd (recvPos_le hx' (not_lt.mp hc))
      refine ⟨i, -x, by linarith, hF.le, ?_, learns_self _ _ _ i hF.le⟩
      rw [posSR_of_ne hi0, recvPos_le hx' le_rfl]; ring

noncomputable def senderReceiverAlgo : Models.model_line_sr.Algo :=
  ⟨senderReceiver, senderReceiver_admissible⟩

theorem senderReceiver_solves (w : Models.model_line_sr.World) :
    Models.model_line_sr.Solves senderReceiverAlgo w := by
  obtain ⟨hx1, hdist, hpt, hmem⟩ := line_facts (P := Models.parts_line_sr) rfl w.2
  obtain ⟨hs, h1, h2⟩ := sqrt2_facts
  have hr := r2_facts
  change ∀ i : Fin 2, i.val ∉ w.1.faulty → ∃ t, 0 ≤ t ∧
    t ≤ (3 + 2 * Real.sqrt 2) * dist w.1.start w.1.hidden ∧ ∃ e ∈ w.1.exits,
      (!₂[posSR w.1.weight w.1.queen (w.1.hidden 0) i t, 0] : E) = e
  set x := w.1.hidden 0 with hxdef
  intro i _
  rw [hdist]
  have hxr : ∀ y : ℝ, y / r2 = (1 + Real.sqrt 2) * y := by
    intro y
    rw [div_eq_iff hr.1.ne']
    unfold r2
    linear_combination (-y) * hs
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    by_cases hi0 : i.val = 0
    · refine ⟨x / r2, div_nonneg hx hr.1.le, ?_, w.1.hidden, hmem, ?_⟩
      · rw [hxr]; nlinarith
      · rw [posSR_of_eq hi0]
        unfold sendPos
        rw [if_pos hx, follow_le le_rfl, show r2 * (x / r2) = x by field_simp [hr.1.ne']]
        exact hpt
    · refine ⟨2 * (x / r2) + x, by have := div_nonneg hx hr.1.le; linarith, ?_, w.1.hidden,
        hmem, ?_⟩
      · rw [hxr]; exact le_of_eq (by ring)
      · rw [posSR_of_ne hi0]
        unfold recvPos; rw [if_pos hx]
        have hF := div_nonneg hx hr.1.le
        rw [follow_arrive (by linarith)]
        · exact hpt
        · rw [show x - (-1) * (x / r2) = x + x / r2 by ring, abs_of_nonneg (by linarith)]
          linarith
  · have hx' : x < 0 := not_le.mp hx
    rw [abs_of_neg hx']
    have hM := Mr_spec x
    have hMx := Mr_ge hx'
    have hP : 0 ≤ Pr x := mul_nonneg hr.1.le (by linarith)
    have htime : Mr x + (Pr x - x) ≤ (3 + 2 * Real.sqrt 2) * -x := by
      refine le_of_eq ?_
      unfold Pr
      unfold r2 at hM ⊢
      linear_combination (1 + Real.sqrt 2) * hM + Mr x * hs
    refine ⟨Mr x + (Pr x - x), by linarith, htime, w.1.hidden, hmem, ?_⟩
    by_cases hi0 : i.val = 0
    · rw [posSR_of_eq hi0]
      unfold sendPos; rw [if_neg hx]
      rw [follow_arrive (by linarith)]
      · exact hpt
      · rw [show x - r2 * Mr x = -(Pr x - x) by unfold Pr; ring, abs_neg,
          abs_of_nonneg (by linarith)]
        linarith
    · rw [posSR_of_ne hi0]
      unfold recvPos; rw [if_neg hx]
      rw [leg2_arrive (Mr_ge hx') (Pr_reach hx') (by linarith)]
      · exact hpt
      · rw [show x - Pr x = -(Pr x - x) by ring, abs_neg, abs_of_nonneg (by linarith)]
        linarith

/-- **`obligation_Czyzowicz2021GroupEvacuation_line_sr_0`** ([Czyzowicz2021GroupEvacuation]
Theorem 1), over the generated model: one sender and one receiver evacuate the line with
competitive ratio at most `3 + 2√2`. -/
theorem Czyzowicz2021GroupEvacuation_line_sr_0 :
    Claims.evacuation.obligation_Czyzowicz2021GroupEvacuation_line_sr_0
      Models.model_line_sr Models.model_line_sr_assumptions := by
  refine ⟨senderReceiverAlgo, trivial, trivial, trivial, ?_,
    admits_line_instance _ _ senderReceiverAlgo (show (2 : ℕ) = 2 from rfl) (show 1 ≤ 2 by norm_num) rfl rfl trivial
      (by first | trivial | exact fun h => nomatch h | exact fun _ => le_rfl | exact le_rfl),
    fun w _ => senderReceiver_solves w⟩
  intro w
  change senderReceiver.dist.expect (fun _ => senderReceiver.T) ≤ 3 + 2 * Real.sqrt 2
  rw [SearchDistribution.expect_const]
  exact le_rfl

/-! ## The stopped doubling plan: weighted evacuation within `9` -/

/-- A time at which the doubling path is at `x` (`≤ 9|x|` when `|x| ≥ 1`). -/
noncomputable def hitT (x : ℝ) : ℝ :=
  if h : 1 ≤ |x| then Classical.choose (MobilityMatters.Survey.LinearSearch.doubling_reaches x h)
  else 0

theorem hitT_spec {x : ℝ} (h : 1 ≤ |x|) :
    0 ≤ hitT x ∧ hitT x ≤ 9 * |x| ∧ MobilityMatters.Survey.LinearSearch.doublingPos (hitT x) = x := by
  unfold hitT
  rw [dif_pos h]
  exact Classical.choose_spec (MobilityMatters.Survey.LinearSearch.doubling_reaches x h)

theorem hitT_nonneg (x : ℝ) : 0 ≤ hitT x := by
  unfold hitT
  split_ifs with h
  · exact (Classical.choose_spec (MobilityMatters.Survey.LinearSearch.doubling_reaches x h)).1
  · exact le_rfl

/-- The doubling path, stopped at `hitT x`. -/
noncomputable def dstop (x t : ℝ) : ℝ :=
  MobilityMatters.Survey.LinearSearch.doublingPos (min t (hitT x))

theorem dstop_lip (x : ℝ) : Lip1 (dstop x) := by
  intro s t hs hst
  have h0 : 0 ≤ min s (hitT x) := le_min hs (hitT_nonneg x)
  have h1 : min s (hitT x) ≤ min t (hitT x) := min_le_min_right _ hst
  have h2 := MobilityMatters.Survey.LinearSearch.doublingPos_lipschitz h0 h1
  have h3 : min t (hitT x) - min s (hitT x) ≤ t - s := by
    simp only [min_def]; split_ifs <;> linarith
  exact h2.trans h3

theorem dstop_origin (x : ℝ) : dstop x 0 = 0 := by
  unfold dstop
  rw [min_eq_left (hitT_nonneg x)]
  exact MobilityMatters.Survey.LinearSearch.doublingPos_zero

theorem dstop_div {x s : ℝ} (h : dstop x s ≠ MobilityMatters.Survey.LinearSearch.doublingPos s) :
    hitT x < s := by
  by_contra hs
  exact h (by unfold dstop; rw [min_eq_left (not_lt.mp hs)])

theorem dstop_stay {x t : ℝ} (h : 1 ≤ |x|) (ht : hitT x ≤ t) : dstop x t = x := by
  unfold dstop
  rw [min_eq_right ht]
  exact (hitT_spec h).2.2

noncomputable def dplan : ℝ → ℕ → ℝ → Fin 2 → ℝ → ℝ := fun _ _ x _ => dstop x

noncomputable def dref : ℝ → ℕ → Fin 2 → ℝ → ℝ :=
  fun _ _ _ => MobilityMatters.Survey.LinearSearch.doublingPos

/-- Both robots on the doubling path, stopped at the exit; claimed ratio `9`. -/
noncomputable def stoppedDoubling : SearchStrategy := linePlan dplan 9 ∅

/-- **The stopped doubling plan is admissible** in every fault-free line variant of two
robots with equal speeds, whatever the communication. -/
theorem stoppedDoubling_admissible (P : Parts) (hline : P.domain = Family.Domain.Line.meaning)
    (hspeeds : P.speeds = Model.Speeds.Equal.meaning)
    (hfaults : P.faults = Model.Faults.None.meaning) (hrob : P.robots.ok 2)
    (hc : P.communication = Model.Communication.F2f.meaning ∨
      P.communication = Model.Communication.Sr.meaning ∨
      P.communication = Model.Communication.Wireless.meaning)
    (hstart : P.goal.startOk = Goal.commonStart) (hcoins : P.algorithm.AdmitsCoinFree) :
    Admissible P stoppedDoubling := by
  refine linePlan_admissible _ _ _ P hline hspeeds hfaults hrob
    (fun w _ i => dstop_origin _) (fun w _ i => dstop_lip _) ?_ hstart hcoins
  intro w w' hw hw'
  have key : ∀ c : Communication, CommOk c stoppedDoubling w w' := by
    intro c
    refine linePlan_commOk _ _ _ P c hline dref ?_ w w' hw hw'
    intro v hv i s h
    have hF : hitT (v.hidden 0) < s := dstop_div (x := v.hidden 0) h
    exact ⟨i, hitT (v.hidden 0), hitT_nonneg _, hF.le,
      dstop_stay (line_facts hline hv).1 le_rfl, learns_self _ _ _ i hF.le⟩
  rcases hc with hc | hc | hc
  · exact commOk_parts hfaults (Or.inl ⟨rfl, hc⟩) (key .f2f)
  · exact commOk_parts hfaults (Or.inr (Or.inl ⟨rfl, hc⟩)) (key .sr)
  · exact commOk_parts hfaults (Or.inr (Or.inr ⟨rfl, hc⟩)) (key .wireless)

/-- **The stopped doubling plan meets the weighted goal within the ratio `9`.** -/
theorem stoppedDoubling_weighted {P : Parts} (hline : P.domain = Family.Domain.Line.meaning)
    {w : SearchInstance} (hw : WellFormed P w) :
    Family.Evacuation.Goal.Weighted.meaning.within Model.Algorithm.Deterministic.meaning
      stoppedDoubling w := by
  intro hW
  obtain ⟨hx1, hdist, hpt, hmem⟩ := line_facts hline hw
  obtain ⟨hH0, hH9, -⟩ := hitT_spec hx1
  refine ⟨r0, r1, hitT (w.hidden 0), hitT (w.hidden 0), rfl, rfl, hH0, hH0,
    ⟨w.hidden, hmem, fun s hs => ?_⟩, ⟨w.hidden, hmem, fun s hs => ?_⟩, ?_⟩
  · show (!₂[dstop (w.hidden 0) s, 0] : E) = w.hidden
    rw [dstop_stay hx1 hs]; exact hpt
  · show (!₂[dstop (w.hidden 0) s, 0] : E) = w.hidden
    rw [dstop_stay hx1 hs]; exact hpt
  · show weightedTime w.weight (hitT (w.hidden 0)) (hitT (w.hidden 0)) ≤
      9 * dist w.start w.hidden
    have hne : (1 + w.weight) ≠ 0 := by linarith
    rw [hdist, weightedTime, show (hitT (w.hidden 0) + w.weight * hitT (w.hidden 0)) /
      (1 + w.weight) = hitT (w.hidden 0) by field_simp]
    exact hH9

/-- The stopped doubling plan in the face-to-face weighted model. -/
noncomputable def stoppedDoublingF2F : Models.model_line_weighted_f2f.Algo :=
  ⟨stoppedDoubling, stoppedDoubling_admissible Models.parts_line_weighted_f2f rfl rfl rfl (show (2 : ℕ) = 2 from rfl)
    (Or.inl rfl) rfl Model.Algorithm.Deterministic.admitsCoinFree⟩

/-- The stopped doubling plan in the wireless weighted model. -/
noncomputable def stoppedDoublingWireless : Models.model_line_weighted_wireless.Algo :=
  ⟨stoppedDoubling, stoppedDoubling_admissible Models.parts_line_weighted_wireless rfl rfl rfl (show (2 : ℕ) = 2 from rfl)
    (Or.inr (Or.inr rfl)) rfl Model.Algorithm.Deterministic.admitsCoinFree⟩

theorem stoppedDoublingF2F_solves (w : Models.model_line_weighted_f2f.World) :
    Models.model_line_weighted_f2f.Solves stoppedDoublingF2F w :=
  stoppedDoubling_weighted (P := Models.parts_line_weighted_f2f) rfl w.2

theorem stoppedDoublingWireless_solves (w : Models.model_line_weighted_wireless.World) :
    Models.model_line_weighted_wireless.Solves stoppedDoublingWireless w :=
  stoppedDoubling_weighted (P := Models.parts_line_weighted_wireless) rfl w.2

/-- The former generated statement of `obligation_Georgiou2023WeightedLine_line_weighted_f2f_0`
(measure unconstrained, `Claim … finite`), kept as a solvability lemma: the stopped doubling
plan solves every instance with the ratio `9`.  Hub task 227 (20 Nov 2026) restated the row as
the uniform `4+2√2` ([Georgiou2023WeightedLine] Lemma 4.9, Thm 4.10), which this plan does not
meet; the restated row is STATED ONLY. -/
theorem Georgiou2023WeightedLine_line_weighted_f2f_0_weakened :
    Claim Models.model_line_weighted_f2f Bound.finite Bound.finite Bound.finite Bound.finite :=
  ⟨stoppedDoublingF2F, trivial, trivial, trivial, trivial,
    admits_line_instance _ _ stoppedDoublingF2F (show (2 : ℕ) = 2 from rfl) (show 1 ≤ 2 by norm_num) rfl rfl
      trivial (fun _ => le_rfl),
    fun w _ => stoppedDoublingF2F_solves w⟩

/-! ## Weighted evacuation, wireless, one weight at a time: `1 + √(2W/(1+W))` -/

/-- The speed of the heavy robot, `s₀(W) = √(2 + 2/W) - 1` ([Georgiou2023WeightedLine] §3). -/
noncomputable def s0 (W : ℝ) : ℝ := Real.sqrt (2 + 2 / W) - 1

/-- The heavy robot is robot `1`. -/
def isH : ℕ → Fin 2 → Prop := fun _ i => i.val = 1

theorem s0_facts {W : ℝ} (hW : 1 ≤ W) : 0 < s0 W ∧ s0 W ≤ 1 := by
  have hW0 : 0 < W := by linarith
  have h2 : 0 < 2 / W := div_pos (by norm_num) hW0
  have h2' : 2 / W ≤ 2 := by rw [div_le_iff₀ hW0]; linarith
  have hu := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 + 2 / W by linarith)
  have hu0 := Real.sqrt_nonneg (2 + 2 / W)
  unfold s0
  constructor <;> nlinarith

/-- The weight of a well-formed weighted instance is at least `1`. -/
theorem weight_ge {P : Parts} (hg : P.goal = Family.Evacuation.Goal.Weighted.meaning)
    {w : SearchInstance} (hw : WellFormed P w) : 1 ≤ w.weight := by
  have h := hw.weightOk
  rw [hg] at h
  exact (Family.Evacuation.Goal.Weighted.weightOk_iff w).1 h

/-- The strategy of [Georgiou2023WeightedLine] Theorem 3.2 for the weight `W₀`: the light
robot walks right at unit speed, the heavy one left at `s₀`; claimed ratio
`1 + √(2W₀/(1+W₀))`. -/
noncomputable def weightedSplit (W₀ : ℝ) : SearchStrategy :=
  linePlan (splitPos s0 isH) (1 + Real.sqrt (2 * W₀ / (1 + W₀))) ∅

theorem weightedSplit_admissible (W₀ : ℝ) :
    Admissible Models.parts_line_weighted_wireless (weightedSplit W₀) :=
  split_admissible s0 isH _ ∅ _ rfl rfl rfl (show (2 : ℕ) = 2 from rfl) rfl
    (fun _ hw => s0_facts (weight_ge rfl hw))
    (fun _ _ => ⟨⟨r0, by simp [isH, r0]⟩, ⟨r1, rfl⟩⟩) rfl
    Model.Algorithm.Deterministic.admitsCoinFree

/-- The arithmetic of [Georgiou2023WeightedLine] Theorem 3.2: both cases give exactly
`1 + √(2W/(1+W))`. -/
theorem weighted_split_time {W x : ℝ} (hW : 1 ≤ W) :
    weightedTime W (if 0 ≤ x then x else 2 * (-x / s0 W) + -x)
      (if 0 ≤ x then (2 + s0 W) * x else -x / s0 W) ≤
      (1 + Real.sqrt (2 * W / (1 + W))) * |x| := by
  have hW0 : 0 < W := by linarith
  have h1W : 0 < 1 + W := by linarith
  set K := Real.sqrt (2 * W * (1 + W)) with hKdef
  have hK : K * K = 2 * W * (1 + W) := Real.mul_self_sqrt (by positivity)
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hKW : W < K := by nlinarith
  have hu : Real.sqrt (2 + 2 / W) = K / W := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp
    linear_combination (-1 : ℝ) * hK
  have hg : Real.sqrt (2 * W / (1 + W)) = K / (1 + W) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp
    linear_combination (-1 : ℝ) * hK
  have hs0 : s0 W = (K - W) / W := by
    unfold s0; rw [hu]; field_simp
  have hs0pos : 0 < s0 W := (s0_facts hW).1
  rw [hg]
  unfold weightedTime
  rw [div_le_iff₀ h1W]
  by_cases hx : 0 ≤ x
  · rw [if_pos hx, if_pos hx, abs_of_nonneg hx, hs0]
    refine le_of_eq ?_
    field_simp
    ring
  · have hx' : x < 0 := not_le.mp hx
    rw [if_neg hx, if_neg hx, abs_of_neg hx']
    set m := -x / s0 W with hmdef
    have hms : m * s0 W = -x := by rw [hmdef]; field_simp
    have hm : m * (K - W) = W * -x := by
      rw [hs0] at hms
      field_simp at hms
      linarith
    have hkey : ((2 + W) * m - (W + K) * -x) * (K - W) = 0 := by
      linear_combination (2 + W) * hm - (-x) * hK
    have hkey' : (2 + W) * m = (W + K) * -x := by
      have := (mul_eq_zero.mp hkey).resolve_right (by linarith)
      linarith
    rw [show (1 + K / (1 + W)) * -x * (1 + W) = (1 + W) * -x + K * -x by field_simp; ring]
    linarith

/-- **The survey's bound, one weight at a time** ([Georgiou2023WeightedLine] Theorem 3.2):
for every weight `W₀ ≥ 1` some admissible algorithm of the generated wireless model has the
measure `1 + √(2W₀/(1+W₀))` and solves every admitted instance of weight `W₀`.  (The
generated row asks one algorithm for every weight; see `WeightedLower`.) -/
theorem weighted_wireless_per_weight (W₀ : ℝ) (hW : 1 ≤ W₀) :
    ∃ A : Models.model_line_weighted_wireless.Algo,
      Models.model_line_weighted_wireless.agents A = 2 ∧
      (∀ w, Models.model_line_weighted_wireless.cost A w = 1 + Real.sqrt (2 * W₀ / (1 + W₀))) ∧
      (∃ w, Models.model_line_weighted_wireless.admits A w ∧ w.1.weight = W₀) ∧
      ∀ w, Models.model_line_weighted_wireless.admits A w → w.1.weight = W₀ →
        Models.model_line_weighted_wireless.Solves A w := by
  refine ⟨⟨weightedSplit W₀, weightedSplit_admissible W₀⟩, rfl, ?_, ?_, ?_⟩
  · intro w
    change (weightedSplit W₀).dist.expect (fun _ => (weightedSplit W₀).T) = _
    rw [SearchDistribution.expect_const]
    rfl
  · have h := wellFormed_instanceOf Models.parts_line_weighted_wireless .line .one 2
      (show (2 : ℕ) = 2 from rfl) (by norm_num) (exitsOne_ok_instanceOf _ _ _)
      (line_ok_instanceOf _ _) trivial (fun _ => le_rfl)
    exact ⟨⟨{ instanceOf .line .one 2 with weight := W₀ },
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        fun _ => hW⟩⟩, rfl, rfl⟩
  · intro w _ hwW
    obtain ⟨hx1, hdist, hpt, hmem⟩ := line_facts (P := Models.parts_line_weighted_wireless)
      rfl w.2
    have hW1 : 1 ≤ w.1.weight := weight_ge (P := Models.parts_line_weighted_wireless) rfl w.2
    have hρ : 0 < s0 w.1.weight := (s0_facts hW1).1
    change 1 ≤ w.1.weight → ∃ (a b : Fin 2) (t₁ t₂ : ℝ), a.val = 0 ∧ b.val = 1 ∧ 0 ≤ t₁ ∧
      0 ≤ t₂ ∧ (∃ e ∈ w.1.exits, ∀ s, t₁ ≤ s →
        (!₂[splitPos s0 isH w.1.weight w.1.queen (w.1.hidden 0) a s, 0] : E) = e) ∧
      (∃ e ∈ w.1.exits, ∀ s, t₂ ≤ s →
        (!₂[splitPos s0 isH w.1.weight w.1.queen (w.1.hidden 0) b s, 0] : E) = e) ∧
      weightedTime w.1.weight t₁ t₂ ≤
        (1 + Real.sqrt (2 * W₀ / (1 + W₀))) * dist w.1.start w.1.hidden
    intro _
    set x := w.1.hidden 0 with hxdef
    refine ⟨r0, r1, if 0 ≤ x then x else 2 * (-x / s0 w.1.weight) + -x,
      if 0 ≤ x then (2 + s0 w.1.weight) * x else -x / s0 w.1.weight, rfl, rfl, ?_, ?_,
      ⟨w.1.hidden, hmem, fun s hs => ?_⟩, ⟨w.1.hidden, hmem, fun s hs => ?_⟩, ?_⟩
    · split_ifs with hx
      · exact hx
      · have := div_nonneg (by linarith [not_le.mp hx] : (0 : ℝ) ≤ -x) hρ.le; linarith
    · split_ifs with hx
      · exact mul_nonneg (by linarith) hx
      · exact div_nonneg (by linarith [not_le.mp hx]) hρ.le
    · rw [split_A_stay hρ (show ¬ isH w.1.queen r0 by simp [isH, r0]) hs]; exact hpt
    · rw [split_B_stay hρ (show isH w.1.queen r1 from rfl) hs]; exact hpt
    · rw [hdist, ← hwW]
      exact weighted_split_time hW1

#print axioms Georgiou2023WeightedLine_line_priority_wireless_0
#print axioms Georgiou2023WeightedLine_line_priority_f2f_0
#print axioms Czyzowicz2021GroupEvacuation_line_sr_0
#print axioms Georgiou2023WeightedLine_line_weighted_f2f_0_weakened
#print axioms stoppedDoublingWireless_solves
#print axioms weighted_wireless_per_weight

end MobilityMatters.Survey.EvacuationRows.LineRows
