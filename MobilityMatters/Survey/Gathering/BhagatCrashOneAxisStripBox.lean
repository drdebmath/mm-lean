module

public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisCapture
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisClimbMono
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopHold
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopFlush

@[expose] public section

/-!
# `GatheringObstructed`: the abscissae stay in a bounded interval

Hub task #1231 piece (strip of the climb #1219/#1196), [Bhagat2016Faulttolerant] (papers/Bhagat2016Faulttolerant.pdf) Algorithm GatheringObstructed p.58-59, Lemma 7 and Theorem 3 p.60-61.
`strip_box`: from some time on every robot's abscissa lies in a fixed interval `[X₀, X₁]`.

| Source | Lean name | Status |
|---|---|---|
| [Bhagat2016Faulttolerant] Theorem 3 p.60-61 (the robots stay in a bounded strip), task #1292 | `strip_box` | PROVED (over the ASYNC event runs, under the hypotheses of `BhagatCrashOneAxisClimbStrip.strip`) |
| the destination under a single top point is the own point or a seen point | `sb_dest` | PROVED |

Proof: `X₁ = -X₀ = S`, a bound at time `T₂` on the abscissae of all positions, targets in
progress and points of held snapshots (`hB`, summed over the robots).  For `t ≥ T₂` they stay in
`[-S, S]`: a *Look* stores the current positions (`phase_looked_step`); a move goes along the
segment to its target (`EState.pos_run`, `sb_seg_x`); a *Compute* is a correct robot's (crashed
robots have no event from `T₂ ≥ crashAt` on), whose destination is its own point or a seen point
(`sb_dest`, from `htop`), and the new target lies on the segment to it (`stopPoint_mem_segment`).
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisStripBox

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram

/-- Abscissae along a segment stay in an interval containing both ends. -/
theorem sb_seg_x {x y z : P} {X₀ X₁ : ℝ} (h : z ∈ segment ℝ x y)
    (hx : X₀ ≤ x 0 ∧ x 0 ≤ X₁) (hy : X₀ ≤ y 0 ∧ y 0 ≤ X₁) : X₀ ≤ z 0 ∧ z 0 ≤ X₁ := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have e0 : a * X₀ + b * X₀ = X₀ := by rw [← add_mul, hab, one_mul]
  have e1 : a * X₁ + b * X₁ = X₁ := by rw [← add_mul, hab, one_mul]
  have h1 := mul_le_mul_of_nonneg_left hx.1 ha
  have h2 := mul_le_mul_of_nonneg_left hy.1 hb
  have h3 := mul_le_mul_of_nonneg_left hx.2 ha
  have h4 := mul_le_mul_of_nonneg_left hy.2 hb
  constructor <;> linarith

/-- **The destination under a single top point** `g` (seen, and respected by the own point and
every seen point) is the own point or a seen point. -/
theorem sb_dest (b : Bool) (p g : P) (S : Finset P) (hgS : g ∈ S)
    (hS : ∀ x ∈ S, x 1 ≤ g 1 ∧ (x 1 = g 1 → x = g)) (hp : p 1 ≤ g 1 ∧ (p 1 = g 1 → p = g)) :
    bdestB b p S = p ∨ bdestB b p S ∈ S := by
  by_cases h : (upPts p S).Nonempty
  · exact BhagatCrashOneAxisTopFlush.bdest_up_mem b p S h
  · left
    have hpg : p = g := by
      by_contra hne
      have hlt : p 1 < g 1 := lt_of_le_of_ne hp.1 (fun e => hne (hp.2 e))
      exact h ⟨g, Finset.mem_filter.2 ⟨hgS, hlt⟩⟩
    have hl : ¬ (linePts p S).Nonempty := by
      rintro ⟨x, hx⟩
      rw [linePts, Finset.mem_filter] at hx
      obtain ⟨hxS, hx1, hxp⟩ := hx
      apply hxp
      rw [(hS x hxS).2 (by rw [hx1, hpg]), hpg]
    rw [bdestB, dite_eq_right h, dite_eq_right hl]

/-- A point that is the own point or a seen point lies in an interval containing both. -/
theorem sb_box_of {X₀ X₁ : ℝ} {D p : P} {S : Finset P} (hD : D = p ∨ D ∈ S)
    (hp : X₀ ≤ p 0 ∧ p 0 ≤ X₁) (hS : ∀ x ∈ S, X₀ ≤ x 0 ∧ x 0 ≤ X₁) :
    X₀ ≤ D 0 ∧ D 0 ≤ X₁ := by
  rcases hD with h | h
  · rw [h]; exact hp
  · exact hS _ h

theorem strip_box {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (d : PlaneEventCrash r)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    (hfair : ∀ i, i ∉ d.crashed → ∀ T, ∃ t ≥ T, r.Completes t i)
    (T : ℕ) (g : P)
    (htop : ∀ t ≥ T,
      ((∃ j, r.posAt t j = g) ∧
        ∀ j, r.posAt t j 1 ≤ g 1 ∧ (r.posAt t j 1 = g 1 → r.posAt t j = g)) ∧
      (∀ j, j ∉ d.crashed → ∀ y : P, (r.state t).phase j = .moving y →
        y 1 ≤ g 1 ∧ (y 1 = g 1 → y = g)) ∧
      (∀ j, j ∉ d.crashed → ∀ a cf, (r.state t).phase j = .looked a cf →
        (∃ l, (show P from (cf l).1) = g) ∧
          ∀ l, (show P from (cf l).1) 1 ≤ g 1 ∧ ((show P from (cf l).1) 1 = g 1 → (show P from (cf l).1) = g)))
    (T₂ : ℕ) (hT₂ : T ≤ T₂) (hcr : ∀ j ∈ d.crashed, d.crashAt j ≤ T₂) :
    ∃ X₀ X₁ : ℝ, ∃ TX : ℕ, ∀ t ≥ TX, ∀ j, X₀ ≤ r.posAt t j 0 ∧ r.posAt t j 0 ≤ X₁ := by
  have _hf := hfair
  -- a bound at time `T₂` for each robot
  have hB : ∀ j, ∃ M : ℝ, 0 ≤ M ∧ |r.posAt T₂ j 0| ≤ M ∧
      (∀ y : P, (r.state T₂).phase j = .moving y → |y 0| ≤ M) ∧
      (∀ a cf, (r.state T₂).phase j = .looked a cf → ∀ l, |(show P from (cf l).1) 0| ≤ M) := by
    intro j
    by_cases hm : ∃ y : P, (r.state T₂).phase j = .moving y
    · obtain ⟨y, hy⟩ := hm
      refine ⟨|r.posAt T₂ j 0| + |y 0|, by positivity, by linarith [abs_nonneg (y 0)],
        fun y' hy' => ?_, fun a cf hl => ?_⟩
      · rw [hy] at hy'
        have hyy := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj hy'
        rw [← hyy]
        linarith [abs_nonneg (r.posAt T₂ j 0)]
      · rw [hy] at hl
        cases hl
    · by_cases hl : ∃ a cf, (r.state T₂).phase j = .looked a cf
      · obtain ⟨a, cf, hl⟩ := hl
        have hsum0 : 0 ≤ ∑ l, |(show P from (cf l).1) 0| :=
          Finset.sum_nonneg (fun i _ => abs_nonneg _)
        refine ⟨|r.posAt T₂ j 0| + ∑ l, |(show P from (cf l).1) 0|,
          add_nonneg (abs_nonneg _) hsum0, by linarith, fun y hy => absurd ⟨y, hy⟩ hm,
          fun a' cf' hl' l => ?_⟩
        rw [hl] at hl'
        obtain ⟨-, hcf⟩ := MobilityMatters.Assemble.PlaneEvents.Phase.looked.inj hl'
        subst hcf
        have h1 : |(show P from (cf l).1) 0| ≤ ∑ l, |(show P from (cf l).1) 0| :=
          Finset.single_le_sum (f := fun l => |(show P from (cf l).1) 0|)
            (fun i _ => abs_nonneg _) (Finset.mem_univ l)
        linarith [abs_nonneg (r.posAt T₂ j 0)]
      · exact ⟨|r.posAt T₂ j 0|, abs_nonneg _, le_rfl, fun y hy => absurd ⟨y, hy⟩ hm,
          fun a cf h => absurd ⟨a, cf, h⟩ hl⟩
  choose M hM0 hMp hMm hMl using hB
  obtain ⟨S, hMS⟩ : ∃ S : ℝ, ∀ j, M j ≤ S :=
    ⟨∑ i, M i, fun j => Finset.single_le_sum (fun i _ => hM0 i) (Finset.mem_univ j)⟩
  -- the invariant from `T₂` on
  have hinv : ∀ t ≥ T₂, ∀ j, (-S ≤ r.posAt t j 0 ∧ r.posAt t j 0 ≤ S) ∧
      (∀ y : P, (r.state t).phase j = .moving y → -S ≤ y 0 ∧ y 0 ≤ S) ∧
      (∀ a cf, (r.state t).phase j = .looked a cf →
        ∀ l, -S ≤ (show P from (cf l).1) 0 ∧ (show P from (cf l).1) 0 ≤ S) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro j
      exact ⟨abs_le.1 ((hMp j).trans (hMS j)),
        fun y hy => abs_le.1 ((hMm j y hy).trans (hMS j)),
        fun a cf hl l => abs_le.1 ((hMl j a cf hl l).trans (hMS j))⟩
    | succ t ht ih =>
      have hpos : ∀ i, r.posAt (t + 1) i = r.posAt t i ∨ ∃ y : P,
          (r.state t).phase i = .moving y ∧
          (r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) y ∨ r.posAt (t + 1) i = y) := fun i =>
        MobilityMatters.Assemble.PlaneEvents.EState.pos_run (alg := PlaneAlgo.algorithm axes alg)
          (paths := MobilityMatters.Assemble.PlaneEvents.planePaths axes alg)
          (r.state t) (r.adv t) (r.ev t) i
      intro j
      refine ⟨?_, ?_, ?_⟩
      · rcases hpos j with h | ⟨y, hy, h | h⟩
        · rw [h]; exact (ih j).1
        · exact sb_seg_x h (ih j).1 ((ih j).2.1 y hy)
        · rw [h]; exact (ih j).2.1 y hy
      · intro y hy
        rcases BhagatCrashOneAxisCapture.phase_moving_step r t j y hy with hm | ⟨hev, a, cf, hl⟩
        · exact (ih j).2.1 y hm
        · have hj : j ∉ d.crashed := by
            intro hjc
            exact d.frozen j hjc t (le_trans (hcr j hjc) ht) (by rw [hev]; rfl)
          obtain ⟨bb, τ, hτ⟩ := hrule t j a cf hev hl
          rw [hτ] at hy
          have hyy := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj hy
          rw [← hyy]
          have htT : T ≤ t := le_trans hT₂ ht
          obtain ⟨hg, hS⟩ := (htop t htT).2.2 j hj a cf hl
          have hD := sb_dest bb (r.posAt t j) g (Finset.univ.image fun l => ((cf l).1 : P))
            (by
              obtain ⟨l, hl'⟩ := hg
              exact Finset.mem_image.2 ⟨l, Finset.mem_univ _, hl'⟩)
            (by
              intro x hx
              obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
              exact hS l)
            ((htop t htT).1.2 j)
          exact sb_seg_x (stopPoint_mem_segment _ _ _ _) (ih j).1
            (sb_box_of hD (ih j).1 (by
              intro x hx
              obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
              exact (ih j).2.2 a cf hl l))
      · intro a cf hl l
        rcases BhagatCrashOneAxisTopFlush.phase_looked_step r t j a cf hl with hl' | ⟨-, -, hcf⟩
        · exact (ih j).2.2 a cf hl' l
        · subst hcf
          exact (ih l).1
  exact ⟨-S, S, T₂, fun t ht j => (hinv t ht j).1⟩

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisStripBox
