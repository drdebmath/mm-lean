module

public import MobilityMatters.Survey.Separation.Opaque.ThreeWaiting

@[expose] public section

/-!
# Separation of opaque robots in SSYNC: Lemma 5 is false for the third revision

Hub task #7000.  `RevisedThree.Lemma5R` for `RevisedThree.revStep3`, the step of the third revision of **the revised
program** (`Opaque/RevisedThree.lean`), is **false** for every constant: a fair run with six robots and two colours
has period 5, and is never in the end phase and never at rest.  Source of the algorithm that was revised:
[Pyati2026Separation], Theorem 1, p. 23, and Lemma 5, p. 21 (arXiv version 2510.22434; the journal version was not
read).  This is a result about our revised program, never about the algorithm as printed.  No survey row is booked,
and no repair is proposed.

| source | Lean name | status |
|---|---|---|
| Lemma 5, p. 21, third form: `∃ c, Lemma5R revStep3 c` | `not_lemma5R`, `not_exists_lemma5R` | REFUTED, for every `c`, no hypothesis |
| all stage statements of the third revision | `not_stageProps3_revStep3` | REFUTED, for every `c`, no hypothesis; so the hypothesis of `RevisedThree.theorem1_of_stages3` never holds |
| the start: grid points, ends of one colour, no leader | `base_grid`, `base_ext` | PROVED, for `base 1` and `base 13` |
| the five rounds | `cycle` | PROVED, no hypothesis; all signs of the frames are `1` |
| the run | `trace_run`, `sched_ssync`, `trace_never` | PROVED, no hypothesis: a fair SSYNC run, never `Last3`, never `Done` |
| `Last3` has a state with two colours | `last3_two_colours` | PROVED, no hypothesis: `base 13`, distinct robots, every colour on two robots |
| Lemmas 1 to 4 and 6, pp. 16-22, third form | `Lemma1R`, `Lemma3R`, `Lemma4R`, `Lemma6R` | STATED ONLY, in `RevisedThree`; nothing is said about them here |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY; not proved and not refuted here |

`Lemma5R` speaks about the abstract runs `Stages.Run`.  That an admitted run of the engine follows this schedule, so
that `program3` does not solve the model, is **not** proved here.

## The run

Robots `0`, `1`, `2` have colour `0`, robots `3`, `4`, `5` have colour `1`.  The ends are `0 = (-1, 0)` and
`1 = (1, 0)`; the others are on the lower semicircle, on slots of the chart.  Robot `2` is on slot 1 of the right
half.  Robots `3`, `4`, `5` are on slots 1, 3, 8 of the left half, so `5` is the lowest, and slot 8 is marked.

1. `{0,1,2,3,4}` active: all stay but `2`, which dives to half the radius (`round1`).
2. `{3}`: the view of `3` is not legal, since `2` is inside and not settled; `3` slides off its slot (`round2`).
3. `{2}`: the view of `2` is not legal, since `3` is off the grid; `2` goes over the diameter (`round3`).
4. `{2}`: it lands on the semicircle, off the grid (`round4`).
5. `{2,3,5}`: `5` stays, since `4` is in its way; `2` and `3` go back to their slots 1 (`round5`).

This is the start again.  Rounds 2 to 4 use only where the short moves can end, not their values.

**The cause is one stale mark.**  Robot `2` is the only one that is not sorted.  It does not see its own colour; it
sees all others sorted and a marked slot, and takes the state for the end phase.  In the end phase the mark would
be the number of its semicircle; here nobody has set it.  The clause `Skip3` lets the others ignore `2`, but it does
not stop `2`.

## Search before the proof (scratch program, 1500 bits, equality at 250 digits; not exact, no proof)

The cycle was found by hand from the rule and then replayed: 60 of 60 variants came back to their start (both orders
of the colours, other slots, random signs in two thirds of them), and no state on the way was in the end phase.  No
exhaustive search was made.  The stale marks that refuted the first revision (`StageInside.stale_mark`,
`StageSectors.stuck`) were not replayed with their coordinates; the start here is a stale mark of the same kind.
-/

namespace MobilityMatters.Survey.Separation.Opaque.ThreeSectors

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (refl Diam unitOf allOthers mem_pos eq_polar)
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting
open MobilityMatters.Survey.Separation.Opaque.TwoLanding (L0 R0 l00 l01 r00 r01 mid_LR rad_LR unit_LR onCirc_LR
  inDisc_LR)

noncomputable section

/-! ## The chart keeps the order of heights -/

section Chart

variable {m : ℕ} {D : View m}

theorem unwarp_lt (hm : 0 < m) {s t : ℝ} (h : s < t) : unwarp D s < unwarp D t := by
  obtain ⟨b0, b1⟩ := brk_bounds hm
  obtain ⟨a0, a1⟩ := alpha_bounds (D := D) hm
  have b2 : 0 < brk m := by linarith [Real.pi_pos]
  have c1 : 0 < D.alpha / 2 / brk m := div_pos a0 b2
  have c2 : 0 < (Real.pi / 2 - D.alpha / 2) / (Real.pi / 2 - brk m) := div_pos (by linarith) (by linarith)
  have e : brk m * (D.alpha / 2 / brk m) = D.alpha / 2 := mul_div_cancel₀ _ b2.ne'
  unfold unwarp
  split_ifs with h1 h2 h2
  · exact mul_lt_mul_of_pos_right h c1
  · have h3 := mul_le_mul_of_nonneg_right h1 c1.le
    have h4 := mul_pos (sub_pos.2 (not_le.1 h2)) c2
    linarith
  · exact absurd (h.le.trans h2) h1
  · have h3 := mul_lt_mul_of_pos_right (sub_lt_sub_right h (brk m)) c2
    linarith

/-- **The chart keeps the order of the heights** on the lower unit semicircle. -/
theorem bend_lt (hm : 0 < m) {z z' : ℝ × ℝ} (hC : OnC z) (h : z.2 < 0) (hC' : OnC z') (h' : z'.2 < 0)
    (hlt : z'.2 < z.2) : (bend (unwarp D) z').2 < (bend (unwarp D) z).2 := by
  obtain ⟨e, θ, he, h0, h1, rfl⟩ := onC_polar hC h
  obtain ⟨e', θ', he', h0', h1', rfl⟩ := onC_polar hC' h'
  have hp : ∀ e θ : ℝ, (polar e θ 1).2 = -Real.sin θ := fun e θ => by simp [polar]
  rw [bend_polar (unwarp_half hm) he h0 h1, bend_polar (unwarp_half hm) he' h0' h1', hp, hp]
  rw [hp, hp] at hlt
  have ht : θ < θ' := by
    by_contra hc
    have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h1 (not_lt.1 hc)
    linarith
  have k := unwarp_bounds (D := D) hm h0 h1
  have k' := unwarp_bounds (D := D) hm h0' h1'
  have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) k'.2.1 (unwarp_lt (D := D) hm ht)
  linarith

end Chart

/-! ## Everybody in sight, and a good move -/

section Sight

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {i : Fin n}

/-- With everybody in sight, a robot with the frame of sign `1` goes where `rule3` says. -/
theorem dest_all (hsee : ∀ i j, i ≠ j → SeesOpaque p i j) (i : Fin n) :
    destOf revisedThree col 1 p i = rule3 (p i) (allOthers p col i) := by
  have h := InnerPoint.globalView_all (col := col) hsee i 1
  simp only [InnerPoint.flip_one] at h
  unfold destOf
  simp only [InnerPoint.flip_one]
  rw [h]; rfl

/-- **After a good move of one robot everybody still sees everybody.** -/
theorem sees_move (hsee : ∀ i j, i ≠ j → SeesOpaque p i j) (hp : Function.Injective p) (hq : ∀ j, j ≠ i → q j = p j)
    (hg : RevisedTwo.Good ((allOthers p col i).image Prod.fst) (p i) (q i)) :
    ∀ j k, j ≠ k → SeesOpaque q j k := by
  intro j k hjk l hlj hlk hmem
  have hT : ∀ x y : Fin n, x ≠ i → y ≠ i → x ≠ y → turn (p x) (p y) (q i) ≠ 0 := fun x y hx hy hxy =>
    hg.2.2 _ (mem_pos.2 ⟨x, hx, rfl⟩) _ (mem_pos.2 ⟨y, hy, rfl⟩) (hp.ne hxy)
  obtain ⟨s, t, hs, ht, hst, e⟩ := hmem
  have e0 : s * q j 0 + t * q k 0 = q l 0 := by simpa using congrArg (fun x : P => x 0) e
  have e1 : s * q j 1 + t * q k 1 = q l 1 := by simpa using congrArg (fun x : P => x 1) e
  have hs' : s = 1 - t := by linarith
  by_cases h1 : j = i
  · subst h1
    refine hT k l hjk.symm hlj hlk.symm ?_
    rw [hq k hjk.symm, hq l hlj] at e0 e1
    unfold turn; rw [← e0, ← e1, hs']; ring
  by_cases h2 : k = i
  · subst h2
    refine hT j l h1 hlk hlj.symm ?_
    rw [hq j h1, hq l hlk] at e0 e1
    unfold turn; rw [← e0, ← e1, hs']; ring
  by_cases h3 : l = i
  · subst h3
    refine hT j k h1 h2 hjk ?_
    rw [hq j h1, hq k h2] at e0 e1
    unfold turn; rw [← e0, ← e1, hs']; ring
  · rw [hq j h1, hq k h2, hq l h3] at e
    exact hsee j k hjk l hlj hlk ⟨s, t, hs, ht, hst, e⟩

variable {a b : Fin n}

/-- The view of a robot between the ends, in the chart, without a reference to its frame. -/
theorem chart_rv (hm : 0 < m) (H : Diam p a b) (hp : Function.Injective p) (i : Fin n) :
    chart (Revised.viewIn p a b col i) = rv (pl m p a b) col 1 i := by
  obtain ⟨a', b', hf, -, -, h⟩ := frame (col := col) hm H hp (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)
  rcases hf with ⟨-, rfl, rfl⟩ | ⟨h0, -, -⟩
  · simpa only [Distinct.flip_id] using h i
  · norm_num at h0

theorem semi_pl (hm : 0 < m) (H : Diam p a b) (hp : Function.Injective p) (htw : Twice col)
    (hC : ∀ i, OnC (unitOf p a b i)) : SemiWorld (pl m p a b) col a b :=
  have U := pl_world hm H hp htw
  ⟨U, fun i => by
    by_cases ha : i = a
    · rw [ha, U.left]; norm_num [OnC, endL]
    by_cases hb : i = b
    · rw [hb, U.right]; norm_num [OnC, endR]
    exact (bend_onC hm ((unit_neg H.left).2 (H.below i ha hb).1)).2 (hC i)⟩

/-- On a full semicircle all views are frames of one view. -/
theorem fr_of (W : SemiWorld (pl m p a b) col a b) (i0 : Fin n) (h0 : i0 ∈ body a b) (hi : i ∈ body a b) :
    Fr (rv (pl m p a b) col 1 i0) (pl m p a b) col (body a b) a b (rv (pl m p a b) col 1 i) 1 i where
  hs := Or.inl rfl
  rd := ⟨a, b, Or.inl ⟨rfl, rfl, rfl⟩, rv_reads W (Or.inl ⟨rfl, rfl, rfl⟩) hi⟩
  hn := by rw [rv_n W (Or.inl rfl), rv_n W (Or.inl rfl)]
  hk := by rw [world_k W.toUnitWorld, world_k W.toUnitWorld]
  rk hab c := (Codes.rank_eq W.toUnitWorld hab (Or.inl rfl) (mem_body.1 hi).1 (mem_body.1 hi).2 c).trans
    (Codes.rank_eq W.toUnitWorld hab (Or.inl rfl) (mem_body.1 h0).1 (mem_body.1 h0).2 c).symm

/-- The ends of a configuration under its diameter are determined. -/
theorem diam_unique {a' b' : Fin n} (H : Diam p a b) (H' : Diam p a' b') : a' = a ∧ b' = b := by
  have key : ∀ x, (∀ y, p y 1 ≤ p x 1) → x = a ∨ x = b := fun x hx => by
    by_contra h
    push Not at h
    exact absurd (hx a) (not_le.2 (H.below x h.1 h.2).1)
  have top : ∀ y, p y 1 ≤ p a' 1 := fun y => by
    by_cases h1 : y = a'
    · rw [h1]
    by_cases h2 : y = b'
    · rw [h2, H'.level]
    exact (H'.below y h1 h2).1.le
  have h1 := H.left
  have h2 := H'.left
  rcases key a' top with rfl | rfl <;> rcases key b' (fun y => H'.level ▸ top y) with rfl | rfl
  · exact absurd h2 (lt_irrefl _)
  · exact ⟨rfl, rfl⟩
  · exact absurd h2 (not_lt.2 h1.le)
  · exact absurd h2 (lt_irrefl _)

end Sight

/-! ## Rational places over the unit diameter -/

section Rational

variable {m : ℕ} {D : View m}

/-- A place of the lower unit semicircle at a rational multiple of `π` is a rational point. -/
theorem rat_of {q : P} (hC : q 0 ^ 2 + q 1 ^ 2 = 1) (h : q 1 < 0) {r : ℚ} (hr : q 1 = -Real.sin (r * Real.pi)) :
    RatPt L0 R0 q := by
  refine ⟨⟨by rw [l00]; nlinarith [sq_nonneg (q 1)], by rw [r00]; nlinarith [sq_nonneg (q 1)],
    by rw [l01]; exact h.le⟩, ?_⟩
  obtain ⟨s, hs, e⟩ := eq_polar (z := (q 0, q 1)) hC (θ := r * Real.pi) hr
  have e0 := congrArg Prod.fst e
  simp only [polar] at e0
  rw [mid_LR, rad_LR, l01]
  rcases hs with rfl | rfl
  · exact ⟨r, 1, by rw [e0]; push_cast; ring, by rw [hr]; push_cast; ring⟩
  · refine ⟨1 - r, 1, ?_, ?_⟩
    · rw [pi_sub_rat, Real.cos_pi_sub, e0]; push_cast; ring
    · rw [pi_sub_rat, Real.sin_pi_sub, hr]; push_cast; ring

/-- A place that the chart shows at a target of the protocol is a rational point. -/
theorem rat_of_target (hm : 0 < m) {q : P} (h : Target (cp D L0 R0 q)) : RatPt L0 R0 q := by
  have hab : L0 0 < R0 0 := by rw [l00, r00]; norm_num
  obtain ⟨-, -, h1, h2⟩ := go_spec (D := D) (z := L0) hm ∅ hab h
  rwa [cp_inj hm hab h2] at h1

/-- **A good place is no rational point** over ends in sight. -/
theorem good_not_rat {S : Finset P} {z q : P} (ha : L0 ∈ S) (hb : R0 ∈ S) (h : RevisedTwo.Good S z q) :
    ¬ RatPt L0 R0 q := by
  have e : ∀ v, out z v 1 = v := fun v => P_ext (by simp [out]) (by simp [out])
  have := h.1 L0 (Finset.mem_insert_of_mem ha) R0 (Finset.mem_insert_of_mem hb) 1 1 le_rfl le_rfl
  simp only [e] at this
  exact this (by rw [l01, r01]) (by rw [l00, r00]; norm_num)

end Rational

/-! ## The configurations of the cycle -/

section Cycle

open Classical

/-- Only the numbers of this view are used: six robots, a palette of two colours. -/
def R62 : View 2 := numV 6 2

theorem r62_n : R62.n = 6 := numV_n (by norm_num) (by norm_num)

/-- The place, in the plane, of the grid point `f` of the half `e`. -/
def gp (e : ℝ) (f : ℕ) : P := perform3 R62 L0 R0 L0 ∅ (.go (R62.grid e f))

/-- **The configurations**: ends `0`, `1`, the robot `2` at `u`, the robot `3` at `v`, and the robots `4`, `5` on the
slots `3` and `8` of the left half. -/
def place (u v : P) : Config 6 := ![L0, R0, u, v, gp (-1) 3, gp (-1) 8]

/-- The ends and robot `2` have one colour, the others the second one. -/
def lcol : Fin 6 → Fin 2 := ![0, 0, 0, 1, 1, 1]

theorem lcol_twice : Twice lcol := by unfold Twice; decide
theorem lcol_two : TwoColours lcol := ⟨0, 3, by decide⟩
theorem lcol_card : (Finset.univ.image lcol).card = 2 := by decide

theorem six (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by revert i; decide

variable {u v : P}

theorem ends_lt : L0 0 < R0 0 := by rw [l00, r00]; norm_num

theorem numI {D : View 2} (h : D.n = 6) : D.I = 24 := by unfold View.I; rw [h]

/-- The facts on a grid point in the plane. -/
theorem gp_spec {e : ℝ} (he : e = 1 ∨ e = -1) {f : ℕ} (h1 : 1 ≤ f) (h2 : f ≤ 24) :
    gp e f 0 ^ 2 + gp e f 1 ^ 2 = 1 ∧ gp e f 1 < 0 ∧ cp R62 L0 R0 (gp e f) = R62.grid e f := by
  obtain ⟨k1, k2, -, k4⟩ := go_spec (D := R62) (z := L0) (by norm_num) ∅ ends_lt
    (target_grid (E := R62) (by norm_num) he h1 (by rw [numI r62_n]; exact h2))
  exact ⟨(onCirc_LR _).1 k1, by rw [l01] at k2; exact k2, k4⟩

/-- A place that a chart with six robots shows at a grid point is `gp`. -/
theorem eq_gp {e : ℝ} (he : e = 1 ∨ e = -1) {f : ℕ} (h1 : 1 ≤ f) (h2 : f ≤ 24) {q : P}
    (h : cp R62 L0 R0 q = R62.grid e f) : q = gp e f :=
  cp_inj (by norm_num) ends_lt (h.trans (gp_spec he h1 h2).2.2.symm)

/-- **The chart keeps the half** of a place of the semicircle. -/
theorem cp_side {q : P} (hC : q 0 ^ 2 + q 1 ^ 2 = 1) (h : q 1 < 0) : side (cp R62 L0 R0 q) = side (q 0, q 1) := by
  obtain ⟨e, θ, he, h0, h1, h2⟩ := onC_polar (z := (q 0, q 1)) hC h
  unfold cp
  rw [unit_LR, h2, bend_polar (unwarp_half (by norm_num)) he h0 h1]
  rcases h1.lt_or_eq with h3 | h3
  · have := unwarp_bounds (D := R62) (by norm_num) h0 h1
    rw [Codes.side_polar he (Real.cos_pos_of_mem_Ioo ⟨by linarith, this.2.2 h3⟩),
      Codes.side_polar he (Real.cos_pos_of_mem_Ioo ⟨by linarith, h3⟩)]
  · rw [h3, unwarp_half (by norm_num)]

theorem side_pos {x y : ℝ} : side (x, y) = 1 ↔ 0 < x := by
  unfold side; simp only; split_ifs with h1 h2 <;> norm_num <;> linarith
theorem side_neg {x y : ℝ} : side (x, y) = -1 ↔ x < 0 := by
  unfold side; simp only; split_ifs with h1 h2 <;> norm_num <;> linarith

theorem gp_side {e : ℝ} (he : e = 1 ∨ e = -1) {f : ℕ} (h1 : 1 ≤ f) (h2 : f < 24) :
    side (gp e f 0, gp e f 1) = e := by
  obtain ⟨k1, k2, k3⟩ := gp_spec he h1 h2.le
  rw [← cp_side k1 k2, k3, side_grid he (by rw [numI r62_n]; exact h2)]

/-- A lower robot of the unit disc keeps the ends the ends. -/
theorem place_diam (hu : u 0 ^ 2 + u 1 ^ 2 ≤ 1) (hu1 : u 1 < 0) (hv : v 0 ^ 2 + v 1 ^ 2 ≤ 1) (hv1 : v 1 < 0) :
    Diam (place u v) 0 1 where
  level := l01.trans r01.symm
  left := ends_lt
  below i h0 h1 := by
    have h3 := gp_spec (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) (f := 3) (by norm_num) (by norm_num)
    have h8 := gp_spec (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) (f := 8) (by norm_num) (by norm_num)
    show place u v i 1 < L0 1 ∧ InDisc L0 R0 (place u v i)
    rw [inDisc_LR, l01]
    rcases six i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exact ⟨hu1, hu⟩
    · exact ⟨hv1, hv⟩
    · exact ⟨h3.2.1, h3.1.le⟩
    · exact ⟨h8.2.1, h8.1.le⟩

/-- **All robots of the configuration are on the semicircle.** -/
structure Arcs (u v : P) : Prop where
  cu : u 0 ^ 2 + u 1 ^ 2 = 1
  lu : u 1 < 0
  cv : v 0 ^ 2 + v 1 ^ 2 = 1
  lv : v 1 < 0
  inj : Function.Injective (place u v)

/-- The places in the chart. -/
def wp (u v : P) : Fin 6 → ℝ × ℝ := pl 2 (place u v) 0 1

theorem wp_eq (i : Fin 6) : wp u v i = cp R62 L0 R0 (place u v i) := rfl

theorem mem_b {i : Fin 6} : i ∈ body (0 : Fin 6) 1 ↔ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  rw [mem_body]; revert i; decide

namespace Arcs

variable (A : Arcs u v)
include A

theorem diam : Diam (place u v) 0 1 := place_diam A.cu.le A.lu A.cv.le A.lv

theorem on (i : Fin 6) : place u v i 0 ^ 2 + place u v i 1 ^ 2 = 1 := by
  rcases six i with rfl | rfl | rfl | rfl | rfl | rfl
  · show L0 0 ^ 2 + L0 1 ^ 2 = 1; rw [l00, l01]; norm_num
  · show R0 0 ^ 2 + R0 1 ^ 2 = 1; rw [r00, r01]; norm_num
  · exact A.cu
  · exact A.cv
  · exact (gp_spec (Or.inr rfl) (by norm_num) (by norm_num)).1
  · exact (gp_spec (Or.inr rfl) (by norm_num) (by norm_num)).1

theorem onC (i : Fin 6) : OnC (unitOf (place u v) 0 1 i) := by
  show OnC (Program.unit L0 R0 (place u v i))
  rw [unit_LR]; exact A.on i

theorem sees (i j : Fin 6) (h : i ≠ j) : SeesOpaque (place u v) i j := Circle.sees ⟨0, 1, A.diam, A.onC⟩ A.inj h

theorem semi : SemiWorld (wp u v) lcol 0 1 := semi_pl (by norm_num) A.diam A.inj lcol_twice A.onC

/-- A robot between the ends performs the protocol on the places of the chart. -/
theorem rule {i : Fin 6} (hi : i ∈ body (0 : Fin 6) 1) : ∃ g : Prop, g ∧
    rule3 (place u v i) (allOthers (place u v) lcol i) =
      perform3 (Revised.viewIn (place u v) 0 1 lcol i) L0 R0 (place u v i)
        ((allOthers (place u v) lcol i).image Prod.fst) (act3 (rv (wp u v) lcol 1 i) g) := by
  obtain ⟨h0, h1⟩ := mem_body.1 hi
  refine ⟨Apart3 (Revised.viewIn (place u v) 0 1 lcol i), ?_, ?_⟩
  · intro z hz hz'
    exfalso
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hz' (A.onC i)
    · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ho
      exact hz' (A.onC j)
  · rw [rule3_circle A.diam A.onC h0 h1, chart_rv (by norm_num) A.diam A.inj]; rfl

end Arcs

theorem rv6_n (A : Arcs u v) (i : Fin 6) : (rv (wp u v) lcol 1 i).n = 6 := rv_n A.semi (Or.inl rfl) i
theorem rv6_k (A : Arcs u v) (i : Fin 6) : (rv (wp u v) lcol 1 i).k = 2 :=
  (world_k A.semi.toUnitWorld 1 i).trans lcol_card

theorem num_one : Codes.number lcol (lcol 0) 1 = 1 := by
  unfold Codes.number
  rw [ite_eq_right (by decide), Nat.add_eq_right, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ h
  revert c; decide
theorem num_zero : Codes.number lcol (lcol 0) 0 = 2 := (number_top (col := lcol) 0).trans lcol_card

/-! ### The states on the grid -/

/-- The index of each robot, if robot `2` is on slot `f`. -/
def ix (f : ℕ) : Fin 6 → ℕ := ![0, 0, f, 1, 3, 8]
/-- The half of each robot. -/
def sg : Fin 6 → ℝ := ![0, 0, 1, -1, -1, -1]

/-- The state with robot `2` on slot `f` of the right half, robot `3` on slot `1` of the left one. -/
def base (f : ℕ) : Config 6 := place (gp 1 f) (gp (-1) 1)

section Grid

variable {f : ℕ} (hf : f = 1 ∨ f = 13)
include hf

theorem ix_range {i : Fin 6} (hi : i ∈ body (0 : Fin 6) 1) : (sg i = 1 ∨ sg i = -1) ∧ 1 ≤ ix f i ∧ ix f i < 24 ∧
    base f i = gp (sg i) (ix f i) := by
  rcases mem_b.1 hi with rfl | rfl | rfl | rfl
  · exact ⟨Or.inl rfl, by show 1 ≤ f; omega, by show f < 24; omega, rfl⟩
  · exact ⟨Or.inr rfl, by show 1 ≤ 1; omega, by show 1 < 24; omega, rfl⟩
  · exact ⟨Or.inr rfl, by show 1 ≤ 3; omega, by show 3 < 24; omega, rfl⟩
  · exact ⟨Or.inr rfl, by show 1 ≤ 8; omega, by show 8 < 24; omega, rfl⟩

theorem wp_grid {i : Fin 6} (hi : i ∈ body (0 : Fin 6) 1) :
    wp (gp 1 f) (gp (-1) 1) i = R62.grid (sg i) (ix f i) := by
  obtain ⟨h1, h2, h3, h4⟩ := ix_range hf hi
  rw [wp_eq]
  show cp R62 L0 R0 (base f i) = _
  rw [h4]; exact (gp_spec h1 h2 h3.le).2.2

theorem base_inj : Function.Injective (base f) := by
  have key : ∀ i ∈ body (0 : Fin 6) 1, ∀ j ∈ body (0 : Fin 6) 1, base f i = base f j → i = j := by
    intro i hi j hj h
    obtain ⟨a1, a2, a3, -⟩ := ix_range hf hi
    obtain ⟨b1, b2, b3, -⟩ := ix_range hf hj
    have h1 : R62.grid (sg i) (ix f i) = R62.grid (sg j) (ix f j) := by
      rw [← wp_grid hf hi, ← wp_grid hf hj, wp_eq, wp_eq]; exact congrArg _ h
    have hI := numI r62_n
    have h2 := congrArg R62.idx h1
    rw [idx_grid _ a2 (by omega), idx_grid _ b2 (by omega)] at h2
    have h3 := congrArg side h1
    rw [side_grid a1 (by omega), side_grid b1 (by omega)] at h3
    rcases mem_b.1 hi with rfl | rfl | rfl | rfl <;> rcases mem_b.1 hj with rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | (exfalso; revert h2; simp [ix]; done)
      | (exfalso; revert h3; norm_num [sg])
  have low : ∀ i ∈ body (0 : Fin 6) 1, base f i 1 < 0 := fun i hi => by
    obtain ⟨h1, h2, h3, h4⟩ := ix_range hf hi
    rw [h4]; exact (gp_spec h1 h2 h3.le).2.1
  have hb0 : base f 0 1 = 0 := l01
  have hb1 : base f 1 1 = 0 := r01
  have hne : base f 0 ≠ base f 1 := fun h => by
    have := congrArg (fun x : P => x 0) h
    exact ends_lt.ne this
  have hcase : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i ∈ body (0 : Fin 6) 1 := fun i => by
    rw [mem_b]; revert i; decide
  intro i j h
  have h1 := congrArg (fun x : P => x 1) h
  simp only at h1
  rcases hcase i with rfl | rfl | hi <;> rcases hcase j with rfl | rfl | hj
  · rfl
  · exact absurd h hne
  · have := low j hj; linarith
  · exact absurd h.symm hne
  · rfl
  · have := low j hj; linarith
  · have := low i hi; linarith
  · have := low i hi; linarith
  · exact key i hi j hj h

theorem base_arcs : Arcs (gp 1 f) (gp (-1) 1) := by
  have h1 := gp_spec (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) (f := f) (by omega) (by omega)
  have h2 := gp_spec (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) (f := 1) (by omega) (by omega)
  exact ⟨h1.1, h1.2.1, h2.1, h2.2.1, base_inj hf⟩

/-- The view that all others are compared with. -/
def Rb (f : ℕ) : View 2 := rv (wp (gp 1 f) (gp (-1) 1)) lcol 1 2

theorem rb_idx {i : Fin 6} (hi : i ∈ body (0 : Fin 6) 1) : (Rb f).idx (wp (gp 1 f) (gp (-1) 1) i) = ix f i := by
  have hn : (Rb f).n = R62.n := (rv6_n (base_arcs hf) 2).trans r62_n.symm
  obtain ⟨-, h2, h3, -⟩ := ix_range hf hi
  rw [idx_num hn, wp_grid hf hi]
  exact idx_grid _ h2 (by rw [numI r62_n]; exact h3)

theorem rb_arc {i : Fin 6} (hi : i ∈ body (0 : Fin 6) 1) : ¬ (Rb f).Arc (wp (gp 1 f) (gp (-1) 1) i) := fun h => by
  have h1 := idx_of_arc h
  rw [rb_idx hf hi] at h1
  have := (ix_range hf hi).2.1; omega

theorem rb_frame {i : Fin 6} (hi : i ∈ body (0 : Fin 6) 1) :
    Fr (Rb f) (wp (gp 1 f) (gp (-1) 1)) lcol (body 0 1) 0 1 (rv (wp (gp 1 f) (gp (-1) 1)) lcol 1 i) 1 i :=
  fr_of (base_arcs hf).semi 2 (mem_b.2 (Or.inl rfl)) hi

theorem rb_rank (c : Fin 2) : (Rb f).rank c = Codes.number lcol (lcol 0) c :=
  Codes.rank_eq (base_arcs hf).semi.toUnitWorld rfl (Or.inl rfl) (by decide) (by decide) c

theorem rb_wd : Wd (Rb f) (wp (gp 1 f) (gp (-1) 1)) lcol (body 0 1) 0 1 where
  hm := by norm_num
  onC j _ := (base_arcs hf).semi.onC j
  inj j _ j' _ h := (base_arcs hf).semi.inj h
  grid := ⟨fun j hj _ _ _ h => absurd h (rb_arc hf hj), fun j hj => Or.inr (by
    rw [rb_idx hf hj]; exact (ix_range hf hj).2.1)⟩
  two := by rw [Rb, rv6_k (base_arcs hf)]; norm_num
  diff h := absurd rfl h
  same _ l := by
    by_cases h : l = 2
    · exact ⟨3, mem_b.2 (by decide), by rw [h]; decide⟩
    · exact ⟨2, mem_b.2 (by decide), fun e => h e.symm⟩
  low _ := ⟨3, mem_b.2 (by decide), by
    rw [rb_rank hf, Rb, rv6_k (base_arcs hf)]; show Codes.number lcol (lcol 0) 1 < 2; rw [num_one]; norm_num⟩

/-- The robots `3`, `4`, `5` are in the sector of their colour, robot `5` on a marked slot. -/
theorem rb_sorted {i : Fin 6} (hi : i = 3 ∨ i = 4 ∨ i = 5) :
    (Rb f).Sorted (wp (gp 1 f) (gp (-1) 1) i, lcol i) := by
  have hn : (Rb f).n = 6 := rv6_n (base_arcs hf) 2
  have hk : (Rb f).k = 2 := rv6_k (base_arcs hf) 2
  have hI := numI hn
  have hb : i ∈ body (0 : Fin 6) 1 := mem_b.2 (Or.inr hi)
  unfold View.Sorted
  simp only
  rw [rb_idx hf hb, rb_rank hf]
  rcases hi with rfl | rfl | rfl
  · refine ⟨Or.inl ?_, ?_⟩
    · show (Rb f).Plain 1
      unfold View.Plain View.off; rw [hI, hn]; norm_num
    · show (Rb f).sect 1 = Codes.number lcol (lcol 0) 1
      rw [num_one]; unfold View.sect; rw [hn]
  · refine ⟨Or.inl ?_, ?_⟩
    · show (Rb f).Plain 3
      unfold View.Plain View.off; rw [hI, hn]; norm_num
    · show (Rb f).sect 3 = Codes.number lcol (lcol 0) 1
      rw [num_one]; unfold View.sect; rw [hn]
  · refine ⟨Or.inr ?_, ?_⟩
    · show 0 < (Rb f).mark 8
      unfold View.mark View.off; rw [hI, hn, hk]; norm_num
    · show (Rb f).sect 8 = Codes.number lcol (lcol 0) 1
      rw [num_one]; unfold View.sect; rw [hn]

theorem rb_marked {i : Fin 6} (hi : i ∈ body (0 : Fin 6) 1) : Marked (rv (wp (gp 1 f) (gp (-1) 1)) lcol 1 i) := by
  refine (Wd.marked_iff (rb_frame hf hi) hi ((base_arcs hf).semi.onC i) fun x hx => rb_arc hf hx).2
    ⟨5, mem_b.2 (by decide), ?_⟩
  rw [rb_idx hf (mem_b.2 (by decide))]
  show 0 < (Rb f).mark 8
  have hn : (Rb f).n = 6 := rv6_n (base_arcs hf) 2
  have hk : (Rb f).k = 2 := rv6_k (base_arcs hf) 2
  unfold View.mark View.off; rw [numI hn, hn, hk]; norm_num

end Grid

/-! ### Round 1: four robots stay, robot `2` dives -/

theorem refl_one (z : ℝ × ℝ) : refl 1 z = z := Prod.ext (one_mul _) rfl

section First

variable {f : ℕ} (hf : f = 1 ∨ f = 13)
include hf

/-- **A robot whose others are all sorted takes the state for the end phase.** -/
theorem base_legit {i : Fin 6} (hi : i ∈ body (0 : Fin 6) 1)
    (hs : ∀ j ∈ body (0 : Fin 6) 1, j ≠ i → (Rb f).Sorted (wp (gp 1 f) (gp (-1) 1) j, lcol j)) {g : Prop} (hg : g) :
    Legit3 (rv (wp (gp 1 f) (gp (-1) 1)) lcol 1 i) g := by
  have F := rb_frame hf hi
  have W := rb_wd hf
  have hnA : ¬ ((rv (wp (gp 1 f) (gp (-1) 1)) lcol 1 i).Arc (rv (wp (gp 1 f) (gp (-1) 1)) lcol 1 i).me ∨
      (rv (wp (gp 1 f) (gp (-1) 1)) lcol 1 i).arcs.Nonempty) := by
    rintro (h | h)
    · rw [F.me] at h; exact rb_arc hf hi (F.arc.1 h)
    · obtain ⟨j, h1, -, h3⟩ := F.arcs_ne.1 h; exact rb_arc hf h1 h3
  refine ⟨(F.othersOK W rfl).2 fun j h1 h2 _ => hs j h1 h2, Or.inr (Or.inl ?_), hg, ?_⟩
  · rw [F.me]
    refine ⟨by rw [refl_one]; exact W.onC i hi, ?_⟩
    rw [F.idx, F.slot]
    rcases mem_b.1 hi with rfl | h
    · rw [rb_idx hf hi]
      show (Rb f).Slot f
      have hn : (Rb f).n = 6 := rv6_n (base_arcs hf) 2
      refine Or.inl ?_
      unfold View.Plain View.off
      rw [numI hn, hn]
      rcases hf with rfl | rfl <;> norm_num
    · exact (rb_sorted hf h).1
  · rw [ite_eq_right hnA]
    exact Or.inr (Or.inr (rb_marked hf hi))

theorem base_act {i : Fin 6} (hi : i ∈ body (0 : Fin 6) 1) (g : Prop) :
    act3 (rv (wp (gp 1 f) (gp (-1) 1)) lcol 1 i) g = unled3 (rv (wp (gp 1 f) (gp (-1) 1)) lcol 1 i) g := by
  have F := rb_frame hf hi
  have W := rb_wd hf
  rw [act3_grid (by norm_num) (F.hk ▸ W.two) (F.gridOK W), F.me,
    ite_eq_right fun h => rb_arc hf hi (F.arc.1 h),
    ite_eq_right fun h => by obtain ⟨j, h1, -, h3⟩ := F.arcs_ne.1 h; exact rb_arc hf h1 h3]

/-- **An end stays**, since nobody is on a heir place. -/
theorem base_ends {i : Fin 6} (hi : i = 0 ∨ i = 1) : rule3 (base f i) (allOthers (base f) lcol i) = base f i := by
  have A := base_arcs hf
  have key : ∀ (i : Fin 6) (s : ℝ), (s = 1 ∨ s = -1) →
      ¬ ∃ o ∈ (chart (viewAt (base f 0) (base f 1) (base f i) (allOthers (base f) lcol i))).others,
        o.1 = heirPt (chart (viewAt (base f 0) (base f 1) (base f i) (allOthers (base f) lcol i))) s := by
    rintro i s hs ⟨o, ho, h⟩
    have hc : chart (viewAt (base f 0) (base f 1) (base f i) (allOthers (base f) lcol i)) =
        rv (wp (gp 1 f) (gp (-1) 1)) lcol 1 i := by
      rw [viewAt_all]; exact chart_rv (by norm_num) A.diam A.inj i
    rw [hc] at ho h
    obtain ⟨j, -, h0, h1, rfl⟩ := (rv_others A.semi (Or.inl rfl)).1 ho
    have hj := mem_body.2 ⟨h0, h1⟩
    have h2 := congrArg Prod.snd h
    rw [refl_one] at h2
    have h3 := heir_idx (E := rv (wp (gp 1 f) (gp (-1) 1)) lcol 1 i) (by norm_num)
      (h2.trans (by rw [heir_snd, heir_snd]))
    rw [idx_num ((rv6_n A i).trans (rv6_n A 2).symm)] at h3
    have h4 := rb_idx hf hj
    unfold Rb at h4
    rw [h4] at h3
    have := (ix_range hf hj).2.1; omega
  rcases hi with rfl | rfl
  · exact rule3_left A.diam fun h => key 0 _ (Or.inr rfl) h.2.2.2
  · exact rule3_right A.diam fun h => key 1 _ (Or.inl rfl) h.2.2.2

end First

/-- Robot `2` on slot `1` is in the wrong sector. -/
theorem base_unsorted : ¬ (Rb 1).Sorted (wp (gp 1 1) (gp (-1) 1) 2, lcol 2) := by
  have hf : (1 : ℕ) = 1 ∨ (1 : ℕ) = 13 := Or.inl rfl
  have hn : (Rb 1).n = 6 := rv6_n (base_arcs hf) 2
  rintro ⟨-, h⟩
  simp only at h
  rw [rb_idx hf (mem_b.2 (by decide)), rb_rank hf] at h
  have h' : (Rb 1).sect 1 = Codes.number lcol (lcol 0) 0 := h
  rw [num_zero] at h'
  unfold View.sect at h'; rw [hn] at h'; norm_num at h'

/-- **The robots `3` and `4` wait** for the lower robot `5`. -/
theorem base_waits {i : Fin 6} (hi : i = 3 ∨ i = 4) :
    rule3 (base 1 i) (allOthers (base 1) lcol i) = base 1 i := by
  have hf : (1 : ℕ) = 1 ∨ (1 : ℕ) = 13 := Or.inl rfl
  have hb : i ∈ body (0 : Fin 6) 1 := mem_b.2 (by tauto)
  have h5 : (5 : Fin 6) ∈ body (0 : Fin 6) 1 := mem_b.2 (by decide)
  obtain ⟨g, -, h⟩ := (base_arcs hf).rule hb
  have F := rb_frame hf hb
  refine h.trans ?_
  rw [base_act hf hb]
  have i2 : (2 : Fin 6) ≠ i := by rcases hi with rfl | rfl <;> decide
  have i5 : (5 : Fin 6) ≠ i := by rcases hi with rfl | rfl <;> decide
  have hL : ¬ Legit3 (rv (wp (gp 1 1) (gp (-1) 1)) lcol 1 i) g := fun h =>
    base_unsorted ((F.othersOK (rb_wd hf) rfl).1 h.1 2 (mem_b.2 (by decide)) i2 (rb_arc hf (mem_b.2 (by decide))))
  have h5m := F.onW.2 ⟨5, h5, i5, rb_arc hf h5, rfl⟩
  have hlt : (refl 1 (wp (gp 1 1) (gp (-1) 1) 5)).2 < (rv (wp (gp 1 1) (gp (-1) 1)) lcol 1 i).me.2 := by
    rw [F.me, refl_one, refl_one, wp_grid hf hb, wp_grid hf h5]
    exact grid_lt (by norm_num) _ _ (by rcases hi with rfl | rfl <;> decide) (by rw [numI r62_n]; decide)
  have hu3 : unled3 (rv (wp (gp 1 1) (gp (-1) 1)) lcol 1 i) g = .stay := by
    unfold unled3
    rw [ite_eq_right hL,
      ite_eq_left ⟨_, h5m, fun h => h.2.2.2.1 ((F.sorted rfl _).2 (rb_sorted hf (by decide))), hlt⟩]
  rw [hu3]; rfl

/-- **Robot `2` dives** to the semicircle of half the radius. -/
theorem base_dives : rule3 (base 1 2) (allOthers (base 1) lcol 2) =
    dive 2 L0 R0 (gp 1 1) ((allOthers (base 1) lcol 2).image Prod.fst) (1 / 2) := by
  have hf : (1 : ℕ) = 1 ∨ (1 : ℕ) = 13 := Or.inl rfl
  have hb : (2 : Fin 6) ∈ body (0 : Fin 6) 1 := mem_b.2 (by decide)
  obtain ⟨g, hg, h⟩ := (base_arcs hf).rule hb
  have F := rb_frame hf hb
  have A := base_arcs hf
  refine h.trans ?_
  have hL := base_legit hf hb (fun j hj hne => rb_sorted hf ((mem_b.1 hj).resolve_left hne)) hg
  have hsect : (rv (wp (gp 1 1) (gp (-1) 1)) lcol 1 2).sect ((rv (wp (gp 1 1) (gp (-1) 1)) lcol 1 2).idx
      (rv (wp (gp 1 1) (gp (-1) 1)) lcol 1 2).me) = 1 := by
    rw [F.me, F.idx, rb_idx hf hb]
    show View.sect _ 1 = 1
    unfold View.sect; rw [rv6_n A 2]
  have hU : (rv (wp (gp 1 1) (gp (-1) 1)) lcol 1 2).MeU ∧ ∀ o ∈ (rv (wp (gp 1 1) (gp (-1) 1)) lcol 1 2).U,
      o.1.2 ≤ (rv (wp (gp 1 1) (gp (-1) 1)) lcol 1 2).me.2 := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, fun o ho => ?_⟩
    · rw [F.me, refl_one]; exact A.semi.onC 2
    · rw [F.me]; exact fun h => rb_arc hf hb (F.arc.1 h)
    · rw [hsect, rv6_k A 2]; norm_num
    · obtain ⟨j, hj, -, -, rfl⟩ := F.onW.1 (Finset.mem_filter.1 ho).1
      rw [F.me]
      simp only [refl_one]
      rw [wp_grid hf hb, wp_grid hf hj]
      rcases (show ix 1 j = 1 ∨ 1 < ix 1 j by have := (ix_range hf hj).2.1; omega) with e | e
      · rw [e]; show (R62.grid _ 1).2 ≤ (R62.grid _ 1).2; rw [grid_snd, grid_snd]
      · exact (grid_lt (by norm_num) _ _ e (by rw [numI r62_n]; exact (ix_range hf hj).2.2.1.le)).le
  rw [base_act hf hb]
  unfold unled3 goIn3
  rw [ite_eq_left hL, ite_eq_left hU, hsect, rv6_k A 2]
  show dive 2 L0 R0 (gp 1 1) ((allOthers (base 1) lcol 2).image Prod.fst) _ = _
  norm_num

/-! ### `Last3` can hold with two colours -/

/-- **A state of the end phase with two colours**: robot `2` on slot `13`, in the sector of its colour. -/
theorem last_base : Last3 lcol (base 13) := by
  have hf : (13 : ℕ) = 1 ∨ (13 : ℕ) = 13 := Or.inr rfl
  have A := base_arcs hf
  refine ⟨0, 1, A.diam, rfl, fun i h0 h1 => ?_⟩
  have hb := mem_body.2 ⟨h0, h1⟩
  have F := rb_frame hf hb
  have hv : Revised.viewOf lcol 1 (base 13) i = Revised.viewIn (base 13) 0 1 lcol i :=
    StageInside.viewOf_all A.diam A.sees h0 h1
  have e : chartOf lcol (base 13) i = rv (wp (gp 1 13) (gp (-1) 1)) lcol 1 i := by
    unfold chartOf
    rw [hv]
    exact chart_rv (by norm_num) A.diam A.inj i
  have h2 : (Rb 13).Sorted (wp (gp 1 13) (gp (-1) 1) 2, lcol 2) := by
    have hn : (Rb 13).n = 6 := rv6_n A 2
    unfold View.Sorted
    simp only
    rw [rb_idx hf (mem_b.2 (by decide)), rb_rank hf]
    refine ⟨Or.inl ?_, ?_⟩
    · show (Rb 13).Plain 13
      unfold View.Plain View.off; rw [numI hn, hn]; norm_num
    · show (Rb 13).sect 13 = Codes.number lcol (lcol 0) 0
      rw [num_zero]; unfold View.sect; rw [hn]
  rw [e]
  refine ⟨base_legit hf hb (fun j hj _ => ?_) ?_, ?_, ?_⟩
  · rcases mem_b.1 hj with rfl | hj
    · exact h2
    · exact rb_sorted hf hj
  · rw [hv]
    intro z hz hz'
    exfalso
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hz' (A.onC i)
    · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ho
      exact hz' (A.onC j)
  · rw [F.me]; exact fun h => rb_arc hf hb (F.arc.1 h)
  · rw [← Finset.not_nonempty_iff_eq_empty]
    intro h; obtain ⟨j, h1, -, h3⟩ := F.arcs_ne.1 h; exact rb_arc hf h1 h3

/-- **The hypotheses of `Lemma6R` can hold**: two colours, each on two robots, and `Last3`. -/
theorem last3_two_colours : Twice lcol ∧ Function.Injective (base 13) ∧ TwoColours lcol ∧ Last3 lcol (base 13) :=
  ⟨lcol_twice, base_inj (Or.inr rfl), lcol_two, last_base⟩

/-! ### Rounds 1 to 4: the short moves -/

theorem mem_S {p : Config 6} {i : Fin 6} (j : Fin 6) (h : j ≠ i) : p j ∈ (allOthers p lcol i).image Prod.fst :=
  mem_pos.2 ⟨j, h, rfl⟩

/-- One round with all signs `1`, robot by robot. -/
theorem step_eq {p q : Config 6} {σ : Set (Fin 6)} (hsee : ∀ i j, i ≠ j → SeesOpaque p i j)
    (h1 : ∀ i ∈ σ, rule3 (p i) (allOthers p lcol i) = q i) (h2 : ∀ i ∉ σ, p i = q i) :
    revStep3 6 2 lcol σ (fun _ => 1) p = q := by
  funext i
  show stepOf revisedThree lcol σ (fun _ => 1) p i = q i
  unfold stepOf
  by_cases h : i ∈ σ
  · rw [ite_eq_left h, dest_all hsee]; exact h1 i h
  · rw [ite_eq_right h]; exact h2 i h

theorem step_inj {p : Config 6} (hp : Function.Injective p) (σ : Set (Fin 6)) :
    Function.Injective (revStep3 6 2 lcol σ (fun _ => 1) p) :=
  keepsDistinct_revStep3 6 2 lcol lcol_twice σ _ p (fun _ => Or.inl rfl) hp

theorem gp_bend (e : ℝ) (f : ℕ) : (gp e f 0, gp e f 1) = bend (warp R62) (R62.grid e f) := by
  unfold gp; simp [perform3, Program.perform, mid_LR, rad_LR, l01]

theorem gp_rat {e : ℝ} (he : e = 1 ∨ e = -1) {f : ℕ} (h1 : 1 ≤ f) (h2 : f ≤ 24) :
    ∃ q : ℚ, gp e f 1 = -Real.sin (q * Real.pi) := by
  obtain ⟨⟨e', -, q, -, -, h⟩, -⟩ := target_bend (D := R62) (by norm_num)
    (target_grid (E := R62) (by norm_num) he h1 (by rw [numI r62_n]; exact h2))
  rw [← gp_bend] at h
  exact ⟨q, by have := congrArg Prod.snd h; simpa [polar] using this⟩

theorem gp_pos {f : ℕ} (h1 : 1 ≤ f) (h2 : f < 24) : 0 < gp 1 f 0 := side_pos.1 (gp_side (Or.inl rfl) h1 h2)
theorem gp_neg {f : ℕ} (h1 : 1 ≤ f) (h2 : f < 24) : gp (-1) f 0 < 0 := side_neg.1 (gp_side (Or.inr rfl) h1 h2)

/-- Slot `1` is near the middle column (R15). -/
theorem gp_strip : gp 1 1 0 < 2 / 5 := by
  have hm : 0 < 2 := by norm_num
  have ha := alpha_pos (D := R62) hm
  have hb := grid_ang (D := R62) hm (i := 1) (by rw [numI r62_n]; norm_num)
  have h1 := congrArg Prod.fst (gp_bend 1 1)
  have hw := warp_low (D := R62) hm (t := (1 : ℕ) * R62.alpha) (by push_cast; linarith) hb.2
  have h2 : bend (warp R62) (R62.grid 1 1) = polar 1 (warp R62 ((1 : ℕ) * R62.alpha)) 1 :=
    bend_polar (warp_half hm) (Or.inl rfl) (by push_cast; linarith) hb.2
  rw [h2] at h1
  simp only [polar] at h1
  rw [h1]
  norm_num at hw ⊢
  linarith

/-- The point of the unit semicircle in the column `x`. -/
theorem lower_unit {x : ℝ} (h : x ^ 2 < 1) : lower L0 R0 x 0 = x ∧ lower L0 R0 x 1 < 0 ∧
    lower L0 R0 x 0 ^ 2 + lower L0 R0 x 1 ^ 2 = 1 := by
  have e : lower L0 R0 x 1 = -√(1 - x ^ 2) := by simp [lower, mid_LR, rad_LR, l01]
  have e0 : lower L0 R0 x 0 = x := rfl
  have h1 : 0 < √(1 - x ^ 2) := Real.sqrt_pos.2 (by linarith)
  have h2 := Real.sq_sqrt (show 0 ≤ 1 - x ^ 2 by linarith)
  rw [e, e0]
  exact ⟨rfl, by linarith, by nlinarith⟩

/-- **Where the dive ends**: good, on the semicircle of half the radius, in the right half. -/
theorem dive_facts {S : Finset P} (ha : L0 ∈ S) (hb : R0 ∈ S) :
    RevisedTwo.Good S (gp 1 1) (dive 2 L0 R0 (gp 1 1) S (1 / 2)) ∧
      0 < dive 2 L0 R0 (gp 1 1) S (1 / 2) 0 ∧ dive 2 L0 R0 (gp 1 1) S (1 / 2) 0 < 1 / 2 ∧
      dive 2 L0 R0 (gp 1 1) S (1 / 2) 1 < 0 ∧
      dive 2 L0 R0 (gp 1 1) S (1 / 2) 0 ^ 2 + dive 2 L0 R0 (gp 1 1) S (1 / 2) 1 ^ 2 = 1 / 4 := by
  obtain ⟨c1, c2, -⟩ := gp_spec (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) (f := 1) le_rfl (by norm_num)
  have x0 := gp_pos (f := 1) le_rfl (by norm_num)
  have x1 := gp_strip
  have hG := dive_good (S := S) (m := 2) (by norm_num) ends_lt ha hb ((onCirc_LR _).2 c1) (by rw [l01]; exact c2)
    (r := 1 / 2) (by norm_num) (by norm_num) (by
      rw [mid_LR, rad_LR, sub_zero, abs_of_pos x0]; norm_num; linarith)
  have hG' : RevisedTwo.Good S (gp 1 1) (dive 2 L0 R0 (gp 1 1) S (1 / 2)) := by
    obtain ⟨⟨g1, g2, g3⟩, -⟩ := hG
    refine ⟨?_, fun q hq => g2 q (Finset.mem_insert_of_mem hq), fun q hq q' hq' =>
      g3 q (Finset.mem_insert_of_mem hq) q' (Finset.mem_insert_of_mem hq')⟩
    unfold RevisedTwo.Free at g1 ⊢
    rwa [Finset.insert_idem] at g1
  refine ⟨hG', ?_⟩
  obtain ⟨⟨w0, w1⟩, -⟩ := chooseTwo_unit (DiveOK 2 L0 R0 (gp 1 1) (insert (gp 1 1) S) (1 / 2))
  have hst : 0 < diveStep 2 L0 R0 (gp 1 1) (insert (gp 1 1) S) := by
    have ha' : L0 ∈ insert (gp 1 1) S := Finset.mem_insert_of_mem ha
    have k1 := horiz_pos (z := gp 1 1) ⟨L0, ha', by rw [l00]; linarith⟩
    have k2 := horiz_pos (z := mir L0 R0 (gp 1 1)) ⟨L0, ha', by
      have : mir L0 R0 (gp 1 1) 0 = -gp 1 1 0 := by simp [mir, mid_LR]
      rw [l00, this]; linarith⟩
    unfold diveStep
    rw [rad_LR]
    exact lt_min (div_pos (lt_min k1 k2) (by norm_num)) (by norm_num)
  have hst' : diveStep 2 L0 R0 (gp 1 1) (insert (gp 1 1) S) ≤ 1 / 16 := by
    refine (min_le_right _ _).trans ?_
    rw [rad_LR]; norm_num
  have haw : away L0 R0 (gp 1 1) = 1 := by unfold away; rw [mid_LR, ite_eq_right (not_lt.2 x0.le)]
  unfold dive diveAt
  rw [haw]
  set w := chooseTwo (DiveOK 2 L0 R0 (gp 1 1) (insert (gp 1 1) S) (1 / 2))
  set d := diveStep 2 L0 R0 (gp 1 1) (insert (gp 1 1) S)
  have d0 : 0 < w.1 * d := mul_pos w0 hst
  have d1 : w.1 * d < 1 / 16 := by nlinarith
  set x := gp 1 1 0 + 1 * w.1 * d with hx
  have hx0 : 0 < x := by rw [hx]; linarith
  have hx1 : x < 1 / 2 := by rw [hx]; linarith
  have e : lower (inL L0 R0 (1 / 2)) (inR L0 R0 (1 / 2)) x 1 = -√(1 / 4 - x ^ 2) := by
    have h1 : radius (inL L0 R0 (1 / 2)) (inR L0 R0 (1 / 2)) = 1 / 2 := by
      rw [radius_in (by rw [rad_LR]; norm_num), rad_LR]; norm_num
    show inL L0 R0 (1 / 2) 1 - √(radius (inL L0 R0 (1 / 2)) (inR L0 R0 (1 / 2)) ^ 2 -
      (x - midX (inL L0 R0 (1 / 2)) (inR L0 R0 (1 / 2))) ^ 2) = _
    rw [h1, mid_in, mid_LR, in_level, l01]; norm_num
  have e0 : lower (inL L0 R0 (1 / 2)) (inR L0 R0 (1 / 2)) x 0 = x := rfl
  have h0 : 0 < 1 / 4 - x ^ 2 := by nlinarith
  have h1 := Real.sqrt_pos.2 h0
  have h2 := Real.sq_sqrt h0.le
  rw [e, e0]
  exact ⟨hx0, hx1, by linarith, by nlinarith⟩

/-- **Where the shift of robot `3` ends.** -/
theorem slide_facts {S : Finset P} (ha : L0 ∈ S) (hb : R0 ∈ S) (hz : gp (-1) 1 ∉ S) :
    RevisedTwo.Good S (gp (-1) 1) (slide L0 R0 (gp (-1) 1) S) ∧ slide L0 R0 (gp (-1) 1) S 0 < 0 ∧
      slide L0 R0 (gp (-1) 1) S 1 < 0 ∧ gp (-1) 1 1 < slide L0 R0 (gp (-1) 1) S 1 ∧
      slide L0 R0 (gp (-1) 1) S 0 ^ 2 + slide L0 R0 (gp (-1) 1) S 1 ^ 2 = 1 := by
  obtain ⟨c1, c2, -⟩ := gp_spec (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) (f := 1) le_rfl (by norm_num)
  have x0 := gp_neg (f := 1) le_rfl (by norm_num)
  have hO := (onCirc_LR _).2 c1
  have hl : gp (-1) 1 1 < L0 1 := by rw [l01]; exact c2
  have x1 : -1 < gp (-1) 1 0 := by have := (circ_between ends_lt hO hl).1; rwa [l00] at this
  have hs := slideStep_pos ends_lt ha hz (by rw [l00]; exact x1) hl
  have hs' : slideStep L0 R0 (gp (-1) 1) S ≤ (1 + gp (-1) 1 0) / 3 := by
    have h1 := horiz_le (z := gp (-1) 1) ha (by rw [l00]; exact x1.ne)
    rw [l00, abs_of_neg (by linarith)] at h1
    exact (min_le_left _ _).trans (by linarith)
  refine ⟨slide_good ends_lt ha hb hz hO hl, ?_⟩
  have hup := (slide_up ends_lt ha hb hz hO hl).1
  obtain ⟨w, ⟨⟨w0, w1⟩, -⟩, e⟩ := aim_eq (S := S) (z := gp (-1) 1)
    fun w => lower L0 R0 (gp (-1) 1 0 + away L0 R0 (gp (-1) 1) * w.1 * slideStep L0 R0 (gp (-1) 1) S)
  have haw : away L0 R0 (gp (-1) 1) = -1 := by unfold away; rw [mid_LR, ite_eq_left x0]
  have e' : slide L0 R0 (gp (-1) 1) S = lower L0 R0 (gp (-1) 1 0 - w.1 * slideStep L0 R0 (gp (-1) 1) S) := by
    unfold slide; rw [e, haw]; congr 1; ring
  have d0 := mul_pos w0 hs
  have d1 : w.1 * slideStep L0 R0 (gp (-1) 1) S < slideStep L0 R0 (gp (-1) 1) S := by nlinarith
  obtain ⟨h1, h2, h3⟩ := lower_unit (x := gp (-1) 1 0 - w.1 * slideStep L0 R0 (gp (-1) 1) S) (by nlinarith)
  rw [← e'] at h1 h2 h3
  exact ⟨by rw [h1]; linarith, h2, hup, h3⟩

/-- **Where the lift of robot `2` ends**: over the level of the ends, in the right half. -/
theorem lift_facts {S : Finset P} (ha : L0 ∈ S) (hb : R0 ∈ S) (hu0 : 0 < u 0) (hu1 : u 0 < 1) (hl : u 1 < 0) :
    RevisedTwo.Good S u (lift L0 R0 u S) ∧ 0 < lift L0 R0 u S 0 ∧ lift L0 R0 u S 0 < 1 ∧ 0 < lift L0 R0 u S 1 := by
  have hne : L0 0 ≠ u 0 := by rw [l00]; linarith
  refine ⟨lift_good ⟨L0, ha, hne⟩ ends_lt (by rw [l01]; exact hl.le), ?_⟩
  obtain ⟨w, ⟨⟨w0, w1⟩, w2, w3⟩, e⟩ := aim_eq (S := S) (z := u)
    fun w => !₂[col3 u S w.1, L0 1 + w.2 * (room S (L0 1) (radius L0 R0) / 3)]
  have e' : lift L0 R0 u S = !₂[col3 u S w.1, L0 1 + w.2 * (room S (L0 1) (radius L0 R0) / 3)] := e
  have hr := room_pos (S := S) (y := L0 1) (r := radius L0 R0) (by rw [rad_LR]; norm_num)
  have hh := horiz_pos ⟨L0, ha, hne⟩
  have hc := (col3_between (z := u) ha hb (by rw [l00]; linarith) (by rw [r00]; exact hu1)
    (abs_lt.2 ⟨by linarith, w1⟩ : |w.1| < 1)).2
  rw [r00] at hc
  have h0 : lift L0 R0 u S 0 = col3 u S w.1 := by rw [e']; rfl
  have h1 : lift L0 R0 u S 1 = L0 1 + w.2 * (room S (L0 1) (radius L0 R0) / 3) := by rw [e']; rfl
  rw [h0, h1]
  rw [l01] at hr ⊢
  refine ⟨?_, hc, by positivity⟩
  unfold col3; positivity

/-- **Where robot `2` lands.** -/
theorem land_facts {S : Finset P} (ha : L0 ∈ S) (hb : R0 ∈ S) (hu0 : 0 < u 0) (hu1 : u 0 < 1)
    (hf : ¬ Flanked S u) : RevisedTwo.Good S u (shift L0 R0 u S) ∧ 0 < shift L0 R0 u S 0 ∧
      shift L0 R0 u S 1 < 0 ∧ shift L0 R0 u S 0 ^ 2 + shift L0 R0 u S 1 ^ 2 = 1 := by
  have h1 : L0 0 < u 0 := by rw [l00]; linarith
  have h2 : u 0 < R0 0 := by rw [r00]; exact hu1
  refine ⟨shift_good ha hb h1 h2 fun h => absurd h hf, ?_⟩
  obtain ⟨w, ⟨⟨w0, w1⟩, -⟩, e⟩ := aim_eq (S := S) (z := u) fun w => lower L0 R0 (col3 u S (away L0 R0 u * w.1))
  have haw : away L0 R0 u = 1 := by unfold away; rw [mid_LR, ite_eq_right (not_lt.2 hu0.le)]
  have e' : shift L0 R0 u S = lower L0 R0 (col3 u S w.1) := by unfold shift; rw [e, haw, one_mul]
  have hh := horiz_pos ⟨L0, ha, h1.ne⟩
  have hc := (col3_between (z := u) ha hb h1 h2 (abs_lt.2 ⟨by linarith, w1⟩ : |w.1| < 1)).2
  rw [r00] at hc
  have hc0 : 0 < col3 u S w.1 := by unfold col3; positivity
  obtain ⟨k1, k2, k3⟩ := lower_unit (x := col3 u S w.1) (by nlinarith)
  rw [e']
  exact ⟨by rw [k1]; exact hc0, k2, k3⟩

/-! ### The rule in the states of the cycle -/

theorem gv_all {p : Config 6} (hsee : ∀ i j, i ≠ j → SeesOpaque p i j) (i : Fin 6) :
    globalView lcol p i = allOthers p lcol i := by
  have h := InnerPoint.globalView_all (col := lcol) hsee i 1
  simpa only [InnerPoint.flip_one, Prod.mk.eta, Finset.image_id'] using h

/-- Robot `2` is inside, in the right half. -/
structure In (u : P) : Prop where
  x0 : 0 < u 0
  x1 : u 0 < 1 / 2
  y : u 1 < 0
  n : u 0 ^ 2 + u 1 ^ 2 = 1 / 4

theorem In.off (h : In u) (v : P) : ¬ OnC (unitOf (place u v) 0 1 2) := by
  show ¬ OnC (Program.unit L0 R0 u)
  rw [unit_LR]; unfold OnC; simp only; rw [h.n]; norm_num

/-- Robot `3` is on the semicircle, in the left half, not lower than slot `1`. -/
structure Lf (v : P) : Prop where
  x : v 0 < 0
  y : v 1 < 0
  n : v 0 ^ 2 + v 1 ^ 2 = 1

theorem gp_lf : Lf (gp (-1) 1) := by
  obtain ⟨c1, c2, -⟩ := gp_spec (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) (f := 1) le_rfl (by norm_num)
  exact ⟨gp_neg le_rfl (by norm_num), c2, c1⟩

theorem in_diam (hu : In u) (hv : Lf v) : Diam (place u v) 0 1 :=
  place_diam (by rw [hu.n]; norm_num) hu.y hv.n.le hv.y

/-- With robot `2` inside, robot `3` slides: it sees that robot `2` is on no semicircle of its colour. -/
theorem slides (hu : In u) (hp : Function.Injective (place u (gp (-1) 1))) :
    rule3 (place u (gp (-1) 1) 3) (allOthers (place u (gp (-1) 1)) lcol 3) =
      slide L0 R0 (gp (-1) 1) ((allOthers (place u (gp (-1) 1)) lcol 3).image Prod.fst) := by
  have H := in_diam hu gp_lf
  have hC : OnCirc (place u (gp (-1) 1) 0) (place u (gp (-1) 1) 1) (place u (gp (-1) 1) 3) :=
    (onCirc_LR _).2 gp_lf.n
  have hoff : ¬ OnCirc (place u (gp (-1) 1) 0) (place u (gp (-1) 1) 1) (place u (gp (-1) 1) 2) := fun h =>
    hu.off (gp (-1) 1) ((unit_onC ends_lt).2 h)
  rw [circle_all H (by decide) (by decide) hC]
  have hL : ¬ LegalAt (place u (gp (-1) 1) 0) (place u (gp (-1) 1) 1) (place u (gp (-1) 1) 3)
      (allOthers (place u (gp (-1) 1)) lcol 3) := by
    intro h
    unfold LegalAt at h
    rw [viewAt_all, chart_rv (by norm_num) H hp] at h
    have U := pl_world (m := 2) (col := lcol) (by norm_num) H hp lcol_twice
    have hin : ∃ x ∈ body (0 : Fin 6) 1, ¬ OnC (pl 2 (place u (gp (-1) 1)) 0 1 x) :=
      ⟨2, mem_b.2 (by decide), fun h => hu.off (gp (-1) 1) ((bend_onC (by norm_num)
        ((unit_neg H.left).2 (H.below 2 (by decide) (by decide)).1)).1 h)⟩
    have hG := (legit_good (R := rv (pl 2 (place u (gp (-1) 1)) 0 1) lcol 1 3) U
      (InnerPoint.viewIn_n U (Or.inl rfl) 3) (world_k U 1 3) (Or.inl rfl) (mem_b.2 (by decide)) hin h).2 2
      (mem_b.2 (by decide)) (by decide)
    rcases hG with ⟨h1, -⟩ | ⟨-, h1, -⟩
    · exact hu.off (gp (-1) 1) ((bend_onC (by norm_num)
        ((unit_neg H.left).2 (H.below 2 (by decide) (by decide)).1)).1 h1)
    · rw [world_k U] at h1
      have h2 : Codes.number lcol (lcol 0) (lcol 2) = (Finset.univ.image lcol).card := number_top (col := lcol) 0
      rw [h2] at h1; exact lt_irrefl _ h1
  unfold circleRule3
  rw [ite_eq_right, ite_eq_left (Or.inr ?_)]
  · rfl
  · show ∃ q : ℚ, (Program.unit L0 R0 (gp (-1) 1)).2 = _
    rw [unit_LR]; exact gp_rat (Or.inr rfl) le_rfl (by norm_num)
  · rintro ⟨-, h | h⟩
    · exact h (place u (gp (-1) 1) 2) ⟨mem_S 2 (by decide), hp.ne (by decide), hp.ne (by decide),
        (H.below 2 (by decide) (by decide)).1, hoff⟩
    · exact hL h.2

/-- With robot `3` off the grid, robot `2` goes over the diameter. -/
theorem lifts (hu : In u) (hv : Lf v) (hr : ¬ RatPt L0 R0 v) :
    rule3 (place u v 2) (allOthers (place u v) lcol 2) =
      lift L0 R0 u ((allOthers (place u v) lcol 2).image Prod.fst) := by
  have H := in_diam hu hv
  have hoff : ¬ OnCirc L0 R0 u := fun h => hu.off v ((unit_onC ends_lt).2 h)
  rw [mid_all H (by decide) (by decide)]
  show midRule3 L0 R0 u (allOthers (place u v) lcol 2) ((allOthers (place u v) lcol 2).image Prod.fst) = _
  unfold midRule3
  rw [ite_eq_right (not_not.2 ⟨l01.trans r01.symm, ends_lt⟩), ite_eq_right (by rw [l01]; exact hu.y.ne),
    ite_eq_right (by rw [l01]; exact not_lt.2 hu.y.le), ite_eq_right hoff]
  unfold looseRule3
  rw [ite_eq_right, ite_eq_right]
  · rintro ⟨q, hq, h1, h2, -⟩
    obtain ⟨j, hj, rfl⟩ := mem_pos.1 hq
    have g3 := gp_neg (f := 3) (by norm_num) (by norm_num)
    have g8 := gp_neg (f := 8) (by norm_num) (by norm_num)
    have h0 := hu.x0
    rcases six j with rfl | rfl | rfl | rfl | rfl | rfl
    · have : L0 0 = u 0 := h1
      rw [l00] at this; linarith
    · have : R0 0 = u 0 := h1
      rw [r00] at this; linarith [hu.x1]
    · exact hj rfl
    · have : v 0 = u 0 := h1
      linarith [hv.x]
    · have : gp (-1) 3 0 = u 0 := h1
      linarith
    · have : gp (-1) 8 0 = u 0 := h1
      linarith
  · rintro ⟨-, -, -, h⟩
    have h' : LegalAt (place u v 0) (place u v 1) (place u v 2) (allOthers (place u v) lcol 2) := h
    unfold LegalAt at h'
    rw [viewAt_all] at h'
    obtain ⟨q, hq⟩ := legit_rat (by norm_num) h' (hu.off v)
      ((unit_neg H.left).2 (H.below 2 (by decide) (by decide)).1) (z := unitOf (place u v) 0 1 3) (c := lcol 3)
      (Finset.mem_image.2 ⟨3, by simp, rfl⟩)
      (by show OnC (Program.unit L0 R0 v); rw [unit_LR]; exact hv.n)
      (by show (Program.unit L0 R0 v).2 < 0; rw [unit_LR]; exact hv.y)
    have hq' : (Program.unit L0 R0 v).2 = _ := hq
    rw [unit_LR] at hq'
    exact hr (rat_of hv.n hv.y hq')

/-- Robot `2` over the diameter, in the right half. -/
structure Up (u : P) : Prop where
  x0 : 0 < u 0
  x1 : u 0 < 1
  y : 0 < u 1

theorem up_low (hv : Lf v) {j : Fin 6} (hj : j ≠ 2) : place u v j 1 ≤ 0 ∧ (j ≠ 0 → j ≠ 1 → place u v j 1 < 0) ∧
    OnCirc L0 R0 (place u v j) := by
  have g3 := gp_spec (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) (f := 3) (by norm_num) (by norm_num)
  have g8 := gp_spec (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) (f := 8) (by norm_num) (by norm_num)
  rw [onCirc_LR]
  rcases six j with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨l01.le, fun h => absurd rfl h, ?_⟩
    show L0 0 ^ 2 + L0 1 ^ 2 = 1; rw [l00, l01]; norm_num
  · refine ⟨r01.le, fun _ h => absurd rfl h, ?_⟩
    show R0 0 ^ 2 + R0 1 ^ 2 = 1; rw [r00, r01]; norm_num
  · exact absurd rfl hj
  · exact ⟨hv.y.le, fun _ _ => hv.y, hv.n⟩
  · exact ⟨g3.2.1.le, fun _ _ => g3.2.1, g3.1⟩
  · exact ⟨g8.2.1.le, fun _ _ => g8.2.1, g8.1⟩

theorem place_between (hu0 : -1 < u 0) (hu1 : u 0 < 1) (hv : Lf v) {j : Fin 6} (h0 : j ≠ 0) (h1 : j ≠ 1) :
    -1 < place u v j 0 ∧ place u v j 0 < 1 := by
  by_cases h2 : j = 2
  · subst h2; exact ⟨hu0, hu1⟩
  obtain ⟨-, h3, h4⟩ := up_low (u := u) hv h2
  have := circ_between ends_lt h4 (by rw [l01]; exact h3 h0 h1)
  rwa [l00, r00] at this

theorem lands (hu : Up u) (hv : Lf v) (hp : Function.Injective (place u v))
    (hsee : ∀ i j, i ≠ j → SeesOpaque (place u v) i j) :
    ¬ Flanked ((allOthers (place u v) lcol 2).image Prod.fst) u ∧
    rule3 (place u v 2) (allOthers (place u v) lcol 2) =
      shift L0 R0 u ((allOthers (place u v) lcol 2).image Prod.fst) := by
  have hbt := fun j => place_between (u := u) (v := v) (by linarith [hu.x0]) hu.x1 hv (j := j)
  have hB : Base (place u v) 0 1 := by
    refine ⟨l01.trans r01.symm, fun r hr => ?_, fun r hr => ?_, fun r h0 h1 => ?_, by decide⟩
    · show L0 0 < _
      by_cases h1 : r = 1
      · subst h1; exact ends_lt
      · rw [l00]; exact (hbt r hr h1).1
    · show _ < R0 0
      by_cases h0 : r = 0
      · subst h0; exact ends_lt
      · rw [r00]; exact (hbt r h0 hr).2
    · show _ ≠ L0 1
      rw [l01]
      by_cases h2 : r = 2
      · subst h2; exact hu.y.ne'
      · exact ((up_low hv h2).2.1 h0 h1).ne
  have hf : ¬ Flanked ((allOthers (place u v) lcol 2).image Prod.fst) u := by
    rintro ⟨⟨q, hq, h1, -⟩, -⟩
    obtain ⟨j, hj, rfl⟩ := mem_pos.1 hq
    have := (up_low (u := u) hv hj).1
    linarith [hu.y]
  refine ⟨hf, ?_⟩
  have h := mid_sees (col := lcol) (i := 2) hB hp (by decide) (by decide) (hsee 2 0 (by decide)) (hsee 2 1 (by decide))
  rw [gv_all hsee] at h
  rw [h]
  show midRule3 L0 R0 u (allOthers (place u v) lcol 2) ((allOthers (place u v) lcol 2).image Prod.fst) = _
  unfold midRule3
  rw [ite_eq_right (not_not.2 ⟨l01.trans r01.symm, ends_lt⟩), ite_eq_right (by rw [l01]; exact hu.y.ne'),
    ite_eq_left (by rw [l01]; exact hu.y)]
  unfold aboveRule
  rw [ite_eq_right, ite_eq_right]
  · rintro (⟨q, hq, h1, -⟩ | h)
    · obtain ⟨j, hj, rfl⟩ := mem_pos.1 hq
      have hj0 := hu.x0
      have g3 := gp_neg (f := 3) (by norm_num) (by norm_num)
      have g8 := gp_neg (f := 8) (by norm_num) (by norm_num)
      rcases six j with rfl | rfl | rfl | rfl | rfl | rfl
      · have : L0 0 = u 0 := h1
        rw [l00] at this; linarith
      · have : R0 0 = u 0 := h1
        rw [r00] at this; linarith [hu.x1]
      · exact hj rfl
      · have : v 0 = u 0 := h1
        linarith [hv.x]
      · have : gp (-1) 3 0 = u 0 := h1
        linarith
      · have : gp (-1) 8 0 = u 0 := h1
        linarith
    · exact hf h
  · rintro (⟨q, hq, -, -, -, h1⟩ | ⟨q, ⟨hq, h1, h2, h3⟩, -⟩)
    · obtain ⟨j, hj, rfl⟩ := mem_pos.1 hq
      exact h1 (up_low hv hj).2.2
    · obtain ⟨j, hj, rfl⟩ := mem_pos.1 hq
      have := (up_low (u := u) hv hj).2.1 (fun e => h1 (by rw [e]; rfl)) (fun e => h2 (by rw [e]; rfl))
      rw [l01] at h3; linarith

/-! ### Round 5: back to the grid -/

section Pack

variable (A : Arcs u v) (hu : 0 < u 0) (hv : v 0 < 0) (hur : ¬ RatPt L0 R0 u) (hvr : ¬ RatPt L0 R0 v)
  (hh : gp (-1) 1 1 < v 1)
include A hu hv hur hvr hh

omit A hu hv hur hvr hh in
theorem wp_fix {i : Fin 6} (hi : i = 4 ∨ i = 5) : wp u v i = R62.grid (-1) (ix 1 i) := by
  have hb : i ∈ body (0 : Fin 6) 1 := mem_b.2 (by tauto)
  have h := wp_grid (Or.inl rfl : (1 : ℕ) = 1 ∨ (1 : ℕ) = 13) hb
  rcases hi with rfl | rfl <;> exact h

omit hur hvr hh in
theorem wp_sides : side (wp u v 2) = 1 ∧ side (wp u v 3) = -1 ∧ side (wp u v 4) = -1 ∧ side (wp u v 5) = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [wp_eq]; exact (cp_side A.cu A.lu).trans (side_pos.2 hu)
  · rw [wp_eq]; exact (cp_side A.cv A.lv).trans (side_neg.2 hv)
  · rw [wp_fix (by decide)]; exact side_grid (Or.inr rfl) (by rw [numI r62_n]; decide)
  · rw [wp_fix (by decide)]; exact side_grid (Or.inr rfl) (by rw [numI r62_n]; decide)

omit hu hv hur hvr in
theorem wp_high : (R62.grid 1 1).2 < (wp u v 3).2 := by
  obtain ⟨c1, c2, c3⟩ := gp_spec (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) (f := 1) le_rfl (by norm_num)
  have h := bend_lt (D := R62) (z := (v 0, v 1)) (z' := (gp (-1) 1 0, gp (-1) 1 1)) (by norm_num) A.cv A.lv c1 c2 hh
  have e : ∀ q : P, bend (unwarp R62) (q 0, q 1) = cp R62 L0 R0 q := fun q => by unfold cp; rw [unit_LR]
  rw [e, e, c3, grid_snd] at h
  rw [grid_snd]; exact h

omit hu hv hur in
/-- Nobody has the grid, and nobody is on a heir place: everybody that is active packs. -/
theorem packs (hur : ¬ RatPt L0 R0 u) {i : Fin 6} (hi : i ∈ body (0 : Fin 6) 1) (g : Prop)
    (hp : (rv (wp u v) lcol 1 i).pack = .stay → i = 5) :
    act3 (rv (wp u v) lcol 1 i) g = (rv (wp u v) lcol 1 i).pack := by
  have hn := (rv6_n A i).trans r62_n.symm
  have hT : ∀ q : P, ¬ RatPt L0 R0 q → ¬ Target (cp R62 L0 R0 q) := fun q h h' => h (rat_of_target (by norm_num) h')
  have hH : ¬ HeirIn (rv (wp u v) lcol 1 i) := by
    have key : ∀ j ∈ body (0 : Fin 6) 1, ∀ s : ℝ, (s = 1 ∨ s = -1) →
        wp u v j ≠ heirPt (rv (wp u v) lcol 1 i) s := by
      intro j hj s hs h
      rcases mem_b.1 hj with rfl | rfl | hj'
      · exact hT u hur (by rw [← show wp u v 2 = cp R62 L0 R0 u from rfl, h]; exact target_heir (by norm_num) hs)
      · exact hT v hvr (by rw [← show wp u v 3 = cp R62 L0 R0 v from rfl, h]; exact target_heir (by norm_num) hs)
      · have h2 := heir_idx (E := rv (wp u v) lcol 1 i) (by norm_num) ((congrArg Prod.snd h).trans
          (by rw [heir_snd, heir_snd]))
        rw [idx_num hn, wp_fix hj'] at h2
        have h3 := ix_range (Or.inl rfl : (1 : ℕ) = 1 ∨ (1 : ℕ) = 13) hj
        rw [idx_grid _ h3.2.1 (by rw [numI r62_n]; exact h3.2.2.1)] at h2
        omega
    rintro ⟨s, hs, h | ⟨o, ho, h⟩⟩
    · exact key i hi s hs ((refl_one _).symm.trans h)
    · obtain ⟨j, -, h0, h1, rfl⟩ := (rv_others A.semi (Or.inl rfl)).1 ho
      exact key j (mem_body.2 ⟨h0, h1⟩) s hs ((refl_one _).symm.trans h)
  have hG : ¬ (rv (wp u v) lcol 1 i).GridOK := by
    intro h
    have H := rv_reads (s := 1) A.semi (Or.inl ⟨rfl, rfl, rfl⟩) hi
    have h3 := (H.gridOK.1 h).2 3 (mem_b.2 (by decide))
    simp only [refl_one] at h3
    rw [arc_num hn, idx_num hn] at h3
    rcases h3 with ⟨-, h3⟩ | h3
    · have h4 := grid_lt (D := R62) (by norm_num) 1 1 (r := 1) (r' := 23) (by norm_num)
        (by rw [numI r62_n]; norm_num)
      have h5 := wp_high A hh
      rw [numI r62_n] at h3
      rw [grid_snd (E := R62) 1 23] at h4
      norm_num at h3 h4
      linarith
    · obtain ⟨h4, h5⟩ := idx_spec h3
      obtain ⟨e, he, h6⟩ := eq_polar (A.semi.onC 3) h5
      refine hT v hvr ?_
      rw [← show wp u v 3 = cp R62 L0 R0 v from rfl, h6]
      exact target_grid (E := R62) (by norm_num) he h3 h4.le
  unfold act3
  rw [ite_eq_right (by rw [rv6_k A i]; norm_num), ite_eq_right hH, ite_eq_left hG, ite_eq_right]
  rintro ⟨h1, h2, -⟩
  have e := hp h1
  subst e
  have h3 := idx_of_arc h2
  have h4 : (rv (wp u v) lcol 1 5).me = wp u v 5 := refl_one _
  rw [h4, idx_num hn, wp_fix (by decide), idx_grid _ (by decide) (by rw [numI r62_n]; decide)] at h3
  exact absurd h3 (by decide)

omit hu hv hur hvr hh in
/-- A pack that goes to a grid point ends at the place `gp`. -/
theorem pack_go {i : Fin 6} {e : ℝ} (he : e = 1 ∨ e = -1) {f : ℕ} (h1 : 1 ≤ f) (h2 : f ≤ 24) (S : Finset P) (z : P) :
    perform3 (Revised.viewIn (place u v) 0 1 lcol i) L0 R0 z S (.go (refl 1 (R62.grid e f))) = gp e f := by
  have hn : (Revised.viewIn (place u v) 0 1 lcol i).n = R62.n := (vin_n A.diam A.inj i).trans r62_n.symm
  obtain ⟨-, -, -, h⟩ := go_spec (D := Revised.viewIn (place u v) 0 1 lcol i) (z := z) (by norm_num) S ends_lt
    (target_grid (E := R62) (by norm_num) he h1 (by rw [numI r62_n]; exact h2))
  rw [refl_one]
  exact eq_gp he h1 h2 ((cp_num hn.symm _ _ _).trans h)

/-- **Robot `5` waits** for robot `4`, and the robots `2` and `3` go to the slots `1`. -/
theorem packed : rule3 (place u v 2) (allOthers (place u v) lcol 2) = gp 1 1 ∧
    rule3 (place u v 3) (allOthers (place u v) lcol 3) = gp (-1) 1 ∧
    rule3 (place u v 5) (allOthers (place u v) lcol 5) = place u v 5 := by
  obtain ⟨s2, s3, s4, s5⟩ := wp_sides A hu hv
  have hhi := wp_high A hh
  have h4 : (wp u v 4).2 = (R62.grid 1 3).2 := by
    rw [wp_fix (by decide), grid_snd, grid_snd]; rfl
  have h5 : (wp u v 5).2 = (R62.grid 1 8).2 := by
    rw [wp_fix (by decide), grid_snd, grid_snd]; rfl
  have g13 := grid_lt (D := R62) (by norm_num) 1 1 (r := 1) (r' := 3) (by norm_num) (by rw [numI r62_n]; norm_num)
  have g38 := grid_lt (D := R62) (by norm_num) 1 1 (r := 3) (r' := 8) (by norm_num) (by rw [numI r62_n]; norm_num)
  have hR : R62.n = 6 := r62_n
  refine ⟨?_, ?_, ?_⟩
  · have hb : (2 : Fin 6) ∈ body (0 : Fin 6) 1 := mem_b.2 (by decide)
    obtain ⟨g, -, h⟩ := A.rule hb
    obtain ⟨e, he, hs, hP⟩ := pack_rv (R := R62) A.semi (Or.inl rfl) hR (i := 2) (by decide) (by decide)
    have e1 : e = 1 := by
      rw [s2] at hs; rcases hs with h | h
      · exact h.symm
      · norm_num at h
    subst e1
    have hB : ¬ Blk (body (0 : Fin 6) 1) (fun j => side (wp u v j)) (fun j => (wp u v j).2)
        (fun r => (R62.grid 1 r).2) 1 2 := by
      rintro ⟨j, hj, hne, h1, -⟩
      simp only at h1
      rcases mem_b.1 hj with rfl | rfl | rfl | rfl
      · exact hne rfl
      · rw [s3] at h1; norm_num at h1
      · rw [s4] at h1; norm_num at h1
      · rw [s5] at h1; norm_num at h1
    have hk : Rk (body (0 : Fin 6) 1) (fun j => side (wp u v j)) (fun j => (wp u v j).2) 1 2 = 1 := by
      unfold Rk
      rw [Nat.add_eq_right, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro j hj ⟨h1, h2⟩
      simp only at h1 h2
      rcases mem_b.1 hj with rfl | rfl | rfl | rfl
      · exact lt_irrefl _ h2
      · rw [s3] at h1; norm_num at h1
      · rw [s4] at h1; norm_num at h1
      · rw [s5] at h1; norm_num at h1
    rcases hP with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact absurd h1 hB
    rw [hk] at h1
    rw [h, packs A hvr hh hur hb g (fun h' => by rw [h1] at h'; cases h'), h1]
    exact pack_go A (Or.inl rfl) le_rfl (by norm_num) _ _
  · have hb : (3 : Fin 6) ∈ body (0 : Fin 6) 1 := mem_b.2 (by decide)
    obtain ⟨g, -, h⟩ := A.rule hb
    obtain ⟨e, he, hs, hP⟩ := pack_rv (R := R62) A.semi (Or.inl rfl) hR (i := 3) (by decide) (by decide)
    have e1 : e = -1 := by
      rw [s3] at hs; rcases hs with h | h
      · exact h.symm
      · norm_num at h
    subst e1
    have hk : Rk (body (0 : Fin 6) 1) (fun j => side (wp u v j)) (fun j => (wp u v j).2) (-1) 3 = 1 := by
      unfold Rk
      rw [Nat.add_eq_right, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro j hj ⟨h1, h2⟩
      simp only at h1 h2
      rcases mem_b.1 hj with rfl | rfl | rfl | rfl
      · rw [s2] at h1; norm_num at h1
      · exact lt_irrefl _ h2
      · linarith
      · linarith
    have hB : ¬ Blk (body (0 : Fin 6) 1) (fun j => side (wp u v j)) (fun j => (wp u v j).2)
        (fun r => (R62.grid 1 r).2) (-1) 3 := by
      rintro ⟨j, hj, hne, h1, h2, -⟩
      rw [hk] at h2
      simp only at h1 h2
      rcases mem_b.1 hj with rfl | rfl | rfl | rfl
      · rw [s2] at h1; norm_num at h1
      · exact hne rfl
      · rcases min_le_iff.1 h2 with h3 | h3 <;> linarith
      · rcases min_le_iff.1 h2 with h3 | h3 <;> linarith
    rcases hP with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact absurd h1 hB
    rw [hk] at h1
    rw [h, packs A hvr hh hur hb g (fun h' => by rw [h1] at h'; cases h'), h1]
    exact pack_go A (Or.inr rfl) le_rfl (by norm_num) _ _
  · have hb : (5 : Fin 6) ∈ body (0 : Fin 6) 1 := mem_b.2 (by decide)
    obtain ⟨g, -, h⟩ := A.rule hb
    obtain ⟨e, he, hs, hP⟩ := pack_rv (R := R62) A.semi (Or.inl rfl) hR (i := 5) (by decide) (by decide)
    have e1 : e = -1 := by
      rw [s5] at hs; rcases hs with h | h
      · exact h.symm
      · norm_num at h
    subst e1
    have hk : Rk (body (0 : Fin 6) 1) (fun j => side (wp u v j)) (fun j => (wp u v j).2) (-1) 5 ≤ 3 := by
      unfold Rk
      have : ((body (0 : Fin 6) 1).filter fun j => side (wp u v j) = -1 ∧ (wp u v 5).2 < (wp u v j).2) ⊆ {3, 4} := by
        intro j hj
        obtain ⟨hj, h1, h2⟩ := Finset.mem_filter.1 hj
        rcases mem_b.1 hj with rfl | rfl | rfl | rfl
        · rw [s2] at h1; norm_num at h1
        · decide
        · decide
        · exact absurd h2 (lt_irrefl _)
      exact Nat.succ_le_succ ((Finset.card_le_card this).trans Finset.card_le_two)
    have hB : Blk (body (0 : Fin 6) 1) (fun j => side (wp u v j)) (fun j => (wp u v j).2)
        (fun r => (R62.grid 1 r).2) (-1) 5 := by
      refine ⟨4, mem_b.2 (by decide), by decide, Or.inl s4, (min_le_right _ _).trans ?_, le_max_of_le_left ?_⟩
      · simp only; linarith
      · simp only
        rw [h4]
        rcases hk.lt_or_eq with h' | h'
        · exact (grid_lt (by norm_num) 1 1 h' (by rw [numI r62_n]; norm_num)).le
        · rw [h']
    rcases hP with ⟨-, h1⟩ | ⟨h1, -⟩
    · rw [h, packs A hvr hh hur hb g (fun _ => rfl), h1]; rfl
    · exact absurd hB h1

end Pack

/-! ### The cycle, and `Last3` fails in it -/

theorem not_diam {p : Config 6} (h2 : 0 < p 2 1) (h : ∀ j, j ≠ 2 → p j 1 ≤ 0)
    (a b : Fin 6) : ¬ Diam p a b := by
  intro H
  by_cases ha : a = 2
  · subst ha
    have hb : b ≠ 2 := fun e => by have := H.left; rw [e] at this; exact lt_irrefl _ this
    have := h b hb; linarith [H.level]
  by_cases hb : b = 2
  · subst hb
    have := h a ha; linarith [H.level]
  · have := (H.below 2 (Ne.symm ha) (Ne.symm hb)).1
    linarith [h a ha]

/-- **No robot takes the state for the end phase if robot `2` is inside, or on the semicircle and not in sector `2`**:
robot `3` sees it. -/
theorem not_last (hu : u 0 ^ 2 + u 1 ^ 2 ≤ 1) (hu1 : u 1 < 0) (hv : Lf v) (hp : Function.Injective (place u v))
    (hsee : ∀ i j, i ≠ j → SeesOpaque (place u v) i j)
    (hs : OnC (wp u v 2) → R62.sect (R62.idx (wp u v 2)) ≠ 2) : ¬ Last3 lcol (place u v) := by
  rintro ⟨a, b, H', -, h⟩
  have H : Diam (place u v) 0 1 := place_diam hu hu1 hv.n.le hv.y
  obtain ⟨rfl, rfl⟩ := diam_unique H H'
  obtain ⟨hL, -, hA⟩ := h 3 (by decide) (by decide)
  have e : chartOf lcol (place u v) 3 = rv (wp u v) lcol 1 3 := by
    unfold chartOf
    rw [StageInside.viewOf_all H hsee (by decide) (by decide)]
    exact chart_rv (by norm_num) H hp 3
  rw [e] at hL hA
  have U : InnerPoint.UnitWorld (wp u v) lcol 0 1 := pl_world (by norm_num) H hp lcol_twice
  have hn : (rv (wp u v) lcol 1 3).n = R62.n :=
    (show (rv (wp u v) lcol 1 3).n = 6 from InnerPoint.viewIn_n U (Or.inl rfl) 3).trans r62_n.symm
  have hr : (rv (wp u v) lcol 1 3).rank (lcol 2) = (rv (wp u v) lcol 1 3).k :=
    (Codes.rank_eq U rfl (Or.inl rfl) (by decide) (by decide) _).trans
      ((number_top (col := lcol) 0).trans (world_k U 1 3).symm)
  have hk : (rv (wp u v) lcol 1 3).k = 2 := (world_k U 1 3).trans lcol_card
  have ho : (wp u v 2, lcol 2) ∈ (rv (wp u v) lcol 1 3).others :=
    (w_others U (Or.inl rfl)).2 ⟨2, mem_b.2 (by decide), by decide, by rw [refl_one]⟩
  have hR : (wp u v 2, lcol 2) ∈ (rv (wp u v) lcol 1 3).rest := Finset.mem_filter.2 ⟨ho, fun h => by
    have : (wp u v 2, lcol 2) ∈ (rv (wp u v) lcol 1 3).arcs := Finset.mem_filter.2 ⟨ho, h⟩
    rw [hA] at this; exact Finset.notMem_empty _ this⟩
  by_cases hC : OnC (wp u v 2)
  · have h2 := (hL.1.2.2.1 _ (Finset.mem_filter.2 ⟨hR, hC⟩)).2
    simp only at h2
    rw [hr, hk, idx_num hn, sect_num hn] at h2
    exact hs hC h2
  · have h2 := (hL.1.2.2.2 _ (Finset.mem_filter.2 ⟨hR, hC⟩)).1
    simp only at h2
    rw [hr] at h2; exact lt_irrefl _ h2

/-- The active robots of the five rounds. -/
def acts : ℕ → Set (Fin 6)
  | 0 => {i | i ≠ 5}
  | 1 => {3}
  | 2 => {2}
  | 3 => {2}
  | _ => {i | i = 2 ∨ i = 3 ∨ i = 5}

/-- Two configurations of the cycle agree at every robot that keeps its place. -/
theorem place_two (u u' v : P) {j : Fin 6} (hj : j ≠ 2) : place u' v j = place u v j := by
  rcases six j with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hj | rfl
theorem place_three (u v v' : P) {j : Fin 6} (hj : j ≠ 3) : place u v' j = place u v j := by
  rcases six j with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hj | rfl

/-- A round in which robot `2` alone is active. -/
theorem move_two {u' : P} (hsee : ∀ i j, i ≠ j → SeesOpaque (place u v) i j)
    (h : rule3 (place u v 2) (allOthers (place u v) lcol 2) = u') :
    revStep3 6 2 lcol {2} (fun _ => 1) (place u v) = place u' v :=
  step_eq hsee (fun i hi => by have e : i = 2 := hi; rw [e]; exact h) fun _ hi => (place_two u u' v hi).symm

/-- A round in which robot `3` alone is active. -/
theorem move_three {v' : P} (hsee : ∀ i j, i ≠ j → SeesOpaque (place u v) i j)
    (h : rule3 (place u v 3) (allOthers (place u v) lcol 3) = v') :
    revStep3 6 2 lcol {3} (fun _ => 1) (place u v) = place u v' :=
  step_eq hsee (fun i hi => by have e : i = 3 := hi; rw [e]; exact h) fun _ hi => (place_three u v v' hi).symm

/-- **Round 1**: robot `2` dives, the others stay. -/
theorem round1 : ∃ u, In u ∧ (∀ i j, i ≠ j → SeesOpaque (place u (gp (-1) 1)) i j) ∧
    revStep3 6 2 lcol (acts 0) (fun _ => 1) (base 1) = place u (gp (-1) 1) := by
  have hf : (1 : ℕ) = 1 ∨ (1 : ℕ) = 13 := Or.inl rfl
  have A0 := base_arcs hf
  obtain ⟨gd, d0, d1, d2, d3⟩ := dive_facts (S := (allOthers (base 1) lcol 2).image Prod.fst)
    (mem_S 0 (by decide)) (mem_S 1 (by decide))
  have h2 := base_dives
  generalize dive 2 L0 R0 (gp 1 1) ((allOthers (base 1) lcol 2).image Prod.fst) (1 / 2) = u at *
  refine ⟨u, ⟨d0, d1, d2, d3⟩, sees_move (i := 2) (col := lcol) A0.sees (base_inj hf)
    (fun j hj => place_two (gp 1 1) u (gp (-1) 1) hj) gd, ?_⟩
  refine step_eq A0.sees (fun i hi => ?_) fun i hi => ?_
  · by_cases h : i = 2
    · rw [h]; exact h2
    refine Eq.trans ?_ (place_two (gp 1 1) u (gp (-1) 1) h).symm
    rcases (show i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 4 by
      have h5 : i ≠ 5 := hi
      clear hi; revert h h5; revert i; decide) with h | h | h | h
    · exact base_ends hf (Or.inl h)
    · exact base_ends hf (Or.inr h)
    · exact base_waits (Or.inl h)
    · exact base_waits (Or.inr h)
  · have h : i = 5 := not_not.1 hi
    exact (place_two (gp 1 1) u (gp (-1) 1) (by rw [h]; decide)).symm

/-- **Round 2**: robot `3` slides off its slot. -/
theorem round2 (hu : In u) (hp : Function.Injective (place u (gp (-1) 1)))
    (hsee : ∀ i j, i ≠ j → SeesOpaque (place u (gp (-1) 1)) i j) : ∃ v, Lf v ∧ gp (-1) 1 1 < v 1 ∧
    ¬ RatPt L0 R0 v ∧ (∀ i j, i ≠ j → SeesOpaque (place u v) i j) ∧
    revStep3 6 2 lcol (acts 1) (fun _ => 1) (place u (gp (-1) 1)) = place u v := by
  have ha := mem_S (p := place u (gp (-1) 1)) (i := 3) 0 (by decide)
  have hb := mem_S (p := place u (gp (-1) 1)) (i := 3) 1 (by decide)
  obtain ⟨g, f0, f1, f2, f3⟩ := slide_facts ha hb (own_all hp 3)
  have h := slides hu hp
  have hr := good_not_rat ha hb g
  generalize slide L0 R0 (gp (-1) 1) ((allOthers (place u (gp (-1) 1)) lcol 3).image Prod.fst) = v at *
  exact ⟨v, ⟨f0, f1, f3⟩, f2, hr, sees_move (i := 3) (col := lcol) hsee hp
    (fun j hj => place_three u (gp (-1) 1) v hj) g, move_three hsee h⟩

/-- **Round 3**: robot `2` goes over the diameter. -/
theorem round3 (hu : In u) (hv : Lf v) (hr : ¬ RatPt L0 R0 v) (hp : Function.Injective (place u v))
    (hsee : ∀ i j, i ≠ j → SeesOpaque (place u v) i j) : ∃ u', Up u' ∧
    (∀ i j, i ≠ j → SeesOpaque (place u' v) i j) ∧
    revStep3 6 2 lcol (acts 2) (fun _ => 1) (place u v) = place u' v := by
  obtain ⟨g, l0, l1, l2⟩ := lift_facts (S := (allOthers (place u v) lcol 2).image Prod.fst)
    (mem_S (p := place u v) 0 (by decide)) (mem_S (p := place u v) 1 (by decide)) hu.x0 (by linarith [hu.x1]) hu.y
  have h := lifts hu hv hr
  generalize lift L0 R0 u ((allOthers (place u v) lcol 2).image Prod.fst) = u' at *
  exact ⟨u', ⟨l0, l1, l2⟩, sees_move (i := 2) (col := lcol) hsee hp (fun j hj => place_two u u' v hj) g,
    move_two hsee h⟩

/-- **Round 4**: robot `2` lands, at no rational place. -/
theorem round4 (hu : Up u) (hv : Lf v) (hp : Function.Injective (place u v))
    (hsee : ∀ i j, i ≠ j → SeesOpaque (place u v) i j) : ∃ u', 0 < u' 0 ∧ u' 1 < 0 ∧ u' 0 ^ 2 + u' 1 ^ 2 = 1 ∧
    ¬ RatPt L0 R0 u' ∧ revStep3 6 2 lcol (acts 3) (fun _ => 1) (place u v) = place u' v := by
  have ha := mem_S (p := place u v) (i := 2) 0 (by decide)
  have hb := mem_S (p := place u v) (i := 2) 1 (by decide)
  obtain ⟨nf, h⟩ := lands hu hv hp hsee
  obtain ⟨g, n0, n1, n2⟩ := land_facts ha hb hu.x0 hu.x1 nf
  have hr := good_not_rat ha hb g
  generalize shift L0 R0 u ((allOthers (place u v) lcol 2).image Prod.fst) = u' at *
  exact ⟨u', n0, n1, n2, hr, move_two hsee h⟩

/-- **Round 5**: the robots `2` and `3` pack, robot `5` stays. -/
theorem round5 (A : Arcs u v) (hu : 0 < u 0) (hv : v 0 < 0) (hur : ¬ RatPt L0 R0 u) (hvr : ¬ RatPt L0 R0 v)
    (hh : gp (-1) 1 1 < v 1) : revStep3 6 2 lcol (acts 4) (fun _ => 1) (place u v) = base 1 := by
  obtain ⟨p2, p3, p5⟩ := packed A hu hv hur hvr hh
  have e : ∀ i : Fin 6, i ≠ 2 → i ≠ 3 → place u v i = base 1 i := fun i h2 h3 =>
    (place_two (gp 1 1) u v h2).trans (place_three (gp 1 1) (gp (-1) 1) v h3)
  refine step_eq A.sees (fun i hi => ?_) fun i hi => ?_
  · rcases (hi : i = 2 ∨ i = 3 ∨ i = 5) with h | h | h
    · rw [h]; exact p2
    · rw [h]; exact p3
    · rw [h]; exact p5.trans (e 5 (by decide) (by decide))
  · exact e i (fun h => hi (Or.inl h)) fun h => hi (Or.inr (Or.inl h))

/-- **The cycle**: five rounds, all signs `1`, lead from `base 1` back to `base 1`, and `Last3` holds in none of the
states.  The first round moves robot `2`. -/
theorem cycle : ∃ q1 q2 q3 q4 : Config 6,
    revStep3 6 2 lcol (acts 0) (fun _ => 1) (base 1) = q1 ∧ revStep3 6 2 lcol (acts 1) (fun _ => 1) q1 = q2 ∧
    revStep3 6 2 lcol (acts 2) (fun _ => 1) q2 = q3 ∧ revStep3 6 2 lcol (acts 3) (fun _ => 1) q3 = q4 ∧
    revStep3 6 2 lcol (acts 4) (fun _ => 1) q4 = base 1 ∧ q1 ≠ base 1 ∧ ¬ Last3 lcol (base 1) ∧ ¬ Last3 lcol q1 ∧
    ¬ Last3 lcol q2 ∧ ¬ Last3 lcol q3 ∧ ¬ Last3 lcol q4 := by
  have hf : (1 : ℕ) = 1 ∨ (1 : ℕ) = 13 := Or.inl rfl
  have A0 := base_arcs hf
  have i0 := base_inj hf
  have g1 := gp_spec (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) (f := 1) le_rfl (by norm_num)
  have inside : ∀ u v, In u → Lf v → Function.Injective (place u v) →
      (∀ i j, i ≠ j → SeesOpaque (place u v) i j) → ¬ Last3 lcol (place u v) := fun u v hu hv hp hs =>
    not_last (by rw [hu.n]; norm_num) hu.y hv hp hs fun h =>
      absurd ((bend_onC (by norm_num) ((unit_neg ends_lt).2 (by rw [l01]; exact hu.y))).1 h) (hu.off v)
  obtain ⟨u1, hu1, s1, e1⟩ := round1
  have i1 : Function.Injective (place u1 (gp (-1) 1)) := by rw [← e1]; exact step_inj i0 _
  obtain ⟨v2, hv2, h2, r2, s2, e2⟩ := round2 hu1 i1 s1
  have i2 : Function.Injective (place u1 v2) := by rw [← e2]; exact step_inj i1 _
  obtain ⟨u3, hu3, s3, e3⟩ := round3 hu1 hv2 r2 i2 s2
  have i3 : Function.Injective (place u3 v2) := by rw [← e3]; exact step_inj i2 _
  obtain ⟨u4, n0, n1, n2, r4, e4⟩ := round4 hu3 hv2 i3 s3
  have i4 : Function.Injective (place u4 v2) := by rw [← e4]; exact step_inj i3 _
  have A4 : Arcs u4 v2 := ⟨n2, n1, hv2.n, hv2.y, i4⟩
  refine ⟨_, _, _, _, e1, e2, e3, e4, round5 A4 n0 hv2.x r4 r2 h2, fun h => ?_, ?_, inside _ _ hu1 gp_lf i1 s1,
    inside _ _ hu1 hv2 i2 s2, ?_, ?_⟩
  · have h1 : u1 = gp 1 1 := congrFun h 2
    have h2 := hu1.n
    rw [h1, g1.1] at h2; norm_num at h2
  · refine not_last g1.1.le g1.2.1 gp_lf i0 A0.sees fun _ => ?_
    rw [wp_grid hf (mem_b.2 (by decide))]
    show R62.sect (R62.idx (R62.grid 1 1)) ≠ 2
    rw [idx_grid _ (by norm_num) (by rw [numI r62_n]; norm_num)]
    unfold View.sect; rw [r62_n]; norm_num
  · rintro ⟨a, b, H, -⟩
    exact not_diam hu3.y (fun j hj => (up_low hv2 hj).1) a b H
  · refine not_last n2.le n1 hv2 i4 A4.sees fun hC => ?_
    have h0 : R62.idx (wp u4 v2 2) = 0 := by
      by_contra h
      obtain ⟨h4, h5⟩ := idx_spec (Nat.pos_of_ne_zero h)
      obtain ⟨e, he, h6⟩ := eq_polar hC h5
      refine r4 (rat_of_target (D := R62) (by norm_num) ?_)
      rw [← show wp u4 v2 2 = cp R62 L0 R0 u4 from rfl, h6]
      exact target_grid (E := R62) (by norm_num) he (Nat.pos_of_ne_zero h) h4.le
    rw [h0]; unfold View.sect; norm_num

/-! ### The start is a start of `Lemma5R` -/

theorem base_grid {f : ℕ} (hf : f = 1 ∨ f = 13) : Grid3 lcol (base f) := by
  have A := base_arcs hf
  refine ⟨0, 1, A.diam, A.onC, fun i h0 h1 => ?_⟩
  have hv : Revised.viewOf lcol 1 (base f) i = Revised.viewIn (base f) 0 1 lcol i :=
    StageInside.viewOf_all A.diam A.sees h0 h1
  have e : chartOf lcol (base f) i = rv (wp (gp 1 f) (gp (-1) 1)) lcol 1 i := by
    unfold chartOf; rw [hv]; exact chart_rv (by norm_num) A.diam A.inj i
  rw [e]; exact (rb_frame hf (mem_body.2 ⟨h0, h1⟩)).gridOK (rb_wd hf)

theorem base_ext {f : ℕ} (hf : f = 1 ∨ f = 13) : SameExt3 lcol (base f) := by
  have A := base_arcs hf
  have H := A.diam
  refine ⟨⟨0, 1, H.left, rfl, fun i h0 h1 => H.between h0 h1⟩, ?_⟩
  have low : ∀ i, i ≠ 0 → i ≠ 1 → base f i 1 < 0 := fun i h0 h1 => by
    have := (H.below i h0 h1).1
    have h : place (gp 1 f) (gp (-1) 1) 0 1 = 0 := l01
    rw [h] at this; exact this
  have b0 : base f 0 1 = 0 := l01
  have b1 : base f 1 1 = 0 := r01
  intro a b hE hl e e' he hee i hi hi' s hs h
  have key : (a = 0 ∧ b = 1) := by
    have ha : a = 0 := by
      by_contra h0
      by_cases hb : b = 0
      · have h2 := H.left
        have h1 := hE.1
        rw [hb] at h1
        have : a = 1 := by
          by_contra h3; exact absurd (low a h0 h3) (by rw [hl, hb, b0]; exact lt_irrefl _)
        rw [this] at h1; exact lt_asymm h1 h2
      · have h1 := (hE.2 0 (Ne.symm h0) (Ne.symm hb)).1
        by_cases h3 : a = 1
        · rw [h3] at h1; exact lt_asymm h1 H.left
        · exact lt_asymm h1 (H.between h0 h3).1
    refine ⟨ha, ?_⟩
    by_contra h1
    by_cases h0 : b = 0
    · have h2 := hE.1; rw [ha, h0] at h2; exact lt_irrefl _ h2
    · have h2 := low b h0 h1
      rw [← hl, ha, b0] at h2; exact lt_irrefl _ h2
  obtain ⟨rfl, rfl⟩ := key
  have h01 : e = 0 ∧ e' = 1 := by
    rcases he with ⟨rfl, hne⟩ | ⟨rfl, hne⟩
    · refine ⟨rfl, ?_⟩
      by_contra h1
      have := low e' hne h1; linarith
    · refine ⟨?_, rfl⟩
      by_contra h1
      have := low e h1 hne; linarith
  obtain ⟨rfl, rfl⟩ := h01
  have hb := mem_body.2 ⟨hi, hi'⟩
  have hbb := brk_bounds (m := 2) (by norm_num)
  have h2 : wp (gp 1 f) (gp (-1) 1) i = heirPt R62 s := by
    show bend (unwarp R62) (unitOf (base f) 0 1 i) = _
    have hu : unwarp R62 (brk 2) = R62.alpha / 2 := by
      unfold unwarp
      rw [ite_eq_left le_rfl, mul_div_cancel₀ _ (by linarith [Real.pi_pos] : brk 2 ≠ 0)]
    rw [h, bend_polar (unwarp_half (by norm_num)) hs (by linarith [Real.pi_pos]) hbb.2.le, hu]; rfl
  have h3 := heir_idx (E := R62) (by norm_num) ((congrArg Prod.snd h2).trans (by rw [heir_snd, heir_snd]))
  obtain ⟨-, k2, k3, -⟩ := ix_range hf hb
  rw [wp_grid hf hb, idx_grid _ k2 (by rw [numI r62_n]; exact k3)] at h3
  omega

/-! ### The run -/

/-- The schedule: the five rounds again and again. -/
def sched : RoundSchedule (Fin 6) := fun t => acts (t % 5)

theorem sched_ssync : IsSSync sched := by
  constructor
  · intro t
    unfold sched
    have : t % 5 < 5 := Nat.mod_lt _ (by norm_num)
    rcases (show t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 by omega) with h | h | h | h | h <;> rw [h]
    · exact ⟨0, show (0 : Fin 6) ≠ 5 by decide⟩
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨2, Or.inl rfl⟩
  · intro i t
    by_cases h : i = 5
    · refine ⟨5 * t + 4, by omega, ?_⟩
      show i ∈ acts ((5 * t + 4) % 5)
      rw [show (5 * t + 4) % 5 = 4 by omega]
      exact Or.inr (Or.inr h)
    · refine ⟨5 * t, by omega, ?_⟩
      show i ∈ acts (5 * t % 5)
      rw [show 5 * t % 5 = 0 by omega]
      exact h

/-- **The run**: every round is a step of the third revision with all signs `1`. -/
def trace : ℕ → Config 6
  | 0 => base 1
  | t + 1 => revStep3 6 2 lcol (sched t) (fun _ => 1) (trace t)

theorem trace_run : Run revStep3 lcol sched trace where
  twice := lcol_twice
  ssync := sched_ssync
  inj t := by
    induction t with
    | zero => exact base_inj (Or.inl rfl)
    | succ t ih => exact step_inj ih _
  step t := ⟨fun _ => 1, fun _ => Or.inl rfl, rfl⟩

/-- **The run has period `5`, is never in the end phase, and never comes to rest.** -/
theorem trace_never (t : ℕ) : ¬ Last3 lcol (trace t) ∧ ¬ Done revStep3 6 2 lcol (trace t) := by
  obtain ⟨q1, q2, q3, q4, e1, e2, e3, e4, e5, hne, n0, n1, n2, n3, n4⟩ := cycle
  have st : ∀ t r, t % 5 = r → trace (t + 1) = revStep3 6 2 lcol (acts r) (fun _ => 1) (trace t) := fun t r h => by
    show revStep3 6 2 lcol (acts (t % 5)) _ _ = _
    rw [h]
  have go : ∀ k, trace (5 * k) = base 1 → trace (5 * k + 1) = q1 ∧ trace (5 * k + 2) = q2 ∧
      trace (5 * k + 3) = q3 ∧ trace (5 * k + 4) = q4 := fun k h0 => by
    have h1 : trace (5 * k + 1) = q1 := by rw [st _ 0 (by omega), h0, e1]
    have h2 : trace (5 * k + 2) = q2 := by rw [st (5 * k + 1) 1 (by omega), h1, e2]
    have h3 : trace (5 * k + 3) = q3 := by rw [st (5 * k + 2) 2 (by omega), h2, e3]
    have h4 : trace (5 * k + 4) = q4 := by rw [st (5 * k + 3) 3 (by omega), h3, e4]
    exact ⟨h1, h2, h3, h4⟩
  have back : ∀ k, trace (5 * k) = base 1 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [show 5 * (k + 1) = 5 * k + 4 + 1 by ring, st _ 4 (by omega), (go k ih).2.2.2, e5]
  have per := fun k => And.intro (back k) (go k (back k))
  constructor
  · obtain ⟨p0, p1, p2, p3, p4⟩ := per (t / 5)
    rcases (show t = 5 * (t / 5) ∨ t = 5 * (t / 5) + 1 ∨ t = 5 * (t / 5) + 2 ∨ t = 5 * (t / 5) + 3 ∨
      t = 5 * (t / 5) + 4 by omega) with h | h | h | h | h <;> rw [h]
    · rw [p0]; exact n0
    · rw [p1]; exact n1
    · rw [p2]; exact n2
    · rw [p3]; exact n3
    · rw [p4]; exact n4
  · intro hD
    have fixed : ∀ d, trace (t + d) = trace t := fun d => by
      induction d with
      | zero => rfl
      | succ d ih =>
        show revStep3 6 2 lcol (sched (t + d)) _ (trace (t + d)) = _
        rw [ih]; exact hD.2 _ _ fun _ => Or.inl rfl
    have h0 := fixed (5 * t - t)
    have h1 := fixed (5 * t + 1 - t)
    rw [show t + (5 * t - t) = 5 * t by omega, (per t).1] at h0
    rw [show t + (5 * t + 1 - t) = 5 * t + 1 by omega, (per t).2.1, ← h0] at h1
    exact hne h1

end Cycle

/-! ## The statements that fail -/

/-- **`Lemma5R` is false for the third revision**, for every constant. -/
theorem not_lemma5R (c : ℕ) : ¬ Lemma5R revStep3 c := by
  intro h
  obtain ⟨T, hT⟩ := exists_epochsBetween trace_run.ssync.2 (c * 6) 0
  obtain ⟨t, -, -, ht⟩ := h 6 2 lcol _ _ trace_run 0 T
    ⟨lcol_two, base_grid (Or.inl rfl), base_ext (Or.inl rfl)⟩ hT
  rcases ht with ht | ⟨-, ht⟩
  · exact (trace_never t).2 ht
  · exact (trace_never t).1 ht

/-- **The statement of the task, negated.** -/
theorem not_exists_lemma5R : ¬ ∃ c, Lemma5R revStep3 c := fun ⟨c, h⟩ => not_lemma5R c h

/-- So the hypothesis of `RevisedThree.theorem1_of_stages3` is false for every constant. -/
theorem not_stageProps3_revStep3 (c : ℕ) : ¬ StageProps3 revStep3 c := fun h => not_lemma5R c h.lemma5

end

end MobilityMatters.Survey.Separation.Opaque.ThreeSectors
