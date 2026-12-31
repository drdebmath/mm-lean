module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareGeometry

@[expose] public section

/-!
# Classes 4–7 of a strictly convex non-orthogonal quadrilateral

Mamino2016Square §§3–4, Configurations 4–7 (Pinwheel, Scissors, Flowing, One Discordant). For a
`SquareLabelling`, some cyclic relabelling `z = x ∘ e` satisfies one of the bodies of `LabelledClass 4`–`7` of
`AsyncSquareClasses.lean` (signed products, convergence through the guideline intersection; finished robots
are both convergent and divergent). Reuse `guideline_geometry` (Lemma 1) for relabellings.

Proof. In the frame of the guideline direction `W`, a convergent pair `(i, i+1)` forces
`0 ≤ t·s_i` and `t·s_{i+1} ≤ 0` (`cyc_conv_sign`), `t` the common turn sign. A zero or a 3–1
sign split gives class 4 or 7 after a rotation; in a 2–2 split two discordant adjacent pairs that
share no robot (adjacent pattern) or share one (alternating pattern) cannot both converge, so a
rotation puts a divergent discordant pair first (class 5 or 6). Only rotations `i ↦ i + m` are used.

| Source | Lean statement | Status |
| --- | --- | --- |
| Mamino2016Square §4, Configurations 4–7 | `cover_square` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquareClasses

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry

/-! ## Helpers -/

/-- The signed product term of robot `i` (Concordance test of §4). -/
noncomputable def cycSpin (z : Config 4) (i : Fin 4) : ℝ :=
  sqCross (z i - targetCentre z) (vertexTarget z i - targetCentre z)

/-- Robots `j` and `k` converge through a common guideline point. -/
def cycConv (z : Config 4) (j k : Fin 4) : Prop :=
  ∃ g ∈ guide z j ∩ guide z k, vertexTarget z j ∈ segment ℝ (z j) g ∧
    vertexTarget z k ∈ segment ℝ (z k) g

/-- Classes 4–7 for the signed products `a0..a3` and the convergence tests `P`, `Q`. -/
def CycBody (a0 a1 a2 a3 : ℝ) (P Q : Prop) : Prop :=
  ((0 ≤ a0 ∧ 0 ≤ a1 ∧ 0 ≤ a2 ∧ 0 ≤ a3) ∨ (a0 ≤ 0 ∧ a1 ≤ 0 ∧ a2 ≤ 0 ∧ a3 ≤ 0)) ∨
  ((a0 * a1 ≤ 0 ∧ (¬ (a0 * a1 ≤ 0 ∧ P) ∨ a0 = 0 ∧ a1 = 0)) ∧
    (a2 * a3 ≤ 0 ∧ (¬ (a2 * a3 ≤ 0 ∧ Q) ∨ a2 = 0 ∧ a3 = 0))) ∨
  ((a0 * a1 ≤ 0 ∧ (¬ (a0 * a1 ≤ 0 ∧ P) ∨ a0 = 0 ∧ a1 = 0)) ∧ (a2 * a3 ≤ 0 ∧ Q)) ∨
  (0 ≤ a0 * a1 ∧ 0 ≤ a0 * a2 ∧ 0 ≤ a1 * a2 ∧ a0 * a3 ≤ 0 ∧ a1 * a3 ≤ 0 ∧ a2 * a3 ≤ 0)

/-- Some rotation of the labels satisfies `CycBody`. -/
def CycD4 (a0 a1 a2 a3 : ℝ) (P0 P1 P2 P3 : Prop) : Prop :=
  CycBody a0 a1 a2 a3 P0 P2 ∨ CycBody a1 a2 a3 a0 P1 P3 ∨ CycBody a2 a3 a0 a1 P2 P0 ∨
    CycBody a3 a0 a1 a2 P3 P1

/-- The four real numbers `t0, t1, t2, t3` are all strictly positive or all strictly negative. This is the common-sign hypothesis on the turn signs used when a convergence test is transported through `cyc_conv_sign`. -/
def CycSame (t0 t1 t2 t3 : ℝ) : Prop :=
  (0 < t0 ∧ 0 < t1 ∧ 0 < t2 ∧ 0 < t3) ∨ (t0 < 0 ∧ t1 < 0 ∧ t2 < 0 ∧ t3 < 0)

/-- A cyclic rotation of the four entries preserves `CycSame`: if `CycSame t0 t1 t2 t3` holds, then `CycSame t1 t2 t3 t0` holds, with the same all-positive or all-negative alternative. -/
theorem cyc_rotT {t0 t1 t2 t3 : ℝ} (h : CycSame t0 t1 t2 t3) : CycSame t1 t2 t3 t0 := by
  rcases h with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · exact Or.inl ⟨b, c, d, a⟩
  · exact Or.inr ⟨b, c, d, a⟩

/-- A cyclic rotation of the four signed products and their convergence tests preserves `CycD4`: a witness starting at `a1, a2, a3, a0` with tests `P1, P2, P3, P0` gives a witness starting at `a0, a1, a2, a3` with tests `P0, P1, P2, P3`. -/
theorem cyc_rotD {a0 a1 a2 a3 : ℝ} {P0 P1 P2 P3 : Prop} (h : CycD4 a1 a2 a3 a0 P1 P2 P3 P0) :
    CycD4 a0 a1 a2 a3 P0 P1 P2 P3 := by
  unfold CycD4 at h ⊢
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inl h

/-- If `a0, a1, a2, a3` are all nonnegative or all nonpositive, then `CycBody a0 a1 a2 a3 P Q` holds through its first disjunct. The convergence tests `P` and `Q` play no role in this case. -/
theorem cyc_cls4 {a0 a1 a2 a3 : ℝ} {P Q : Prop}
    (h : (0 ≤ a0 ∧ 0 ≤ a1 ∧ 0 ≤ a2 ∧ 0 ≤ a3) ∨ (a0 ≤ 0 ∧ a1 ≤ 0 ∧ a2 ≤ 0 ∧ a3 ≤ 0)) :
    CycBody a0 a1 a2 a3 P Q := by
  unfold CycBody; exact Or.inl h

/-- A 3–1 sign split gives `CycBody a0 a1 a2 a3 P Q` through its fourth disjunct: either `a0, a1, a2` are nonnegative and `a3` is nonpositive, or `a0, a1, a2` are nonpositive and `a3` is nonnegative. The products among `a0, a1, a2` are then nonnegative and each product with `a3` is nonpositive. The tests `P` and `Q` play no role. -/
theorem cyc_cls7 {a0 a1 a2 a3 : ℝ} {P Q : Prop}
    (h : (0 ≤ a0 ∧ 0 ≤ a1 ∧ 0 ≤ a2 ∧ a3 ≤ 0) ∨ (a0 ≤ 0 ∧ a1 ≤ 0 ∧ a2 ≤ 0 ∧ 0 ≤ a3)) :
    CycBody a0 a1 a2 a3 P Q := by
  unfold CycBody
  right; right; right
  rcases h with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ <;>
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- If the first adjacent product satisfies `h01 : a0 * a1 ≤ 0`, the first convergence test fails (`hn : ¬ P`), and the second adjacent product satisfies `h23 : a2 * a3 ≤ 0`, then `CycBody a0 a1 a2 a3 P Q` holds. When `Q` holds this is the third disjunct, with the second pair convergent; when `Q` fails it is the second disjunct, with both pairs blocked. -/
theorem cyc_pair56 {a0 a1 a2 a3 : ℝ} {P Q : Prop} (h01 : a0 * a1 ≤ 0) (hn : ¬ P)
    (h23 : a2 * a3 ≤ 0) : CycBody a0 a1 a2 a3 P Q := by
  unfold CycBody
  by_cases hq : Q
  · exact Or.inr (Or.inr (Or.inl ⟨⟨h01, Or.inl fun h => hn h.2⟩, h23, hq⟩))
  · exact Or.inr (Or.inl ⟨⟨h01, Or.inl fun h => hn h.2⟩, h23, Or.inl fun h => hq h.2⟩)

/-- Two adjacent robots of one sign, two of the other: the discordant pairs `(1,2)`, `(3,0)`
cannot both converge. -/
theorem cyc_adj {a0 a1 a2 a3 t0 t1 t2 t3 : ℝ} {P0 P1 P2 P3 : Prop}
    (ht : CycSame t0 t1 t2 t3)
    (h1 : P1 → 0 ≤ t1 * a1 ∧ t1 * a2 ≤ 0) (h3 : P3 → 0 ≤ t3 * a3 ∧ t3 * a0 ≤ 0)
    (s0 : 0 ≤ a0) (s1 : 0 ≤ a1) (s2 : a2 < 0) (s3 : a3 < 0) :
    CycD4 a0 a1 a2 a3 P0 P1 P2 P3 := by
  unfold CycD4
  rcases eq_or_lt_of_le s0 with e0 | p0
  · exact Or.inr (Or.inr (Or.inl (cyc_cls7 (Or.inr ⟨s2.le, s3.le, e0.symm.le, s1⟩))))
  rcases eq_or_lt_of_le s1 with e1 | p1
  · exact Or.inr (Or.inl (cyc_cls7 (Or.inr ⟨e1.symm.le, s2.le, s3.le, s0⟩)))
  by_cases q1 : P1
  · have nq3 : ¬ P3 := by
      intro q3
      obtain ⟨u1, -⟩ := h1 q1
      obtain ⟨-, u3⟩ := h3 q3
      rcases ht with ⟨-, v1, -, v3⟩ | ⟨-, v1, -, v3⟩ <;> nlinarith
    exact Or.inr (Or.inr (Or.inr (cyc_pair56 (by nlinarith) nq3 (by nlinarith))))
  · exact Or.inr (Or.inl (cyc_pair56 (by nlinarith) q1 (by nlinarith)))

/-- Alternating signs: the pairs `(0,1)` and `(3,0)` cannot both converge. -/
theorem cyc_alt {a0 a1 a2 a3 t0 t1 t2 t3 : ℝ} {P0 P1 P2 P3 : Prop}
    (ht : CycSame t0 t1 t2 t3)
    (h0 : P0 → 0 ≤ t0 * a0 ∧ t0 * a1 ≤ 0) (h3 : P3 → 0 ≤ t3 * a3 ∧ t3 * a0 ≤ 0)
    (s0 : 0 ≤ a0) (s1 : a1 < 0) (s2 : 0 ≤ a2) (s3 : a3 < 0) :
    CycD4 a0 a1 a2 a3 P0 P1 P2 P3 := by
  unfold CycD4
  rcases eq_or_lt_of_le s0 with e0 | p0
  · exact Or.inr (Or.inr (Or.inr (cyc_cls7 (Or.inr ⟨s3.le, e0.symm.le, s1.le, s2⟩))))
  rcases eq_or_lt_of_le s2 with e2 | p2
  · exact Or.inr (Or.inl (cyc_cls7 (Or.inr ⟨s1.le, e2.symm.le, s3.le, s0⟩)))
  by_cases q0 : P0
  · have nq3 : ¬ P3 := by
      intro q3
      obtain ⟨u0, -⟩ := h0 q0
      obtain ⟨-, u3⟩ := h3 q3
      rcases ht with ⟨v0, -, -, v3⟩ | ⟨v0, -, -, v3⟩ <;> nlinarith
    exact Or.inr (Or.inr (Or.inr (cyc_pair56 (by nlinarith) nq3 (by nlinarith))))
  · exact Or.inl (cyc_pair56 (by nlinarith) q0 (by nlinarith))

/-- The sign case analysis: zeros and 3–1 splits give classes 4/7, 2–2 splits classes 5/6. -/
theorem cyc_abs {a0 a1 a2 a3 t0 t1 t2 t3 : ℝ} {P0 P1 P2 P3 : Prop}
    (ht : CycSame t0 t1 t2 t3)
    (h0 : P0 → 0 ≤ t0 * a0 ∧ t0 * a1 ≤ 0) (h1 : P1 → 0 ≤ t1 * a1 ∧ t1 * a2 ≤ 0)
    (h2 : P2 → 0 ≤ t2 * a2 ∧ t2 * a3 ≤ 0) (h3 : P3 → 0 ≤ t3 * a3 ∧ t3 * a0 ≤ 0) :
    CycD4 a0 a1 a2 a3 P0 P1 P2 P3 := by
  have r1 := cyc_rotT ht
  have r2 := cyc_rotT r1
  have r3 := cyc_rotT r2
  rcases le_or_gt 0 a0 with s0 | s0 <;> rcases le_or_gt 0 a1 with s1 | s1 <;>
    rcases le_or_gt 0 a2 with s2 | s2 <;> rcases le_or_gt 0 a3 with s3 | s3
  · exact Or.inl (cyc_cls4 (Or.inl ⟨s0, s1, s2, s3⟩))
  · exact Or.inl (cyc_cls7 (Or.inl ⟨s0, s1, s2, s3.le⟩))
  · exact Or.inr (Or.inr (Or.inr (cyc_cls7 (Or.inl ⟨s3, s0, s1, s2.le⟩))))
  · exact cyc_adj ht h1 h3 s0 s1 s2 s3
  · exact Or.inr (Or.inr (Or.inl (cyc_cls7 (Or.inl ⟨s2, s3, s0, s1.le⟩))))
  · exact cyc_alt ht h0 h3 s0 s1 s2 s3
  · exact cyc_rotD (cyc_rotD (cyc_rotD (cyc_adj r3 h0 h2 s3 s0 s1 s2)))
  · exact Or.inr (Or.inl (cyc_cls7 (Or.inr ⟨s1.le, s2.le, s3.le, s0⟩)))
  · exact Or.inr (Or.inl (cyc_cls7 (Or.inl ⟨s1, s2, s3, s0.le⟩)))
  · exact cyc_rotD (cyc_adj r1 h2 h0 s1 s2 s3 s0)
  · exact cyc_rotD (cyc_alt r1 h1 h0 s1 s2 s3 s0)
  · exact Or.inr (Or.inr (Or.inl (cyc_cls7 (Or.inr ⟨s2.le, s3.le, s0.le, s1⟩))))
  · exact cyc_rotD (cyc_rotD (cyc_adj r2 h3 h1 s2 s3 s0 s1))
  · exact Or.inr (Or.inr (Or.inr (cyc_cls7 (Or.inr ⟨s3.le, s0.le, s1.le, s2⟩))))
  · exact Or.inl (cyc_cls7 (Or.inr ⟨s0.le, s1.le, s2.le, s3⟩))
  · exact Or.inl (cyc_cls4 (Or.inr ⟨s0.le, s1.le, s2.le, s3.le⟩))

/-- Unpacks `CycBody` at the values `a 0, a 1, a 2, a 3` of a function `a : Fin 4 → ℝ`. The first disjunct, all four values nonnegative or all nonpositive, becomes the statement that every pairwise product `a i * a j` is nonnegative; the other three disjuncts are returned unchanged, with `P` the test for the pair `(0, 1)` and `Q` the test for the pair `(2, 3)`. -/
theorem cyc_body_of (a : Fin 4 → ℝ) (P Q : Prop) (h : CycBody (a 0) (a 1) (a 2) (a 3) P Q) :
    (∀ i j, 0 ≤ a i * a j) ∨
      ((a 0 * a 1 ≤ 0 ∧ (¬ (a 0 * a 1 ≤ 0 ∧ P) ∨ a 0 = 0 ∧ a 1 = 0)) ∧
        (a 2 * a 3 ≤ 0 ∧ (¬ (a 2 * a 3 ≤ 0 ∧ Q) ∨ a 2 = 0 ∧ a 3 = 0))) ∨
      ((a 0 * a 1 ≤ 0 ∧ (¬ (a 0 * a 1 ≤ 0 ∧ P) ∨ a 0 = 0 ∧ a 1 = 0)) ∧ (a 2 * a 3 ≤ 0 ∧ Q)) ∨
      (0 ≤ a 0 * a 1 ∧ 0 ≤ a 0 * a 2 ∧ 0 ≤ a 1 * a 2 ∧ a 0 * a 3 ≤ 0 ∧ a 1 * a 3 ≤ 0 ∧
        a 2 * a 3 ≤ 0) := by
  unfold CycBody at h
  rcases h with h | h
  · left
    rcases h with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
    · have hp : ∀ i, 0 ≤ a i := by intro i; fin_cases i <;> assumption
      intro i j; exact mul_nonneg (hp i) (hp j)
    · have hp : ∀ i, a i ≤ 0 := by intro i; fin_cases i <;> assumption
      intro i j; nlinarith [hp i, hp j]
  · exact Or.inr h

/-! ### Geometry in the guideline frame -/

/-- Expresses the cross product `sqCross u v` in the frame determined by `w`, scaled by `sqDot w w`. The right-hand side is the determinant of the projections of `u` and `v` onto `w` and onto `quarterTurn w`. -/
theorem cyc_cross_frame (u v w : P) :
    sqDot w w * sqCross u v =
      sqDot u w * sqDot v (quarterTurn w) - sqDot u (quarterTurn w) * sqDot v w := by
  simp only [dot_eq, sqCross, qt0, qt1]
  ring

/-- If `m` is the convex combination `a * p + b * q` with nonnegative weights `a` and `b` summing to `1`, then `p` and `q` lie on opposite sides of `m` (or one of them equals `m`), so `(p - m) * (q - m) ≤ 0`. -/
theorem cyc_seg_prod {a b p q m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h : a * p + b * q = m) : (p - m) * (q - m) ≤ 0 := by
  have hE : a * (p - m) + b * (q - m) = 0 := by linear_combination h - m * hab
  have hI : (p - m) * (q - m) = -(a * (p - m) ^ 2 + b * (q - m) ^ 2) := by
    linear_combination ((p - m) + (q - m)) * hE - (p - m) * (q - m) * hab
  nlinarith [mul_nonneg ha (sq_nonneg (p - m)), mul_nonneg hb (sq_nonneg (q - m))]

/-- Sign transfer for two quantities `s0, s1` defined through the formulas `h0` and `h1`, where `N` is positive and `k0`, `k1` are the nonpositivity conditions on the two coordinate products. If `b0 - b2 = -(a1 - a3)` then `0 ≤ s0` and `s1 ≤ 0`; if `b0 - b2 = a1 - a3` then `s0 ≤ 0` and `0 ≤ s1`. -/
theorem cyc_sign_core {N s0 s1 a0 a1 a3 b0 b1 b2 : ℝ} (hN : 0 < N)
    (h0 : N * s0 = (a0 - (a1 + a3) / 2) * (b0 - (b0 + b2) / 2))
    (h1 : N * s1 = -((b1 - (b0 + b2) / 2) * (a1 - (a1 + a3) / 2)))
    (k0 : (a0 - (a1 + a3) / 2) * (a1 - (a1 + a3) / 2) ≤ 0)
    (k1 : (b1 - (b0 + b2) / 2) * (b0 - (b0 + b2) / 2) ≤ 0) :
    (b0 - b2 = -(a1 - a3) → 0 ≤ s0 ∧ s1 ≤ 0) ∧ (b0 - b2 = a1 - a3 → s0 ≤ 0 ∧ 0 ≤ s1) := by
  constructor
  · intro hr
    have e0 : N * s0 = -((a0 - (a1 + a3) / 2) * (a1 - (a1 + a3) / 2)) := by
      linear_combination h0 + ((a0 - (a1 + a3) / 2) / 2) * hr
    have e1 : N * s1 = (b1 - (b0 + b2) / 2) * (b0 - (b0 + b2) / 2) := by
      linear_combination h1 - ((b1 - (b0 + b2) / 2) / 2) * hr
    constructor <;> nlinarith
  · intro hr
    have e0 : N * s0 = (a0 - (a1 + a3) / 2) * (a1 - (a1 + a3) / 2) := by
      linear_combination h0 + ((a0 - (a1 + a3) / 2) / 2) * hr
    have e1 : N * s1 = -((b1 - (b0 + b2) / 2) * (b0 - (b0 + b2) / 2)) := by
      linear_combination h1 + ((b1 - (b0 + b2) / 2) / 2) * hr
    constructor <;> nlinarith

/-- A convergent pair `(0,1)`: in a counter-clockwise labelling robot 0 has a nonnegative and
robot 1 a nonpositive signed product (reversed for clockwise labellings). -/
theorem cyc_conv_sign {z : Config 4} (hz : SquareLabelling z) (hc : cycConv z 0 1) :
    0 ≤ orient (z 0) (z 1) (z 2) * cycSpin z 0 ∧ orient (z 0) (z 1) (z 2) * cycSpin z 1 ≤ 0 := by
  have hv := W_ne hz
  have hN := dot_self_pos hv
  obtain ⟨c0, c1, t0a, t0b, t1a, t1b, -, -, -, -⟩ := vt_dots hv
  obtain ⟨g, ⟨hg0, hg1⟩, ⟨a, b, ha, hb, hab, hA⟩, ⟨a', b', ha', hb', hab', hB⟩⟩ := hc
  have e0 : sqDot g (quarterTurn (W z)) = sqDot (z 0) (quarterTurn (W z)) := by
    have h := hg0
    simp only [guide, Set.mem_ofPred_eq, Parallel, guideDir_0, sqCross, dot_qt_left,
      dot_sub] at h
    linarith
  have e1 : sqDot g (W z) = sqDot (z 1) (W z) := by
    have h := hg1
    simp only [guide, Set.mem_ofPred_eq, Parallel, guideDir_1, sqCross, dot_qt_qt, dot_sub] at h
    linarith
  have hA' := congrArg (fun p => sqDot p (W z)) hA
  have hB' := congrArg (fun p => sqDot p (quarterTurn (W z))) hB
  simp only [dot_add, dot_smul, e0, e1, t0a, t1b] at hA' hB'
  have k0 := cyc_seg_prod ha hb hab hA'
  have k1 := cyc_seg_prod ha' hb' hab' hB'
  have hs0 : sqDot (W z) (W z) * cycSpin z 0 =
      (sqDot (z 0) (W z) - (sqDot (z 1) (W z) + sqDot (z 3) (W z)) / 2) *
        (sqDot (z 0) (quarterTurn (W z)) -
          (sqDot (z 0) (quarterTurn (W z)) + sqDot (z 2) (quarterTurn (W z))) / 2) := by
    unfold cycSpin
    rw [cyc_cross_frame]
    simp only [dot_sub, c0, c1, t0a, t0b]
    ring
  have hs1 : sqDot (W z) (W z) * cycSpin z 1 =
      -((sqDot (z 1) (quarterTurn (W z)) -
          (sqDot (z 0) (quarterTurn (W z)) + sqDot (z 2) (quarterTurn (W z))) / 2) *
        (sqDot (z 1) (W z) - (sqDot (z 1) (W z) + sqDot (z 3) (W z)) / 2)) := by
    unfold cycSpin
    rw [cyc_cross_frame]
    simp only [dot_sub, c0, c1, t1a, t1b]
    ring
  obtain ⟨Q1, Q2⟩ := cyc_sign_core hN hs0 hs1 k0 k1
  by_cases hp : Pos z
  · have ht := (posCyc_of_pos hz.1 hp).1
    obtain ⟨u, v⟩ := Q1 (rel_pos hp).1
    constructor <;> nlinarith
  · have ht := (negCyc_of_not_pos hz.1 hp).1
    obtain ⟨u, v⟩ := Q2 (rel_npos hp).1
    constructor <;> nlinarith

/-- The common centre is the midpoint of opposite targets. -/
theorem cyc_centre_mid {y : Config 4} (hy : SquareLabelling y) :
    targetCentre y = midpoint ℝ (vertexTarget y 0) (vertexTarget y 2) ∧
      targetCentre y = midpoint ℝ (vertexTarget y 1) (vertexTarget y 3) := by
  have hv := W_ne hy
  obtain ⟨c0, c1, t0a, t0b, t1a, t1b, t2a, t2b, t3a, t3b⟩ := vt_dots hv
  constructor
  · apply eq_of_dots hv
    · rw [dot_mid, c0, t0a, t2a]; ring
    · rw [dot_mid, c1, t0b, t2b]
  · apply eq_of_dots hv
    · rw [dot_mid, c0, t1a, t3a]
    · rw [dot_mid, c1, t1b, t3b]; ring

/-- The common target centre is invariant under a cyclic relabelling: for a `SquareLabelling x` and any shift `m : Fin 4`, `targetCentre (x ∘ fun i => i + m) = targetCentre x`. -/
theorem cyc_tc_rot {x : Config 4} (hx : SquareLabelling x) (m : Fin 4) :
    targetCentre (x ∘ fun i => i + m) = targetCentre x := by
  obtain ⟨hC, hz⟩ := compat_rotk hx m
  obtain ⟨h02, h13⟩ := cyc_centre_mid hx
  rw [(cyc_centre_mid hz).1, hC.1 0, hC.1 2]
  fin_cases m
  · exact h02.symm
  · exact h13.symm
  · rw [_root_.midpoint_comm]; exact h02.symm
  · rw [_root_.midpoint_comm]; exact h13.symm

/-- How the local data of a `SquareLabelling x` behave under the cyclic relabelling `x ∘ fun i => i + m`: the relabelled configuration is again a `SquareLabelling`, `cycSpin` at index `i` is `cycSpin x (i + m)`, and convergence `cycConv` at indices `j, k` in the relabelled configuration is equivalent to convergence at `j + m, k + m` in `x`. -/
theorem cyc_rot_data {x : Config 4} (hx : SquareLabelling x) (m : Fin 4) :
    SquareLabelling (x ∘ fun i => i + m) ∧
      (∀ i, cycSpin (x ∘ fun i => i + m) i = cycSpin x (i + m)) ∧
      (∀ j k, cycConv (x ∘ fun i => i + m) j k ↔ cycConv x (j + m) (k + m)) := by
  obtain ⟨hC, hz⟩ := compat_rotk hx m
  have htc := cyc_tc_rot hx m
  refine ⟨hz, fun i => ?_, fun j k => ?_⟩
  · unfold cycSpin
    rw [htc, hC.1 i]
    try rfl
  · unfold cycConv
    rw [hC.1 j, hC.1 k, hC.2 j, hC.2 k]
    try rfl

theorem cyc_conv_t {x : Config 4} (hx : SquareLabelling x) (m : Fin 4) :
    cycConv x m (m + 1) → 0 ≤ orient (x m) (x (m + 1)) (x (m + 2)) * cycSpin x m ∧
      orient (x m) (x (m + 1)) (x (m + 2)) * cycSpin x (m + 1) ≤ 0 := by
  intro hc
  obtain ⟨hz, hs, hcv⟩ := cyc_rot_data hx m
  have e1 : (1 : Fin 4) + m = m + 1 := add_comm _ _
  have e2 : (2 : Fin 4) + m = m + 2 := add_comm _ _
  have hc' : cycConv (x ∘ fun i => i + m) 0 1 := (hcv 0 1).2 (by rw [zero_add, e1]; exact hc)
  have h := cyc_conv_sign hz hc'
  rw [hs 0, hs 1] at h
  simpa only [Function.comp_apply, zero_add, e1, e2] using h


theorem cyc_rot_goal {x : Config 4} (hx : SquareLabelling x) (m : Fin 4)
    (h : CycBody (cycSpin x (0 + m)) (cycSpin x (1 + m)) (cycSpin x (2 + m)) (cycSpin x (3 + m))
      (cycConv x (0 + m) (1 + m)) (cycConv x (2 + m) (3 + m))) :
    ∃ (e : Fin 4 ≃ Fin 4) (z : Config 4), z = x ∘ e ∧ SquareLabelling z ∧
      ((∀ i j, 0 ≤ sqCross (z i - targetCentre z) (vertexTarget z i - targetCentre z) * sqCross (z j - targetCentre z) (vertexTarget z j - targetCentre z)) ∨
       ((sqCross (z 0 - targetCentre z) (vertexTarget z 0 - targetCentre z) * sqCross (z 1 - targetCentre z) (vertexTarget z 1 - targetCentre z) ≤ 0 ∧ (¬ (sqCross (z 0 - targetCentre z) (vertexTarget z 0 - targetCentre z) * sqCross (z 1 - targetCentre z) (vertexTarget z 1 - targetCentre z) ≤ 0 ∧ (∃ g ∈ guide z 0 ∩ guide z 1, vertexTarget z 0 ∈ segment ℝ (z 0) g ∧ vertexTarget z 1 ∈ segment ℝ (z 1) g)) ∨ sqCross (z 0 - targetCentre z) (vertexTarget z 0 - targetCentre z) = 0 ∧ sqCross (z 1 - targetCentre z) (vertexTarget z 1 - targetCentre z) = 0)) ∧
        (sqCross (z 2 - targetCentre z) (vertexTarget z 2 - targetCentre z) * sqCross (z 3 - targetCentre z) (vertexTarget z 3 - targetCentre z) ≤ 0 ∧ (¬ (sqCross (z 2 - targetCentre z) (vertexTarget z 2 - targetCentre z) * sqCross (z 3 - targetCentre z) (vertexTarget z 3 - targetCentre z) ≤ 0 ∧ (∃ g ∈ guide z 2 ∩ guide z 3, vertexTarget z 2 ∈ segment ℝ (z 2) g ∧ vertexTarget z 3 ∈ segment ℝ (z 3) g)) ∨ sqCross (z 2 - targetCentre z) (vertexTarget z 2 - targetCentre z) = 0 ∧ sqCross (z 3 - targetCentre z) (vertexTarget z 3 - targetCentre z) = 0))) ∨
       ((sqCross (z 0 - targetCentre z) (vertexTarget z 0 - targetCentre z) * sqCross (z 1 - targetCentre z) (vertexTarget z 1 - targetCentre z) ≤ 0 ∧ (¬ (sqCross (z 0 - targetCentre z) (vertexTarget z 0 - targetCentre z) * sqCross (z 1 - targetCentre z) (vertexTarget z 1 - targetCentre z) ≤ 0 ∧ (∃ g ∈ guide z 0 ∩ guide z 1, vertexTarget z 0 ∈ segment ℝ (z 0) g ∧ vertexTarget z 1 ∈ segment ℝ (z 1) g)) ∨ sqCross (z 0 - targetCentre z) (vertexTarget z 0 - targetCentre z) = 0 ∧ sqCross (z 1 - targetCentre z) (vertexTarget z 1 - targetCentre z) = 0)) ∧
        (sqCross (z 2 - targetCentre z) (vertexTarget z 2 - targetCentre z) * sqCross (z 3 - targetCentre z) (vertexTarget z 3 - targetCentre z) ≤ 0 ∧ (∃ g ∈ guide z 2 ∩ guide z 3, vertexTarget z 2 ∈ segment ℝ (z 2) g ∧ vertexTarget z 3 ∈ segment ℝ (z 3) g))) ∨
       (0 ≤ sqCross (z 0 - targetCentre z) (vertexTarget z 0 - targetCentre z) * sqCross (z 1 - targetCentre z) (vertexTarget z 1 - targetCentre z) ∧ 0 ≤ sqCross (z 0 - targetCentre z) (vertexTarget z 0 - targetCentre z) * sqCross (z 2 - targetCentre z) (vertexTarget z 2 - targetCentre z) ∧
        0 ≤ sqCross (z 1 - targetCentre z) (vertexTarget z 1 - targetCentre z) * sqCross (z 2 - targetCentre z) (vertexTarget z 2 - targetCentre z) ∧ sqCross (z 0 - targetCentre z) (vertexTarget z 0 - targetCentre z) * sqCross (z 3 - targetCentre z) (vertexTarget z 3 - targetCentre z) ≤ 0 ∧
        sqCross (z 1 - targetCentre z) (vertexTarget z 1 - targetCentre z) * sqCross (z 3 - targetCentre z) (vertexTarget z 3 - targetCentre z) ≤ 0 ∧ sqCross (z 2 - targetCentre z) (vertexTarget z 2 - targetCentre z) * sqCross (z 3 - targetCentre z) (vertexTarget z 3 - targetCentre z) ≤ 0)) := by
  obtain ⟨hz, hs, hcv⟩ := cyc_rot_data hx m
  refine ⟨⟨fun i => i + m, fun i => i - m, fun i => by simp, fun i => by simp⟩,
    x ∘ fun i => i + m, rfl, hz, ?_⟩
  have h' : CycBody (cycSpin (x ∘ fun i => i + m) 0) (cycSpin (x ∘ fun i => i + m) 1)
      (cycSpin (x ∘ fun i => i + m) 2) (cycSpin (x ∘ fun i => i + m) 3)
      (cycConv (x ∘ fun i => i + m) 0 1) (cycConv (x ∘ fun i => i + m) 2 3) := by
    rw [hs 0, hs 1, hs 2, hs 3, hcv 0 1, hcv 2 3]; exact h
  exact cyc_body_of (cycSpin (x ∘ fun i => i + m)) _ _ h'

theorem cover_square {x : Config 4} (hx : SquareLabelling x) :
    ∃ (e : Fin 4 ≃ Fin 4) (z : Config 4), z = x ∘ e ∧ SquareLabelling z ∧
      ((∀ i j, 0 ≤ sqCross (z i - targetCentre z) (vertexTarget z i - targetCentre z) * sqCross (z j - targetCentre z) (vertexTarget z j - targetCentre z)) ∨
       ((sqCross (z 0 - targetCentre z) (vertexTarget z 0 - targetCentre z) * sqCross (z 1 - targetCentre z) (vertexTarget z 1 - targetCentre z) ≤ 0 ∧ (¬ (sqCross (z 0 - targetCentre z) (vertexTarget z 0 - targetCentre z) * sqCross (z 1 - targetCentre z) (vertexTarget z 1 - targetCentre z) ≤ 0 ∧ (∃ g ∈ guide z 0 ∩ guide z 1, vertexTarget z 0 ∈ segment ℝ (z 0) g ∧ vertexTarget z 1 ∈ segment ℝ (z 1) g)) ∨ sqCross (z 0 - targetCentre z) (vertexTarget z 0 - targetCentre z) = 0 ∧ sqCross (z 1 - targetCentre z) (vertexTarget z 1 - targetCentre z) = 0)) ∧
        (sqCross (z 2 - targetCentre z) (vertexTarget z 2 - targetCentre z) * sqCross (z 3 - targetCentre z) (vertexTarget z 3 - targetCentre z) ≤ 0 ∧ (¬ (sqCross (z 2 - targetCentre z) (vertexTarget z 2 - targetCentre z) * sqCross (z 3 - targetCentre z) (vertexTarget z 3 - targetCentre z) ≤ 0 ∧ (∃ g ∈ guide z 2 ∩ guide z 3, vertexTarget z 2 ∈ segment ℝ (z 2) g ∧ vertexTarget z 3 ∈ segment ℝ (z 3) g)) ∨ sqCross (z 2 - targetCentre z) (vertexTarget z 2 - targetCentre z) = 0 ∧ sqCross (z 3 - targetCentre z) (vertexTarget z 3 - targetCentre z) = 0))) ∨
       ((sqCross (z 0 - targetCentre z) (vertexTarget z 0 - targetCentre z) * sqCross (z 1 - targetCentre z) (vertexTarget z 1 - targetCentre z) ≤ 0 ∧ (¬ (sqCross (z 0 - targetCentre z) (vertexTarget z 0 - targetCentre z) * sqCross (z 1 - targetCentre z) (vertexTarget z 1 - targetCentre z) ≤ 0 ∧ (∃ g ∈ guide z 0 ∩ guide z 1, vertexTarget z 0 ∈ segment ℝ (z 0) g ∧ vertexTarget z 1 ∈ segment ℝ (z 1) g)) ∨ sqCross (z 0 - targetCentre z) (vertexTarget z 0 - targetCentre z) = 0 ∧ sqCross (z 1 - targetCentre z) (vertexTarget z 1 - targetCentre z) = 0)) ∧
        (sqCross (z 2 - targetCentre z) (vertexTarget z 2 - targetCentre z) * sqCross (z 3 - targetCentre z) (vertexTarget z 3 - targetCentre z) ≤ 0 ∧ (∃ g ∈ guide z 2 ∩ guide z 3, vertexTarget z 2 ∈ segment ℝ (z 2) g ∧ vertexTarget z 3 ∈ segment ℝ (z 3) g))) ∨
       (0 ≤ sqCross (z 0 - targetCentre z) (vertexTarget z 0 - targetCentre z) * sqCross (z 1 - targetCentre z) (vertexTarget z 1 - targetCentre z) ∧ 0 ≤ sqCross (z 0 - targetCentre z) (vertexTarget z 0 - targetCentre z) * sqCross (z 2 - targetCentre z) (vertexTarget z 2 - targetCentre z) ∧
        0 ≤ sqCross (z 1 - targetCentre z) (vertexTarget z 1 - targetCentre z) * sqCross (z 2 - targetCentre z) (vertexTarget z 2 - targetCentre z) ∧ sqCross (z 0 - targetCentre z) (vertexTarget z 0 - targetCentre z) * sqCross (z 3 - targetCentre z) (vertexTarget z 3 - targetCentre z) ≤ 0 ∧
        sqCross (z 1 - targetCentre z) (vertexTarget z 1 - targetCentre z) * sqCross (z 3 - targetCentre z) (vertexTarget z 3 - targetCentre z) ≤ 0 ∧ sqCross (z 2 - targetCentre z) (vertexTarget z 2 - targetCentre z) * sqCross (z 3 - targetCentre z) (vertexTarget z 3 - targetCentre z) ≤ 0)) := by
  have H : CycD4 (cycSpin x 0) (cycSpin x 1) (cycSpin x 2) (cycSpin x 3)
      (cycConv x 0 1) (cycConv x 1 2) (cycConv x 2 3) (cycConv x 3 0) := by
    rcases hx.1 with h | h
    · exact cyc_abs (Or.inl ⟨h 0, h 1, h 2, h 3⟩) (cyc_conv_t hx 0) (cyc_conv_t hx 1)
        (cyc_conv_t hx 2) (cyc_conv_t hx 3)
    · exact cyc_abs (Or.inr ⟨h 0, h 1, h 2, h 3⟩) (cyc_conv_t hx 0) (cyc_conv_t hx 1)
        (cyc_conv_t hx 2) (cyc_conv_t hx 3)
  unfold CycD4 at H
  rcases H with h | h | h | h
  · exact cyc_rot_goal hx 0 h
  · exact cyc_rot_goal hx 1 h
  · exact cyc_rot_goal hx 2 h
  · exact cyc_rot_goal hx 3 h


end MobilityMatters.Survey.UniformCircleFormation.SquareClasses
