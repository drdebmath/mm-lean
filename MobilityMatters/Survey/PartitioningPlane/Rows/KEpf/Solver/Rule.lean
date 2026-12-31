module

public import MobilityMatters.Assemble.Plane.Symmetry
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

/-!
# A rule for `k`-EPF, one program for each group size (hub task #7084)

The rule that `Rows/KEpf/Solver.lean` proves correct, in coordinates in which the fixed points are
in normal form: symmetric about the axis `x = 0` with the other points at distance at least `2`
from it, or symmetric about no vertical line and at `x ≥ 2`.  It is **not** the algorithm of
[Bhagat2021kCircle] (Algorithm-k-epf, p. 23), and it is simpler: the coordinator approved another
program (ruling of 25 Dec 2026).  `g` is the group size (the `k` of the paper), `m` the number of
fixed points of a side, `a` the number of fixed points on the axis.

* **Balance stage** (`BRule`): one robot moves.  A robot goes in to the axis on a clear way, or out
  from it to at most half the distance of every other robot (a straggler, `Strag`), until the sides
  have the wanted numbers.  If the sides are equal and the axis is empty, the first point whose
  mirror image is free goes in; it exists because the start is not in the excluded class.
* **Axis stage** (`TRule`): each side sends its robot closest to the axis straight to the current
  axis target of the side.
* **Side stage** (`SideRule`): each side fills its targets, the deepest first.  Free robots beyond
  depth `1` first come back to depth `1`, so no straight way to a target meets a full target.

| content | Lean name | status |
|---|---|---|
| the rule of one side | `SideRule` | DEFINED |
| the rule over symmetric fixed points | `SymRule` | DEFINED |
| a clear way with slope at most one exists | `exists_clear` | PROVED |
| mirrored robots do mirrored things | `SideRule.mu`, `SymRule.mu` | PROVED |
| [Bhagat2021kCircle] Algorithm-k-epf (p. 23) | -- | NOT FORMALISED |
-/

namespace MobilityMatters.Survey.PartitioningPlane.RowsKEpf.Solver

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane.Symmetry (northMirror)

noncomputable section

/-! ## Coordinates -/

/-- The reflection in the axis `x = 0`. -/
abbrev mu : P → P := northMirror 0

theorem mu_zero (p : P) : mu p 0 = -p 0 := by simp [mu, northMirror]

theorem mu_one (p : P) : mu p 1 = p 1 := by simp [mu, northMirror]

/-- Two points with the same coordinates are equal. -/
theorem pt_ext {p q : P} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

theorem mu_mu (p : P) : mu (mu p) = p :=
  pt_ext (by rw [mu_zero, mu_zero, neg_neg]) (by rw [mu_one, mu_one])

theorem mu_inj : Function.Injective mu := fun p q h => by rw [← mu_mu p, h, mu_mu]

theorem mu_fix {p : P} (h : p 0 = 0) : mu p = p :=
  pt_ext (by rw [mu_zero, h, neg_zero]) (mu_one p)

/-- A point of a segment, in coordinates. -/
theorem mem_seg {x y z : P} : z ∈ segment ℝ x y ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    z 0 = x 0 + t * (y 0 - x 0) ∧ z 1 = x 1 + t * (y 1 - x 1) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht.1, ht.2, by simp, by simp⟩
  · rintro ⟨t, h0, h1, h2, h3⟩
    exact ⟨t, ⟨h0, h1⟩, pt_ext (by simp [h2]) (by simp [h3])⟩

theorem mu_seg {x y z : P} (h : z ∈ segment ℝ x y) : mu z ∈ segment ℝ (mu x) (mu y) := by
  obtain ⟨t, h0, h1, h2, h3⟩ := mem_seg.1 h
  refine mem_seg.2 ⟨t, h0, h1, ?_, ?_⟩
  · simp only [mu_zero, h2]; ring
  · simp only [mu_one, h3]

/-- The rest of a way: from a point `q` between `x` and the stop point `w`, the way still leads
through `w` to the destination `z`. -/
theorem seg_rest {x z w q : P} (hw : w ∈ segment ℝ x z) (hq : q ∈ segment ℝ x w) :
    w ∈ segment ℝ q z := by
  obtain ⟨t, h0, h1, h2, h3⟩ := mem_seg.1 hw
  obtain ⟨r, k0, k1, k2, k3⟩ := mem_seg.1 hq
  have hrt : r * t ≤ t := by nlinarith
  rcases eq_or_lt_of_le (show r * t ≤ 1 by linarith) with h | h
  · have ht : t = 1 := by linarith
    have hr : r = 1 := by rw [ht] at h; linarith
    refine mem_seg.2 ⟨0, le_rfl, zero_le_one, ?_, ?_⟩
    · rw [k2, hr]; ring
    · rw [k3, hr]; ring
  · have hd : 0 < 1 - r * t := by linarith
    have key : (t - r * t) / (1 - r * t) * (1 - r * t) = t - r * t := div_mul_cancel₀ _ hd.ne'
    refine mem_seg.2 ⟨(t - r * t) / (1 - r * t), div_nonneg (by linarith) hd.le,
      (div_le_one hd).2 (by linarith), ?_, ?_⟩
    · rw [k2, h2]; linear_combination (-(z 0 - x 0)) * key
    · rw [k3, h3]; linear_combination (-(z 1 - x 1)) * key

/-- A way from `q` on the way `x`, `w` to `w` is part of it. -/
theorem seg_sub {x w q : P} (hq : q ∈ segment ℝ x w) : segment ℝ q w ⊆ segment ℝ x w :=
  (convex_segment x w).segment_subset hq (right_mem_segment ℝ x w)

theorem seg_sub_left {x z w : P} (hw : w ∈ segment ℝ x z) : segment ℝ x w ⊆ segment ℝ x z :=
  (convex_segment x z).segment_subset (left_mem_segment ℝ x z) hw

theorem seg_self {x q : P} (h : q ∈ segment ℝ x x) : q = x := by
  rw [segment_same] at h; exact h

/-! ## Orders and clear ways -/

/-- The order of the points of a side: by the signed abscissa `s * x`, then by height. -/
def KLt (s : ℝ) (p q : P) : Prop := s * p 0 < s * q 0 ∨ (s * p 0 = s * q 0 ∧ p 1 < q 1)

/-- The order by the distance to the axis, then by height. -/
def ALt (p q : P) : Prop := |p 0| < |q 0| ∨ (|p 0| = |q 0| ∧ p 1 < q 1)

theorem KLt.asymm {s : ℝ} {p q : P} (h : KLt s p q) (h' : KLt s q p) : False := by
  rcases h with h | ⟨h, k⟩ <;> rcases h' with h' | ⟨h', k'⟩ <;> linarith

theorem ALt.asymm {p q : P} (h : ALt p q) (h' : ALt q p) : False := by
  rcases h with h | ⟨h, k⟩ <;> rcases h' with h' | ⟨h', k'⟩ <;> linarith

/-- No point of `B` other than `x` is on the way from `x` to `z`. -/
def Clear (B : Finset P) (x z : P) : Prop := ∀ b ∈ B, b ≠ x → b ∉ segment ℝ x z

/-- **A clear way exists** to every vertical line that does not pass through the robot, with a
slope of at most one. -/
theorem exists_clear (B : Finset P) (x : P) {v : ℝ} (hv : v ≠ x 0) :
    ∃ z : P, z 0 = v ∧ |z 1 - x 1| ≤ |z 0 - x 0| ∧ Clear B x z := by
  have hd : 0 < |v - x 0| := abs_pos.2 (sub_ne_zero.2 hv)
  have hinf : (Set.Icc (x 1) (x 1 + |v - x 0|)).Infinite := Set.Icc_infinite (by linarith)
  obtain ⟨y, hy, hyB⟩ := hinf.exists_notMem_finset
    (B.image fun b => x 1 + (b 1 - x 1) * (v - x 0) / (b 0 - x 0))
  refine ⟨!₂[v, y], by simp, ?_, ?_⟩
  · have h1 : |y - x 1| = y - x 1 := abs_of_nonneg (by linarith [hy.1])
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h1]
    linarith [hy.2]
  · intro b hb hbx hmem
    obtain ⟨t, h0, h1, h2, h3⟩ := mem_seg.1 hmem
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2 h3
    have ht : t ≠ 0 := by
      rintro rfl
      exact hbx (pt_ext (by linarith) (by linarith))
    have hv' : v - x 0 ≠ 0 := sub_ne_zero.2 hv
    refine hyB (Finset.mem_image.2 ⟨b, hb, ?_⟩)
    have e0 : b 0 - x 0 = t * (v - x 0) := by linarith
    have e1 : b 1 - x 1 = t * (y - x 1) := by linarith
    rw [e0, e1]
    field_simp
    ring

/-- A nonempty finite set of points has a greatest point in the order of a side, if the points
are told apart by the order. -/
theorem exists_kmax {s : ℝ} (hs : s ≠ 0) {V : Finset P} (hV : V.Nonempty) :
    ∃ x ∈ V, ∀ w ∈ V, w ≠ x → KLt s w x := by
  obtain ⟨x, hx, h⟩ := V.exists_max_image (fun p => toLex (s * p 0, p 1)) hV
  refine ⟨x, hx, fun w hw hwx => ?_⟩
  rcases (Prod.Lex.le_iff.1 (h w hw)) with h1 | h1
  · exact Or.inl h1
  · refine Or.inr ⟨h1.1, lt_of_le_of_ne h1.2 fun h2 => hwx (pt_ext ?_ h2)⟩
    exact mul_left_cancel₀ hs h1.1

theorem exists_kmin {s : ℝ} (hs : s ≠ 0) {V : Finset P} (hV : V.Nonempty) :
    ∃ x ∈ V, ∀ w ∈ V, w ≠ x → KLt s x w := by
  obtain ⟨x, hx, h⟩ := V.exists_min_image (fun p => toLex (s * p 0, p 1)) hV
  refine ⟨x, hx, fun w hw hwx => ?_⟩
  rcases (Prod.Lex.le_iff.1 (h w hw)) with h1 | h1
  · exact Or.inl h1
  · refine Or.inr ⟨h1.1, lt_of_le_of_ne h1.2 fun h2 => hwx (pt_ext ?_ h2.symm)⟩
    exact (mul_left_cancel₀ hs h1.1).symm

/-- A least point by distance to the axis, in a set without two mirrored points. -/
theorem exists_amin {V : Finset P} (hV : V.Nonempty)
    (hm : ∀ p ∈ V, ∀ q ∈ V, q = mu p → q = p) :
    ∃ x ∈ V, ∀ w ∈ V, w ≠ x → ALt x w := by
  obtain ⟨x, hx, h⟩ := V.exists_min_image (fun p => toLex (|p 0|, p 1)) hV
  refine ⟨x, hx, fun w hw hwx => ?_⟩
  rcases (Prod.Lex.le_iff.1 (h w hw)) with h1 | h1
  · exact Or.inl h1
  · refine Or.inr ⟨h1.1, lt_of_le_of_ne h1.2 fun h2 => hwx ?_⟩
    rcases abs_eq_abs.1 h1.1 with h3 | h3
    · exact pt_ext h3.symm h2.symm
    · exact hm x hx w hw (pt_ext (by rw [mu_zero, h3, neg_neg]) (by rw [mu_one]; exact h2.symm))

/-! ## Filling the targets of one side -/

/-- The first `j + 1` targets. -/
def front (tg : ℕ → P) (j : ℕ) : Finset P := (Finset.range (j + 1)).image tg

theorem mem_front {tg : ℕ → P} {j : ℕ} {p : P} : p ∈ front tg j ↔ ∃ i ≤ j, tg i = p := by
  simp [front]

/-- `j` is the first target that is not full, read from the occupied points `V` of the side:
the robots that are not seen away from the first `j + 1` targets stand on these. -/
def Idx (tg : ℕ → P) (m g : ℕ) (V : Finset P) (j : ℕ) : Prop :=
  j < m ∧ g * m < (j + 1) * g + (V \ front tg j).card ∧
    ∀ i < j, (i + 1) * g + (V \ front tg i).card ≤ g * m

theorem Idx.unique {tg : ℕ → P} {m g : ℕ} {V : Finset P} {i j : ℕ} (hi : Idx tg m g V i)
    (hj : Idx tg m g V j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have := hj.2.2 i h; have := hi.2.1; omega
  · exact h
  · have := hi.2.2 j h; have := hj.2.1; omega

/-- **The fill rule of one side** (depth `s * x`).  The free robots are those that do not stand
on the first `j + 1` targets.  If they all have depth at most `1`, the greatest goes straight to
target `j`.  Otherwise the least free robot of depth more than `1` moves: straight to target `j`
if it is the only one and less deep than the target, else to depth `1` on a clear way. -/
def SideRule (tg : ℕ → P) (m g : ℕ) (s : ℝ) (V : Finset P) (x z : P) : Prop :=
  ∃ j, Idx tg m g V j ∧ x ∈ V \ front tg j ∧
    (((∀ w ∈ V \ front tg j, s * w 0 ≤ 1) ∧ (∀ w ∈ V \ front tg j, w ≠ x → KLt s w x) ∧
        z = tg j) ∨
      (1 < s * x 0 ∧ (∀ w ∈ V \ front tg j, 1 < s * w 0 → w ≠ x → KLt s x w) ∧
        ((s * x 0 < s * tg j 0 ∧ (∀ w ∈ V \ front tg j, w ≠ x → s * w 0 ≤ 1) ∧ z = tg j) ∨
          (¬ (s * x 0 < s * tg j 0 ∧ ∀ w ∈ V \ front tg j, w ≠ x → s * w 0 ≤ 1) ∧
            Clear (V ∪ front tg j) x z ∧ s * z 0 = 1 ∧ |z 1 - x 1| ≤ |z 0 - x 0|))))

/-! ## The rule over symmetric fixed points -/

/-- The fixed points, enumerated: `m` targets `tg i` on the positive side, deepest first, their
mirror images on the other side, and `a` targets `ax i` on the axis. -/
structure Fix where
  m : ℕ
  a : ℕ
  tg : ℕ → P
  ax : ℕ → P

/-- The targets of the side `s`. -/
def Fix.tgs (T : Fix) (s : ℝ) (i : ℕ) : P := if 0 < s then T.tg i else mu (T.tg i)

/-- The fixed points on the axis. -/
def Fix.axis (T : Fix) : Finset P := (Finset.range T.a).image T.ax

/-- The points of `S` strictly on the side `s`. -/
def side (S : Finset P) (s : ℝ) : Finset P := S.filter fun p => 0 < s * p 0

/-- The points of `S` on the axis. -/
def ctr (S : Finset P) : Finset P := S.filter fun p => p 0 = 0

theorem mem_side {S : Finset P} {s : ℝ} {p : P} : p ∈ side S s ↔ p ∈ S ∧ 0 < s * p 0 := by
  simp [side]

theorem mem_ctr {S : Finset P} {p : P} : p ∈ ctr S ↔ p ∈ S ∧ p 0 = 0 := by simp [ctr]

/-- A side: `1` or `-1`. -/
def Sgn (s : ℝ) : Prop := s = 1 ∨ s = -1

theorem Sgn.neg {s : ℝ} (h : Sgn s) : Sgn (-s) := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (neg_neg 1)

theorem Sgn.ne {s : ℝ} (h : Sgn s) : s ≠ 0 := by rcases h with rfl | rfl <;> norm_num

/-- On its side, the depth of a point is its distance to the axis. -/
theorem Sgn.abs {s : ℝ} (h : Sgn s) {t : ℝ} (ht : 0 ≤ s * t) : |t| = s * t := by
  rcases h with rfl | rfl
  · rw [one_mul] at ht ⊢; exact abs_of_nonneg ht
  · rw [neg_one_mul] at ht ⊢; exact abs_of_nonpos (by linarith)

/-- Every point off the axis is on a side. -/
theorem exists_sgn {t : ℝ} (h : t ≠ 0) : ∃ s, Sgn s ∧ 0 < s * t := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨-1, Or.inr rfl, by linarith⟩
  · exact ⟨1, Or.inl rfl, by linarith⟩

theorem Sgn.eq_or {s r : ℝ} (hs : Sgn s) (hr : Sgn r) : r = s ∨ r = -s := by
  rcases hs with rfl | rfl <;> rcases hr with rfl | rfl <;> simp

/-- How many robots of a side with `c` robots in sight each axis target takes. -/
def kap (T : Fix) (g c : ℕ) : ℕ := if Even g then g / 2 else if c ≤ g * T.m then 0 else g

/-- How many robots of a side with `c` robots in sight are already on the axis targets. -/
def gone (T : Fix) (g c : ℕ) : ℕ := g * T.m + T.a * kap T g c - c

/-- The **side stage** is seen: the axis targets are the occupied points of the axis, and no side
has more robots than its targets take. -/
def SF (T : Fix) (g : ℕ) (O : Finset P) (c₁ c₂ : ℕ) : Prop :=
  O = T.axis ∧ c₁ ≤ g * T.m ∧ c₂ ≤ g * T.m

/-- The **axis stage** is seen: the counts of the sides explain the occupied axis targets. -/
def TF (T : Fix) (g : ℕ) (O : Finset P) (c₁ c₂ : ℕ) : Prop :=
  kap T g c₁ + kap T g c₂ = g ∧ (g * T.m ≤ c₁ ∧ c₁ ≤ g * T.m + T.a * kap T g c₁) ∧
    (g * T.m ≤ c₂ ∧ c₂ ≤ g * T.m + T.a * kap T g c₂) ∧
    O = ((Finset.range T.a).filter fun i =>
      i * kap T g c₁ < gone T g c₁ ∨ i * kap T g c₂ < gone T g c₂).image T.ax

/-- The axis stage: on each side with too many robots, the robot closest to the axis goes
straight to the current axis target of the side. -/
def TRule (T : Fix) (g : ℕ) (S : Finset P) (x z : P) : Prop :=
  ∃ s, Sgn s ∧ x ∈ side S s ∧ g * T.m < (side S s).card ∧
    (∀ w ∈ side S s, w ≠ x → ALt x w) ∧
    z = T.ax (gone T g (side S s).card / kap T g (side S s).card)

/-- The smaller of the two numbers of robots that the balance stage aims at. -/
def low (T : Fix) (g : ℕ) : ℕ := g * T.m + T.a * (if Even g then g / 2 else 0)

/-- A straggler: a robot next to the axis, less than half as far from it as every other. -/
def Strag (S : Finset P) (v : P) : Prop :=
  v ∈ S ∧ v 0 ≠ 0 ∧ |v 0| < 1 / 2 ∧ ∀ w ∈ S, w 0 ≠ 0 → w ≠ v → 2 * |v 0| < |w 0|

/-- `z` is the end of a move out to the side `s`: horizontal, to distance `1 / 2` from the axis or
to half the distance of the closest other robot. -/
def OutTo (S : Finset P) (s : ℝ) (x z : P) : Prop :=
  z 1 = x 1 ∧ 0 < s * z 0 ∧ |z 0| ≤ 1 / 2 ∧
    (∀ w ∈ S, w 0 ≠ 0 → w ≠ x → 2 * |z 0| ≤ |w 0|) ∧
    (|z 0| = 1 / 2 ∨ ∃ w ∈ S, w 0 ≠ 0 ∧ w ≠ x ∧ 2 * |z 0| = |w 0|)

/-- `z` is the end of a move in to the axis, clear of all robots, their mirror images and the
fixed points. -/
def InTo (T : Fix) (S : Finset P) (x z : P) : Prop :=
  z 0 = 0 ∧ |z 1 - x 1| ≤ |z 0 - x 0| ∧ Clear (S ∪ S.image mu ∪ T.axis) x z

/-- The side with `c` robots sends one (the other side has `c'`, the axis is empty). -/
def Sender (h c c' : ℕ) : Prop := (h < c ∧ c < c') ∨ (c' < c ∧ c' ≤ h)

/-- The side with `c` robots may receive one from the axis (the other side has `c'`). -/
def Recv (h c c' : ℕ) : Prop := (c ≤ c' ∧ c < h) ∨ (c' ≤ c ∧ h ≤ c')

/-- The points off the axis whose mirror image is free. -/
def Asy (S : Finset P) : Finset P := S.filter fun p => p 0 ≠ 0 ∧ mu p ∉ S

/-- **The balance stage**: one robot moves. -/
def BRule (T : Fix) (g : ℕ) (S : Finset P) (x z : P) : Prop :=
  (ctr S = ∅ ∧ (side S 1).card = (side S (-1)).card ∧ x ∈ Asy S ∧
      (∀ w ∈ Asy S, w ≠ x → ALt x w) ∧ InTo T S x z) ∨
    (ctr S = ∅ ∧ ∃ s, Sgn s ∧ Sender (low T g) (side S s).card (side S (-s)).card ∧
      (((∀ v, Strag S v → 0 < s * v 0) ∧ x ∈ side S s ∧ (∀ w ∈ side S s, w ≠ x → ALt x w) ∧
          InTo T S x z) ∨
        (Strag S x ∧ 0 < (-s) * x 0 ∧ OutTo S (-s) x z))) ∨
    (ctr S ≠ ∅ ∧ ((Strag S x ∧ ∃ s, Sgn s ∧ 0 < s * x 0 ∧ OutTo S s x z) ∨
      ((∀ v, ¬ Strag S v) ∧ x ∈ ctr S ∧ (∀ w ∈ ctr S, w 1 ≤ x 1) ∧
        ∃ s, Sgn s ∧ Recv (low T g) (side S s).card (side S (-s)).card ∧ OutTo S s x z)))

/-- The side stage, seen from the occupied points. -/
abbrev SSee (T : Fix) (g : ℕ) (S : Finset P) : Prop :=
  SF T g (ctr S) (side S 1).card (side S (-1)).card

/-- The axis stage, seen from the occupied points. -/
abbrev TSee (T : Fix) (g : ℕ) (S : Finset P) : Prop :=
  TF T g (ctr S) (side S 1).card (side S (-1)).card

/-- **The rule over symmetric fixed points**: side stage, axis stage, balance stage. -/
def SymRule (T : Fix) (g : ℕ) (S : Finset P) (x z : P) : Prop :=
  (SSee T g S ∧ ∃ s, Sgn s ∧ x ∈ side S s ∧ SideRule (T.tgs s) T.m g s (side S s) x z) ∨
    (¬ SSee T g S ∧ TSee T g S ∧ TRule T g S x z) ∨
    (¬ SSee T g S ∧ ¬ TSee T g S ∧ BRule T g S x z)

/-! ## The rule does not tell left from right -/

theorem mem_image_mu {S : Finset P} {p : P} : p ∈ S.image mu ↔ mu p ∈ S := by
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
    rwa [mu_mu]
  · exact fun h => Finset.mem_image.2 ⟨mu p, h, mu_mu p⟩

theorem side_mu (S : Finset P) (s : ℝ) : side (S.image mu) s = (side S (-s)).image mu := by
  ext p
  rw [mem_side, mem_image_mu, mem_image_mu, mem_side, mu_zero, neg_mul_neg]

theorem ctr_mu (S : Finset P) : ctr (S.image mu) = ctr S := by
  ext p
  rw [mem_ctr, mem_ctr, mem_image_mu]
  constructor
  · rintro ⟨h, h0⟩; rw [mu_fix h0] at h; exact ⟨h, h0⟩
  · rintro ⟨h, h0⟩; rw [mu_fix h0]; exact ⟨h, h0⟩

theorem card_side_mu (S : Finset P) (s : ℝ) :
    (side (S.image mu) s).card = (side S (-s)).card := by
  rw [side_mu, Finset.card_image_of_injective _ mu_inj]

theorem KLt.mu {s : ℝ} {p q : P} (h : KLt s p q) : KLt (-s) (mu p) (mu q) := by
  unfold KLt at *
  simp only [mu_zero, mu_one, neg_mul_neg]; exact h

theorem ALt.mu {p q : P} (h : ALt p q) : ALt (mu p) (mu q) := by
  unfold ALt at *
  simp only [mu_zero, mu_one, abs_neg]; exact h

theorem Clear.mu {B : Finset P} {x z : P} (h : Clear B x z) : Clear (B.image mu) (mu x) (mu z) := by
  intro b hb hbx hmem
  refine h _ (mem_image_mu.1 hb) (fun h' => hbx ?_) ?_
  · rw [← h', mu_mu]
  · have := mu_seg hmem; rwa [mu_mu, mu_mu] at this

theorem front_mu (tg : ℕ → P) (j : ℕ) : front (fun i => mu (tg i)) j = (front tg j).image mu := by
  unfold front; rw [Finset.image_image]; rfl

theorem SideRule.mu {tg : ℕ → P} {m g : ℕ} {s : ℝ} {V : Finset P} {x z : P}
    (h : SideRule tg m g s V x z) :
    SideRule (fun i => mu (tg i)) m g (-s) (V.image mu) (mu x) (mu z) := by
  have hF : ∀ j, V.image Solver.mu \ front (fun i => Solver.mu (tg i)) j =
      (V \ front tg j).image Solver.mu := fun j => by
    rw [front_mu, Finset.image_sdiff _ _ mu_inj]
  have hC : ∀ j, ((V \ front tg j).image Solver.mu).card = (V \ front tg j).card := fun j =>
    Finset.card_image_of_injective _ mu_inj
  obtain ⟨j, hj, hx, h⟩ := h
  refine ⟨j, ?_, ?_, ?_⟩
  · unfold Idx at *; simp only [hF, hC]; exact hj
  · rw [hF]; exact Finset.mem_image_of_mem _ hx
  · simp only [hF, Finset.forall_mem_image, mu_zero, neg_mul_neg, mu_inj.ne_iff]
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, fun w hw hwx => (h2 w hw hwx).mu, by rw [h3]⟩
    · refine Or.inr ⟨h1, fun w hw h4 hwx => (h2 w hw h4 hwx).mu, ?_⟩
      rcases h3 with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6, h7⟩
      · exact Or.inl ⟨h4, h5, by rw [h6]⟩
      · refine Or.inr ⟨h4, ?_, h6, ?_⟩
        · rw [front_mu, ← Finset.image_union]; exact h5.mu
        · rw [mu_one, mu_one, show -z 0 - -x 0 = -(z 0 - x 0) by ring, abs_neg]; exact h7

theorem SF.symm {T : Fix} {g : ℕ} {O : Finset P} {c₁ c₂ : ℕ} (h : SF T g O c₁ c₂) :
    SF T g O c₂ c₁ := ⟨h.1, h.2.2, h.2.1⟩

theorem TF.symm {T : Fix} {g : ℕ} {O : Finset P} {c₁ c₂ : ℕ} (h : TF T g O c₁ c₂) :
    TF T g O c₂ c₁ := by
  refine ⟨by rw [add_comm]; exact h.1, h.2.2.1, h.2.1, ?_⟩
  rw [h.2.2.2]
  congr 1
  exact Finset.filter_congr fun i _ => or_comm

theorem SSee_mu {T : Fix} {g : ℕ} {S : Finset P} : SSee T g (S.image mu) ↔ SSee T g S := by
  unfold SSee
  rw [ctr_mu, card_side_mu, card_side_mu, neg_neg]
  exact ⟨SF.symm, SF.symm⟩

theorem TSee_mu {T : Fix} {g : ℕ} {S : Finset P} : TSee T g (S.image mu) ↔ TSee T g S := by
  unfold TSee
  rw [ctr_mu, card_side_mu, card_side_mu, neg_neg]
  exact ⟨TF.symm, TF.symm⟩

theorem Strag.mu {S : Finset P} {v : P} (h : Strag S v) : Strag (S.image mu) (mu v) := by
  refine ⟨Finset.mem_image_of_mem _ h.1, ?_, ?_, ?_⟩
  · rw [mu_zero]; exact neg_ne_zero.2 h.2.1
  · rw [mu_zero, abs_neg]; exact h.2.2.1
  · simp only [Finset.forall_mem_image, mu_zero, abs_neg, mu_inj.ne_iff, neg_ne_zero]
    exact h.2.2.2

theorem OutTo.mu {S : Finset P} {s : ℝ} {x z : P} (h : OutTo S s x z) :
    OutTo (S.image mu) (-s) (mu x) (mu z) := by
  unfold OutTo at *
  simp only [Finset.forall_mem_image, Finset.exists_mem_image, mu_zero, mu_one, abs_neg,
    mu_inj.ne_iff, neg_ne_zero, neg_mul_neg]
  exact h

theorem InTo.mu {T : Fix} (hT : ∀ i, T.ax i 0 = 0) {S : Finset P} {x z : P} (h : InTo T S x z) :
    InTo T (S.image mu) (mu x) (mu z) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [mu_zero, h1, neg_zero], ?_, ?_⟩
  · simp only [mu_zero, mu_one]
    rw [show -z 0 - -x 0 = -(z 0 - x 0) by ring, abs_neg]; exact h2
  · have hax : T.axis.image Solver.mu = T.axis := by
      unfold Fix.axis; rw [Finset.image_image]
      exact Finset.image_congr fun i _ => mu_fix (hT i)
    have := h3.mu
    rwa [Finset.image_union, Finset.image_union, hax] at this

theorem Asy_mu (S : Finset P) : Asy (S.image mu) = (Asy S).image mu := by
  ext p
  rw [mem_image_mu]
  simp only [Asy, Finset.mem_filter, mem_image_mu, mu_zero, neg_ne_zero]

theorem BRule.mu {T : Fix} (hT : ∀ i, T.ax i 0 = 0) {g : ℕ} {S : Finset P} {x z : P}
    (h : BRule T g S x z) : BRule T g (S.image mu) (mu x) (mu z) := by
  have hst : ∀ v, Strag (S.image Solver.mu) v → Strag S (Solver.mu v) := fun v hv => by
    have := hv.mu
    rwa [Finset.image_image, show Solver.mu ∘ Solver.mu = id from funext mu_mu,
      Finset.image_id] at this
  have hsd : ∀ s, side (S.image Solver.mu) (-s) = (side S s).image Solver.mu := fun s => by
    rw [side_mu, neg_neg]
  have hcd : ∀ s, (side (S.image Solver.mu) (-s)).card = (side S s).card := fun s => by
    rw [card_side_mu, neg_neg]
  rcases h with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, s, hs, h2, h3⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨by rw [ctr_mu]; exact h1, ?_, ?_, ?_, h5.mu hT⟩
    · rw [card_side_mu, card_side_mu, neg_neg]; exact h2.symm
    · rw [Asy_mu]; exact Finset.mem_image_of_mem _ h3
    · simp only [Asy_mu, Finset.forall_mem_image, mu_inj.ne_iff]
      exact fun w hw hwx => (h4 w hw hwx).mu
  · refine Or.inr (Or.inl ⟨by rw [ctr_mu]; exact h1, -s, hs.neg, ?_, ?_⟩)
    · rw [hcd, neg_neg, card_side_mu]; exact h2
    · rcases h3 with ⟨h3, h4, h5, h6⟩ | ⟨h3, h4, h5⟩
      · refine Or.inl ⟨fun v hv => ?_, ?_, ?_, h6.mu hT⟩
        · have := h3 _ (hst v hv); rw [mu_zero] at this; linarith
        · rw [hsd]; exact Finset.mem_image_of_mem _ h4
        · simp only [hsd, Finset.forall_mem_image, mu_inj.ne_iff]
          exact fun w hw hwx => (h5 w hw hwx).mu
      · refine Or.inr ⟨h3.mu, ?_, h5.mu⟩
        rw [mu_zero, neg_mul_neg]; exact h4
  · refine Or.inr (Or.inr ⟨by rw [ctr_mu]; exact h1, ?_⟩)
    rcases h2 with ⟨h2, s, hs, h3, h4⟩ | ⟨h2, h3, h4, s, hs, h5, h6⟩
    · refine Or.inl ⟨h2.mu, -s, hs.neg, ?_, h4.mu⟩
      rw [mu_zero, neg_mul_neg]; exact h3
    · have h30 := (mem_ctr.1 h3).2
      refine Or.inr ⟨fun v hv => h2 _ (hst v hv), ?_, ?_, -s, hs.neg, ?_, h6.mu⟩
      · rw [ctr_mu, mu_fix h30]; exact h3
      · rw [ctr_mu, mu_fix h30]; exact h4
      · rw [hcd, neg_neg, card_side_mu]; exact h5

/-- **Mirrored robots do mirrored things.** -/
theorem SymRule.mu {T : Fix} (hT : ∀ i, T.ax i 0 = 0) {g : ℕ} {S : Finset P} {x z : P}
    (h : SymRule T g S x z) : SymRule T g (S.image mu) (mu x) (mu z) := by
  have hsd : ∀ s, side (S.image Solver.mu) (-s) = (side S s).image Solver.mu := fun s => by
    rw [side_mu, neg_neg]
  rcases h with ⟨h1, s, hs, h2, h3⟩ | ⟨h1, h2, s, hs, h3, h4, h5, h6⟩ | ⟨h1, h2, h3⟩
  · refine Or.inl ⟨SSee_mu.2 h1, -s, hs.neg, ?_, ?_⟩
    · rw [hsd]; exact Finset.mem_image_of_mem _ h2
    · rw [hsd]
      have htg : T.tgs (-s) = fun i => Solver.mu (T.tgs s i) := by
        funext i
        rcases hs with rfl | rfl
        · simp [Fix.tgs]
        · simp only [Fix.tgs, neg_neg, zero_lt_one, ite_true]
          rw [ite_eq_right (by norm_num), mu_mu]
      rw [htg]; exact h3.mu
  · refine Or.inr (Or.inl ⟨fun h => h1 (SSee_mu.1 h), TSee_mu.2 h2, -s, hs.neg, ?_, ?_, ?_, ?_⟩)
    · rw [hsd]; exact Finset.mem_image_of_mem _ h3
    · rw [card_side_mu, neg_neg]; exact h4
    · simp only [hsd, Finset.forall_mem_image, mu_inj.ne_iff]
      exact fun w hw hwx => (h5 w hw hwx).mu
    · rw [card_side_mu, neg_neg, h6, mu_fix (hT _)]
  · exact Or.inr (Or.inr ⟨fun h => h1 (SSee_mu.1 h), fun h => h2 (TSee_mu.1 h), h3.mu hT⟩)

end

end MobilityMatters.Survey.PartitioningPlane.RowsKEpf.Solver
