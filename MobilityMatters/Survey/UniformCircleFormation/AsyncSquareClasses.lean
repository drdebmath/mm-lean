module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClassFrame
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClassCover
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClassCycle
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareExternal

@[expose] public section

/-!
# Ordered configuration classes for square formation

| Source | Lean statement | Status |
| --- | --- | --- |
| Mamino2016Square §§3–4 and Thm 8 | `classOf_valid`, `classOf_frame` | PROVED for the fixed ordered predicates |
| Mamino2016Square Corollary 3, external robots | `two_external`, `three_external` | PROVED |

The precedence chain uses closed segments for orthogonal intersections, the closed thin
hexagon with its adjacent-beacon exception, and a closed nondegenerate triangle for
the non-convex case. The cover includes collinear configurations via the two extremes.
Classes 5 and 6 use adjacent pairs in a cyclic labelling, as specified by the fixed
predicates. The paper allows arbitrary permutations when testing its class definitions.
The cover theorem establishes exhaustiveness for the fixed predicates.
`classOf_frame` allows arbitrary translation, positive scale, and reflection.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquareClasses

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry

/-- The configuration `x` is orthogonal: its diagonals are perpendicular (`DiagPerp x`, i.e. `sqDot (x 2 - x 0) (x 3 - x 1) = 0`) and the two closed diagonal segments `segment ℝ (x 0) (x 2)` and `segment ℝ (x 1) (x 3)` have a common point `c`. -/
def Orthogonal (x : Config 4) : Prop :=
  DiagPerp x ∧ ∃ c ∈ segment ℝ (x 0) (x 2), c ∈ segment ℝ (x 1) (x 3)

/-- The along-edge scale `Real.cos (5 * Real.pi / 36) / 4` used by `beacon` to place a beacon near an endpoint `a` or `b` of the edge from `a` to `b`. -/
noncomputable def thinCos : ℝ := Real.cos (5 * Real.pi / 36) / 4

/-- The perpendicular offset scale `Real.sin (5 * Real.pi / 36) / 4` used by `beacon` to move a beacon off the edge from `a` to `b` by a multiple of `quarterTurn (b - a)`. -/
noncomputable def thinSin : ℝ := Real.sin (5 * Real.pi / 36) / 4

/-- The beacon point for the edge from `a` to `b`: starting from `a + thinCos • (b - a)` when `nearA` is true, or from `b - thinCos • (b - a)` when it is false, and then adding `thinSin • quarterTurn (b - a)` when `above` is true, or its negative when `above` is false. -/
noncomputable def beacon (a b : P) (nearA above : Bool) : P :=
  (if nearA then a + thinCos • (b - a) else b - thinCos • (b - a))
    + (if above then thinSin else -thinSin) • quarterTurn (b - a)

/-- The closed convex hexagon, including its beacons and its main diagonal. -/
def InThin (a b z : P) : Prop :=
  let d := b - a
  let s := sqDot d (z - a)
  let w := sqDot d d
  let h := |sqCross d (z - a)|
  0 ≤ s ∧ s ≤ w ∧ h ≤ thinSin * w ∧
    thinCos * h ≤ thinSin * s ∧ thinCos * h ≤ thinSin * (w - s)

/-- The configuration `x` lies in the closed thin hexagon determined by the edge from `x 0` to `x 1`: both `x 2` and `x 3` satisfy `InThin (x 0) (x 1) ·`, and the adjacent-beacon exception is excluded, i.e. there are no `nearA side : Bool` with `x 2 = beacon (x 0) (x 1) nearA side` and `x 3 = beacon (x 0) (x 1) (!nearA) side`. -/
def ThinHexagon (x : Config 4) : Prop :=
  InThin (x 0) (x 1) (x 2) ∧ InThin (x 0) (x 1) (x 3) ∧
  ¬ ∃ nearA side : Bool,
    x 2 = beacon (x 0) (x 1) nearA side ∧ x 3 = beacon (x 0) (x 1) (!nearA) side

/-- The fourth point belongs to a nondegenerate closed triangle. -/
def NonConvex (x : Config 4) : Prop :=
  orient (x 0) (x 1) (x 2) ≠ 0 ∧
    ∃ p ∈ segment ℝ (x 1) (x 2), x 3 ∈ segment ℝ (x 0) p

/-- The signed distance of robot `i` in configuration `x`, defined as `sqCross (x i - targetCentre x) (vertexTarget x i - targetCentre x)`: the signed cross product, relative to `targetCentre x`, of the robot position vector and its target-vertex vector. It vanishes exactly when those two vectors are collinear (see `Finished`). -/
noncomputable def signedDistance (x : Config 4) (i : Fin 4) : ℝ :=
  sqCross (x i - targetCentre x) (vertexTarget x i - targetCentre x)

/-- Robot `i` is finished in configuration `x` when its signed distance vanishes: `signedDistance x i = 0`, so `x i - targetCentre x` and `vertexTarget x i - targetCentre x` are collinear. -/
def Finished (x : Config 4) (i : Fin 4) : Prop := signedDistance x i = 0

/-- Robot `i` is internal in configuration `x` when its projection onto its guideline direction is strictly closer to `targetCentre x` than the next robot: `|sqDot (guideDir x i) (x i - targetCentre x)| < |sqDot (guideDir x i) (x (i + 1) - targetCentre x)|`, where `i + 1` is addition in `Fin 4`. -/
def Internal (x : Config 4) (i : Fin 4) : Prop :=
  |sqDot (guideDir x i) (x i - targetCentre x)| <
    |sqDot (guideDir x i) (x (i + 1) - targetCentre x)|

/-- Robots `i` and `j` are concordant in configuration `x` when their signed distances have the same sign or one of them vanishes: `0 ≤ signedDistance x i * signedDistance x j`. -/
def Concordant (x : Config 4) (i j : Fin 4) : Prop :=
  0 ≤ signedDistance x i * signedDistance x j

/-- Robots `i` and `j` are discordant in configuration `x` when their signed distances have opposite signs or one of them vanishes: `signedDistance x i * signedDistance x j ≤ 0`. Hence a pair with a zero signed distance is both concordant and discordant. -/
def Discordant (x : Config 4) (i j : Fin 4) : Prop :=
  signedDistance x i * signedDistance x j ≤ 0

/-- Robots `i` and `j` are convergent in configuration `x` when they are `Discordant x i j` and their guidelines meet at a point `g ∈ guide x i ∩ guide x j` with both target vertices lying on the closed segments from the robots to `g`: `vertexTarget x i ∈ segment ℝ (x i) g` and `vertexTarget x j ∈ segment ℝ (x j) g`. -/
def Convergent (x : Config 4) (i j : Fin 4) : Prop :=
  Discordant x i j ∧ ∃ g ∈ guide x i ∩ guide x j,
    vertexTarget x i ∈ segment ℝ (x i) g ∧ vertexTarget x j ∈ segment ℝ (x j) g

/-- Robots `i` and `j` are divergent in configuration `x` when they are `Discordant x i j` and either they are not `Convergent x i j`, or both robots are finished (`Finished x i ∧ Finished x j`). -/
def Divergent (x : Config 4) (i j : Fin 4) : Prop :=
  Discordant x i j ∧ (¬ Convergent x i j ∨ Finished x i ∧ Finished x j)

def LabelledClass (k : ℕ) (x : Config 4) : Prop :=
  match k with
  | 1 => Orthogonal x
  | 2 => ThinHexagon x
  | 3 => NonConvex x
  | 4 => SquareLabelling x ∧ ∀ i j, Concordant x i j
  | 5 => SquareLabelling x ∧ Divergent x 0 1 ∧ Divergent x 2 3
  | 6 => SquareLabelling x ∧ Divergent x 0 1 ∧ Convergent x 2 3
  | 7 => SquareLabelling x ∧
      Concordant x 0 1 ∧ Concordant x 0 2 ∧ Concordant x 1 2 ∧
      Discordant x 0 3 ∧ Discordant x 1 3 ∧ Discordant x 2 3
  | _ => False

def FitsClass (k : ℕ) (x : Config 4) : Prop :=
  ∃ e : Fin 4 ≃ Fin 4, LabelledClass k (x ∘ e)

noncomputable def classOf (x : Config 4) : ℕ := by
  classical
  exact if FitsClass 1 x then 1 else if FitsClass 2 x then 2 else
    if FitsClass 3 x then 3 else if FitsClass 4 x then 4 else
    if FitsClass 5 x then 5 else if FitsClass 6 x then 6 else
    if FitsClass 7 x then 7 else 0

theorem classOf_spec {x : Config 4}
    (h : FitsClass 1 x ∨ FitsClass 2 x ∨ FitsClass 3 x ∨ FitsClass 4 x ∨
      FitsClass 5 x ∨ FitsClass 6 x ∨ FitsClass 7 x) :
    1 ≤ classOf x ∧ classOf x ≤ 7 ∧ FitsClass (classOf x) x := by
  unfold classOf
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;>
    first
    | exact ⟨by norm_num, by norm_num, ‹_›⟩
    | (exfalso; tauto)

theorem classOf_valid {x : Config 4} (hx : Function.Injective x) :
    1 ≤ classOf x ∧ classOf x ≤ 7 ∧ FitsClass (classOf x) x := by
  apply classOf_spec
  obtain ⟨e, z, rfl, h⟩ := cover_nonsquare hx
  rcases h with h | h | h | h
  · exact Or.inl ⟨e, h⟩
  · exact Or.inr (Or.inl ⟨e, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e, h⟩))
  · obtain ⟨e', z, rfl, hz, h'⟩ := cover_square h
    rcases h' with h' | h' | h' | h'
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e'.trans e, hz, h'⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e'.trans e, hz, h'⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e'.trans e, hz, h'⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e'.trans e, hz, h'⟩)))))

theorem fits_frame_of {k : ℕ} {F : Frame} {o : P}
    (h : ∀ x : Config 4, LabelledClass k (fun i => F.toLocal (x i) - o) ↔ LabelledClass k x)
    (x : Config 4) : FitsClass k (fun i => F.toLocal (x i) - o) ↔ FitsClass k x :=
  ⟨fun ⟨e, he⟩ => ⟨e, (h (x ∘ e)).1 he⟩, fun ⟨e, he⟩ => ⟨e, (h (x ∘ e)).2 he⟩⟩

theorem frame_rel (F : Frame) (o : P) {x y : Config 4} (hy : ∀ i, y i = F.toLocal (x i) - o)
    (hx : SquareLabelling x) :
    (∀ i j, Concordant y i j ↔ Concordant x i j) ∧
    (∀ i j, Discordant y i j ↔ Discordant x i j) ∧
    (∀ i, Finished y i ↔ Finished x i) ∧
    (∀ i j, Convergent y i j ↔ Convergent x i j) ∧
    (∀ i j, Divergent y i j ↔ Divergent x i j) := by
  obtain ⟨κ, hκ, hs⟩ := frame_signedDistance F o hy hx
  have hk2 : 0 < κ ^ 2 := by positivity
  have hp : ∀ i j, signedDistance y i * signedDistance y j =
      κ ^ 2 * (signedDistance x i * signedDistance x j) := by
    intro i j
    rcases hs with h | h
    · rw [show signedDistance y i = κ * signedDistance x i from h i,
        show signedDistance y j = κ * signedDistance x j from h j]
      ring
    · rw [show signedDistance y i = -(κ * signedDistance x i) from h i,
        show signedDistance y j = -(κ * signedDistance x j) from h j]
      ring
  have hf : ∀ i, Finished y i ↔ Finished x i := by
    intro i
    unfold Finished
    rcases hs with h | h
    · rw [show signedDistance y i = κ * signedDistance x i from h i]
      simp [hκ.ne']
    · rw [show signedDistance y i = -(κ * signedDistance x i) from h i]
      simp [hκ.ne']
  have hc : ∀ i j, Concordant y i j ↔ Concordant x i j := by
    intro i j
    unfold Concordant
    rw [hp]
    constructor
    · intro h
      by_contra h'
      have := mul_neg_of_pos_of_neg hk2 (not_le.mp h')
      linarith
    · intro h
      exact mul_nonneg hk2.le h
  have hd : ∀ i j, Discordant y i j ↔ Discordant x i j := by
    intro i j
    unfold Discordant
    rw [hp]
    constructor
    · intro h
      by_contra h'
      have := mul_pos hk2 (not_le.mp h')
      linarith
    · intro h
      nlinarith
  have hv : ∀ i j, Convergent y i j ↔ Convergent x i j := by
    intro i j
    unfold Convergent
    exact and_congr (hd i j) (frame_convergence F o hy hx i j)
  refine ⟨hc, hd, hf, hv, ?_⟩
  intro i j
  unfold Divergent
  exact and_congr (hd i j) (or_congr (not_congr (hv i j)) (and_congr (hf i) (hf j)))

theorem frame_square_class (F : Frame) (o : P) (Q : Config 4 → Prop)
    (hQ : ∀ x : Config 4, SquareLabelling x →
      (Q (fun i => F.toLocal (x i) - o) ↔ Q x)) (x : Config 4) :
    (SquareLabelling (fun i => F.toLocal (x i) - o) ∧ Q (fun i => F.toLocal (x i) - o)) ↔
      (SquareLabelling x ∧ Q x) := by
  have hsq := frame_squareLabelling F o (x := x) (y := fun i => F.toLocal (x i) - o)
    (fun _ => rfl)
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨hsq.1 h, (hQ x (hsq.1 h)).1 h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨hsq.2 h, (hQ x h).2 h'⟩

theorem labelled_frame_1 (F : Frame) (o : P) (x : Config 4) :
    LabelledClass 1 (fun i => F.toLocal (x i) - o) ↔ LabelledClass 1 x :=
  frame_orthogonal F o (x := x) (y := fun i => F.toLocal (x i) - o) (fun _ => rfl)

theorem thinHexagon_frame (F : Frame) (o : P) (x : Config 4) :
    ThinHexagon (fun i => F.toLocal (x i) - o) ↔ ThinHexagon x := by
  unfold ThinHexagon
  exact and_congr (frame_inThin F o (x 0) (x 1) (x 2) thinCos thinSin)
    (and_congr (frame_inThin F o (x 0) (x 1) (x 3) thinCos thinSin)
      (not_congr (frame_beacons F o (x := x) (y := fun i => F.toLocal (x i) - o)
        (fun _ => rfl) thinCos thinSin)))

theorem labelled_frame_2 (F : Frame) (o : P) (x : Config 4) :
    LabelledClass 2 (fun i => F.toLocal (x i) - o) ↔ LabelledClass 2 x :=
  thinHexagon_frame F o x

theorem labelled_frame_3 (F : Frame) (o : P) (x : Config 4) :
    LabelledClass 3 (fun i => F.toLocal (x i) - o) ↔ LabelledClass 3 x :=
  frame_nonConvex F o (x := x) (y := fun i => F.toLocal (x i) - o) (fun _ => rfl)

theorem labelled_frame_4 (F : Frame) (o : P) (x : Config 4) :
    LabelledClass 4 (fun i => F.toLocal (x i) - o) ↔ LabelledClass 4 x :=
  frame_square_class F o (fun z => ∀ i j, Concordant z i j) (fun x hx => by
    obtain ⟨hc, hd, hf, hv, hdv⟩ :=
      frame_rel F o (x := x) (y := fun i => F.toLocal (x i) - o) (fun _ => rfl) hx
    simp only [hc]) x

theorem labelled_frame_5 (F : Frame) (o : P) (x : Config 4) :
    LabelledClass 5 (fun i => F.toLocal (x i) - o) ↔ LabelledClass 5 x :=
  frame_square_class F o (fun z => Divergent z 0 1 ∧ Divergent z 2 3) (fun x hx => by
    obtain ⟨hc, hd, hf, hv, hdv⟩ :=
      frame_rel F o (x := x) (y := fun i => F.toLocal (x i) - o) (fun _ => rfl) hx
    simp only [hdv]) x

theorem labelled_frame_6 (F : Frame) (o : P) (x : Config 4) :
    LabelledClass 6 (fun i => F.toLocal (x i) - o) ↔ LabelledClass 6 x :=
  frame_square_class F o (fun z => Divergent z 0 1 ∧ Convergent z 2 3) (fun x hx => by
    obtain ⟨hc, hd, hf, hv, hdv⟩ :=
      frame_rel F o (x := x) (y := fun i => F.toLocal (x i) - o) (fun _ => rfl) hx
    simp only [hdv, hv]) x

theorem labelled_frame_7 (F : Frame) (o : P) (x : Config 4) :
    LabelledClass 7 (fun i => F.toLocal (x i) - o) ↔ LabelledClass 7 x :=
  frame_square_class F o (fun z => Concordant z 0 1 ∧ Concordant z 0 2 ∧ Concordant z 1 2 ∧
    Discordant z 0 3 ∧ Discordant z 1 3 ∧ Discordant z 2 3) (fun x hx => by
    obtain ⟨hc, hd, hf, hv, hdv⟩ :=
      frame_rel F o (x := x) (y := fun i => F.toLocal (x i) - o) (fun _ => rfl) hx
    simp only [hc, hd]) x

theorem classOf_frame (F : Frame) (x : Config 4) (o : P) :
    classOf (fun i => F.toLocal (x i) - o) = classOf x := by
  unfold classOf
  rw [propext (fits_frame_of (labelled_frame_1 F o) x),
    propext (fits_frame_of (labelled_frame_2 F o) x),
    propext (fits_frame_of (labelled_frame_3 F o) x),
    propext (fits_frame_of (labelled_frame_4 F o) x),
    propext (fits_frame_of (labelled_frame_5 F o) x),
    propext (fits_frame_of (labelled_frame_6 F o) x),
    propext (fits_frame_of (labelled_frame_7 F o) x)]

theorem two_external {x : Config 4} (hx : SquareLabelling x)
    {i j : Fin 4} (hi : ¬ Internal x i) (hj : ¬ Internal x j) :
    Concordant x i j ∨ Convergent x i j :=
  external_two hx hi hj

theorem three_external {x : Config 4} (hx : SquareLabelling x)
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : ¬ Internal x i) (hj : ¬ Internal x j) (hk : ¬ Internal x k) :
    Concordant x i j ∧ Concordant x i k ∧ Concordant x j k :=
  external_three hx hij hik hjk hi hj hk

end MobilityMatters.Survey.UniformCircleFormation.SquareClasses
