module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquarePlanOrthogonal
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquarePlanThin
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquarePlanNonConvex
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquarePlanPinwheel
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquarePlanFlowing

@[expose] public section

/-!
# Nominal destinations for the seven square-formation classes

| Source | Lean statement | Status |
| --- | --- | --- |
| Mamino2016Square §4 and Lemma 4 | `paper_plan_exists` | PROVED |

`paper_plan_exists` is assembled from `classOf_valid` and one lemma per class: Orthogonal (#743),
Thin Hexagon (#744), Non-convex (#745), Pinwheel (#746) and Flowing (#747). Scissors and One
Discordant are proved here: their plans are explicit destinations for the given labelling.
All subtask files and `classOf_valid` are sorry-free; `paper_plan_exists` uses only the standard axioms.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquarePlans

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry
open MobilityMatters.Survey.UniformCircleFormation.SquareClasses

/-- `OnlyMoves x d i p` says that in the destination configuration `d` of the four robots starting at `x`, robot `i` goes to the point `p` (`d i = p`) and every other robot `j ≠ i` stays at its start `x j`. -/
def OnlyMoves (x d : Config 4) (i : Fin 4) (p : P) : Prop :=
  d i = p ∧ ∀ j ≠ i, d j = x j

/-- `PairMoves x d i j p q` says that in `d` robot `i` goes to `p` and robot `j` goes to `q`, while every robot `k` different from `i` and `j` stays at `x k`. -/
def PairMoves (x d : Config 4) (i j : Fin 4) (p q : P) : Prop :=
  d i = p ∧ d j = q ∧ ∀ k, k ≠ i → k ≠ j → d k = x k

/-- `OrthogonalPlan x d` is the nominal plan of the Orthogonal class. There is a point `c` on both segments `x 0 — x 2` and `x 1 — x 3` (the diagonals cross at `c`) and a radius `ρ` that is the largest distance `dist (x i) c` over all robots and is attained by some robot. Every robot `i` moves along the ray from `c` through `x i` (through the direction `c - x (i + 2)` when `x i = c`) to a point `d i` on the circle of radius `ρ` about `c`. -/
def OrthogonalPlan (x d : Config 4) : Prop := by
  classical
  exact
    ∃ c ∈ segment ℝ (x 0) (x 2), c ∈ segment ℝ (x 1) (x 3) ∧
      ∃ ρ : ℝ, (∀ i, dist (x i) c ≤ ρ) ∧ (∃ i, dist (x i) c = ρ) ∧
        ∀ i, ∃ t : ℝ, 0 < t ∧
          d i = c + t • (if x i = c then c - x (i + 2) else x i - c) ∧ dist (d i) c = ρ

/-- `ThinPlan x d` is the nominal plan of the Thin Hexagon class. Robots `0` and `1` stay at `a = x 0` and `b = x 1` (`d 0 = a`, `d 1 = b`). Robots `2` and `3` are placed according to the side of the line `a b` they lie on (`side = orient a b`): a robot on the line moves perpendicularly into the thin region (`escape`); if exactly one of them is on the line, that robot escapes to the side opposite the other, which stays; robots on opposite sides each go to their haven midpoint, except that one stays when the other is not yet at its haven and is strictly nearer to it; robots on the same side go to the two beacon points `p`, `q`, choosing the assignment (`nearA`) with the smaller total distance. -/
def ThinPlan (x d : Config 4) : Prop := by
  classical
  let a := x 0
  let b := x 1
  let side := orient a b
  let haven := fun s => midpoint ℝ (beacon a b true s) (beacon a b false s)
  let escape := fun i : Fin 4 =>
    InThin a b (d i) ∧ d i ≠ x i ∧ sqDot (d i - x i) (b - a) = 0
  exact d 0 = a ∧ d 1 = b ∧
    if side (x 2) = 0 then
      if side (x 3) = 0 then escape 2 ∧ escape 3
      else escape 2 ∧ side (d 2) * side (x 3) < 0 ∧ d 3 = x 3
    else if side (x 3) = 0 then
      escape 3 ∧ side (d 3) * side (x 2) < 0 ∧ d 2 = x 2
    else if side (x 2) * side (x 3) < 0 then
      let h₂ := haven (decide (0 < side (x 2)))
      let h₃ := haven (decide (0 < side (x 3)))
      d 2 = (if x 3 = h₃ ∨ dist (x 2) h₂ ≤ dist (x 3) h₃ then h₂ else x 2) ∧
      d 3 = (if x 2 = h₂ ∨ dist (x 3) h₃ ≤ dist (x 2) h₂ then h₃ else x 3)
    else
      ∃ nearA : Bool,
        let s := decide (0 < side (x 2))
        let p := beacon a b nearA s
        let q := beacon a b (!nearA) s
        d 2 = p ∧ d 3 = q ∧
          dist (x 2) p + dist (x 3) q ≤ dist (x 2) q + dist (x 3) p

/-- `NonConvexPlan x d` is the nominal plan of the Non-convex class. There is a point `p` in the open segment between `x 0` and `x 1` such that `x 2 - p` is orthogonal to `x 1 - x 0` (`sqDot … = 0`), and only robot `3` moves, to `p` (`OnlyMoves x d 3 p`). -/
def NonConvexPlan (x d : Config 4) : Prop :=
  ∃ p ∈ openSegment ℝ (x 0) (x 1),
    sqDot (x 2 - p) (x 1 - x 0) = 0 ∧ OnlyMoves x d 3 p

/-- `BlockedAt x i p` says that `p` lies on the pathway of robot `i` (`pathway x i`) and on the segment between two other, distinct robots `j` and `k`, so another pair of robots blocks the path to `p`. -/
def BlockedAt (x : Config 4) (i : Fin 4) (p : P) : Prop :=
  p ∈ pathway x i ∧ ∃ j k : Fin 4, j ≠ k ∧ j ≠ i ∧ k ≠ i ∧ p ∈ segment ℝ (x j) (x k)

/-- `HinderedAt x i p` says that `p` lies on the pathway of robot `i` and is collinear (`Parallel (p - x j) (x k - x j)`) with two other, distinct robots `j` and `k` but not on the segment between them, so the line through `j` and `k` hinders the approach to `p`. -/
def HinderedAt (x : Config 4) (i : Fin 4) (p : P) : Prop :=
  p ∈ pathway x i ∧ ∃ j k : Fin 4, j ≠ k ∧ j ≠ i ∧ k ≠ i ∧
    Parallel (p - x j) (x k - x j) ∧ p ∉ segment ℝ (x j) (x k)

/-- `PinwheelPlan x d` is the nominal plan of the Pinwheel class; it requires `dist (x 0) (x 2) < dist (x 1) (x 3)`. If robots `0` and `2` are both `Finished`, then either robot `0` is in the thin region of `x 1`, `x 3` and `x 2` is not, `dist (x 1) (x 0) < dist (x 1) (x 2)`, and robot `1` alone moves to `vertexTarget x 1`, or neither is in it and robots `1` and `3` move to their `vertexTarget`s. Otherwise: if robot `0` is `BlockedAt` some `p` only it moves, to `p`; else if neither robot `0` nor robot `2` is blocked anywhere and robot `0` is `HinderedAt` some `p` only it moves, to `p`; else if neither is blocked or hindered anywhere, robots `0` and `2` move to their `vertexTarget`s. -/
def PinwheelPlan (x d : Config 4) : Prop := by
  classical
  exact
    dist (x 0) (x 2) < dist (x 1) (x 3) ∧
      (if Finished x 0 ∧ Finished x 2 then
        (InThin (x 1) (x 3) (x 0) ∧ ¬ InThin (x 1) (x 3) (x 2) ∧
          dist (x 1) (x 0) < dist (x 1) (x 2) ∧ OnlyMoves x d 1 (vertexTarget x 1)) ∨
        (¬ InThin (x 1) (x 3) (x 0) ∧ ¬ InThin (x 1) (x 3) (x 2) ∧
          PairMoves x d 1 3 (vertexTarget x 1) (vertexTarget x 3))
      else
        (∃ p, BlockedAt x 0 p ∧ OnlyMoves x d 0 p) ∨
        ((∀ p, ¬ BlockedAt x 0 p ∧ ¬ BlockedAt x 2 p) ∧
          ((∃ p, HinderedAt x 0 p ∧ OnlyMoves x d 0 p) ∨
            ((∀ p, ¬ HinderedAt x 0 p ∧ ¬ HinderedAt x 2 p) ∧
              PairMoves x d 0 2 (vertexTarget x 0) (vertexTarget x 2)))))

/-- `ScissorsPlan x d` is the nominal plan of the Scissors class. If exactly one robot is not `Internal`, only that robot moves, to its `vertexTarget`. Otherwise, if every `Internal` robot is `Finished`, the internal robots stay and the others go to their `vertexTarget`s; if not, the internal robots go to their `vertexTarget`s and the others stay. -/
def ScissorsPlan (x d : Config 4) : Prop := by
  classical
  exact if h : ∃! i, ¬ Internal x i then
    OnlyMoves x d (Classical.choose (h.exists))
      (vertexTarget x (Classical.choose (h.exists)))
  else if ∀ i, Internal x i → Finished x i then
    ∀ i, d i = if Internal x i then x i else vertexTarget x i
  else
    ∀ i, d i = if Internal x i then vertexTarget x i else x i

/-- `FlowingPlan x d` is the nominal plan of the Flowing class. If robots `0`, `2` or robots `1`, `3` are both `Finished`, the unfinished robot `i` whose `vertexTarget` is nearest among the unfinished robots moves alone to it. Otherwise, if robot `0` is `Finished`, only robot `2` moves to its `vertexTarget`; if robot `1` is `Finished`, only robot `3` does; if neither, robots `2` and `3` move to their `vertexTarget`s. -/
def FlowingPlan (x d : Config 4) : Prop := by
  classical
  exact if (Finished x 0 ∧ Finished x 2) ∨ (Finished x 1 ∧ Finished x 3) then
    ∃ i : Fin 4, ¬ Finished x i ∧
      (∀ k, ¬ Finished x k → dist (x i) (vertexTarget x i) ≤ dist (x k) (vertexTarget x k)) ∧
      OnlyMoves x d i (vertexTarget x i)
  else if Finished x 0 then OnlyMoves x d 2 (vertexTarget x 2)
  else if Finished x 1 then OnlyMoves x d 3 (vertexTarget x 3)
  else PairMoves x d 2 3 (vertexTarget x 2) (vertexTarget x 3)

/-- `PaperPlan k` is the nominal plan of class number `k`, as a relation between a labelled configuration `x` and destinations `d`: class `1` is `OrthogonalPlan`, `2` `ThinPlan`, `3` `NonConvexPlan`, `4` `PinwheelPlan`, `5` `ScissorsPlan`, `6` `FlowingPlan`, and `7` is `OnlyMoves x d 3 (vertexTarget x 3)`; any other number gives the plan `False`. -/
def PaperPlan : ℕ → Config 4 → Config 4 → Prop
  | 1 => OrthogonalPlan
  | 2 => ThinPlan
  | 3 => NonConvexPlan
  | 4 => PinwheelPlan
  | 5 => ScissorsPlan
  | 6 => FlowingPlan
  | 7 => fun x d => OnlyMoves x d 3 (vertexTarget x 3)
  | _ => fun _ _ => False

/-- Nominal directions are those of §4. A cautious destination can stop along the
prescribed segment before the nominal endpoint, including waiting at a critical point. -/
def PaperWaypoint (x : Config 4) (i : Fin 4) (p : P) : Prop := by
  classical
  exact
    ∃ (e : Fin 4 ≃ Fin 4) (d : Config 4),
      LabelledClass (classOf x) (x ∘ e) ∧ PaperPlan (classOf x) (x ∘ e) d ∧
      if classOf x = 1 then p = d (e.symm i) else p ∈ segment ℝ (x i) (d (e.symm i))

/-- Classes below `classOf x` do not fit `x`. -/
theorem not_fits_below (x : Config 4) {j : ℕ} (hj : j < classOf x) : ¬ FitsClass j x := by
  intro hf
  have h0 : ¬ FitsClass 0 x := by
    rintro ⟨e, he⟩
    exact he
  unfold classOf at hj
  split_ifs at hj with h1 h2 h3 h4 h5 h6 h7 <;>
    first
    | omega
    | (interval_cases j <;> first | exact h0 hf | contradiction)

/-- Fitting a class is invariant under relabelling. -/
theorem fits_of_comp {x : Config 4} (e : Fin 4 ≃ Fin 4) {j : ℕ} (h : FitsClass j (x ∘ e)) :
    FitsClass j x := by
  obtain ⟨e', he'⟩ := h
  exact ⟨e'.trans e, he'⟩

/-- `paper_plan_exists`: for any injective configuration `x` of four robots (distinct positions) there are a relabelling `e` of the robots and destinations `d` such that `x ∘ e` is labelled as in its class (`LabelledClass (classOf x) (x ∘ e)`) and `d` is a nominal plan of that class (`PaperPlan (classOf x) (x ∘ e) d`). -/
theorem paper_plan_exists {x : Config 4} (hx : Function.Injective x) :
    ∃ (e : Fin 4 ≃ Fin 4) (d : Config 4),
      LabelledClass (classOf x) (x ∘ e) ∧ PaperPlan (classOf x) (x ∘ e) d := by
  classical
  obtain ⟨hk1, hk7, e₀, he₀⟩ := classOf_valid hx
  have hlow : ∀ j, j < classOf x → ¬ FitsClass j (x ∘ e₀) :=
    fun j hj hf => not_fits_below x hj (fits_of_comp e₀ hf)
  have hinj : Function.Injective (x ∘ e₀) := hx.comp e₀.injective
  generalize classOf x = k at hk1 hk7 he₀ hlow ⊢
  interval_cases k
  · obtain ⟨d, hd⟩ := orthogonal_plan_exists hinj he₀
    exact ⟨e₀, d, he₀, hd⟩
  · obtain ⟨d, hd⟩ := thin_plan_exists hinj he₀
    exact ⟨e₀, d, he₀, hd⟩
  · obtain ⟨e, d, he, hd⟩ := nonConvex_plan_exists hinj he₀
    exact ⟨e.trans e₀, d, he, hd⟩
  · obtain ⟨e, d, he, hd⟩ := pinwheel_plan_exists hinj he₀ (hlow 1 (by norm_num))
      (hlow 2 (by norm_num)) (hlow 3 (by norm_num))
    exact ⟨e.trans e₀, d, he, hd⟩
  · refine ⟨e₀, ?_⟩
    by_cases h1 : ∃! i, ¬ Internal (x ∘ e₀) i
    · refine ⟨fun j => if j = Classical.choose h1.exists then vertexTarget (x ∘ e₀) j
        else (x ∘ e₀) j, he₀, ?_⟩
      show ScissorsPlan (x ∘ e₀) _
      unfold ScissorsPlan
      rw [dite_eq_left_of_eq_true (eq_true h1)]
      exact ⟨by simp, fun j hj => by simp [hj]⟩
    · by_cases h2 : ∀ i, Internal (x ∘ e₀) i → Finished (x ∘ e₀) i
      · refine ⟨fun i => if Internal (x ∘ e₀) i then (x ∘ e₀) i else vertexTarget (x ∘ e₀) i,
          he₀, ?_⟩
        show ScissorsPlan (x ∘ e₀) _
        unfold ScissorsPlan
        rw [dite_eq_right_of_eq_false (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
        intro i
        rfl
      · refine ⟨fun i => if Internal (x ∘ e₀) i then vertexTarget (x ∘ e₀) i else (x ∘ e₀) i,
          he₀, ?_⟩
        show ScissorsPlan (x ∘ e₀) _
        unfold ScissorsPlan
        rw [dite_eq_right_of_eq_false (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
        intro i
        rfl
  · obtain ⟨d, hd⟩ := flowing_plan_exists hinj he₀
    exact ⟨e₀, d, he₀, hd⟩
  · refine ⟨e₀, fun j => if j = 3 then vertexTarget (x ∘ e₀) 3 else (x ∘ e₀) j, he₀, ?_⟩
    simp only [PaperPlan, OnlyMoves]
    exact ⟨by simp, fun j hj => by simp [hj]⟩

end MobilityMatters.Survey.UniformCircleFormation.SquarePlans
