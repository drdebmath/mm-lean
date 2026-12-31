module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquarePinwheelDiag
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquarePinwheelSide

@[expose] public section

/-!
# Mamino square plans: Pinwheel labelling, shorter diagonal, blocking and hindrance

| Source | Lean statement | Status |
| --- | --- | --- |
| Mamino2016Square §4 p. 4, Lemmas 4–7 pp. 5–6 | `pinwheel_plan_exists` | PROVED (from `pinwheel_diag_ne`, #965, and `pinwheel_finished_side`, #966) |

Its conclusion is the corresponding plan of `AsyncSquarePlans.lean`, unfolded; that file imports this one.
Relabellings keeping opposite robots opposite preserve the targets, the centre, the signed distances
and the pathways (`pin_lc4_comp`); a rotation puts the shorter diagonal at 0-2, the swap of 0 and 2 handles
blocking, hindrance and the hexagon, the swap of 1 and 3 the nearer side, and a robot of each diagonal
in the hexagon would make the configuration a Thin Hexagon (the two are on opposite sides of 1-3).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquarePlans

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry
open MobilityMatters.Survey.UniformCircleFormation.SquareClasses

/-- Blocking of robot `i`. -/
def PinBlk (y : Config 4) (i : Fin 4) : Prop :=
  ∃ p, p ∈ pathway y i ∧ ∃ j k : Fin 4, j ≠ k ∧ j ≠ i ∧ k ≠ i ∧ p ∈ segment ℝ (y j) (y k)

/-- Hindrance of robot `i`. -/
def PinHnd (y : Config 4) (i : Fin 4) : Prop :=
  ∃ p, p ∈ pathway y i ∧ ∃ j k : Fin 4, j ≠ k ∧ j ≠ i ∧ k ≠ i ∧
    Parallel (p - y j) (y k - y j) ∧ p ∉ segment ℝ (y j) (y k)

open Classical in
/-- The Pinwheel plan of `AsyncSquarePlans.lean`, unfolded. -/
def PinPlan (y d : Config 4) : Prop :=
        dist (y 0) (y 2) < dist (y 1) (y 3) ∧
        (if Finished y 0 ∧ Finished y 2 then
          (InThin (y 1) (y 3) (y 0) ∧ ¬ InThin (y 1) (y 3) (y 2) ∧
            dist (y 1) (y 0) < dist (y 1) (y 2) ∧
            (d 1 = vertexTarget y 1 ∧ ∀ j ≠ 1, d j = y j)) ∨
          (¬ InThin (y 1) (y 3) (y 0) ∧ ¬ InThin (y 1) (y 3) (y 2) ∧
            (d 1 = vertexTarget y 1 ∧ d 3 = vertexTarget y 3 ∧
              ∀ k, k ≠ 1 → k ≠ 3 → d k = y k))
        else
          (∃ p, (p ∈ pathway y 0 ∧ ∃ j k : Fin 4, j ≠ k ∧ j ≠ 0 ∧ k ≠ 0 ∧
              p ∈ segment ℝ (y j) (y k)) ∧ (d 0 = p ∧ ∀ j ≠ 0, d j = y j)) ∨
          ((∀ p, ¬ (p ∈ pathway y 0 ∧ ∃ j k : Fin 4, j ≠ k ∧ j ≠ 0 ∧ k ≠ 0 ∧
                p ∈ segment ℝ (y j) (y k)) ∧
              ¬ (p ∈ pathway y 2 ∧ ∃ j k : Fin 4, j ≠ k ∧ j ≠ 2 ∧ k ≠ 2 ∧
                p ∈ segment ℝ (y j) (y k))) ∧
            ((∃ p, (p ∈ pathway y 0 ∧ ∃ j k : Fin 4, j ≠ k ∧ j ≠ 0 ∧ k ≠ 0 ∧
                Parallel (p - y j) (y k - y j) ∧ p ∉ segment ℝ (y j) (y k)) ∧
                (d 0 = p ∧ ∀ j ≠ 0, d j = y j)) ∨
              ((∀ p, ¬ (p ∈ pathway y 0 ∧ ∃ j k : Fin 4, j ≠ k ∧ j ≠ 0 ∧ k ≠ 0 ∧
                  Parallel (p - y j) (y k - y j) ∧ p ∉ segment ℝ (y j) (y k)) ∧
                ¬ (p ∈ pathway y 2 ∧ ∃ j k : Fin 4, j ≠ k ∧ j ≠ 2 ∧ k ≠ 2 ∧
                  Parallel (p - y j) (y k - y j) ∧ p ∉ segment ℝ (y j) (y k))) ∧
                (d 0 = vertexTarget y 0 ∧ d 2 = vertexTarget y 2 ∧
                  ∀ k, k ≠ 0 → k ≠ 2 → d k = y k)))))

/-- Some relabelling of `y` in class 4 has a plan. -/
def PinGood (y : Config 4) : Prop :=
  ∃ (σ : Fin 4 ≃ Fin 4) (d : Config 4), LabelledClass 4 (y ∘ σ) ∧ PinPlan (y ∘ σ) d

/-- If `y ∘ τ` is good, meaning some relabelling of it is in class 4 and has a `PinPlan` target, then `y` is good: the same witness, composed with `τ`, relabels `y` to the same configuration, with the same target `d`. -/
theorem pin_good_comp {y : Config 4} (τ : Fin 4 ≃ Fin 4) (h : PinGood (y ∘ τ)) : PinGood y := by
  obtain ⟨σ, d, h1, h2⟩ := h
  exact ⟨σ.trans τ, d, h1, h2⟩

/-- The identity relabelling witnesses `PinGood y` from `LabelledClass 4 y` and a `PinPlan` target `d` for `y` itself. -/
theorem pin_good_id {y : Config 4} {d : Config 4} (h1 : LabelledClass 4 y) (h2 : PinPlan y d) :
    PinGood y :=
  ⟨Equiv.refl _, d, h1, h2⟩

/-- When `y` and the relabelling `y ∘ σ` are both square labellings and `σ` sends opposite robots to opposite robots (`σ 2 = σ 0 + 2`), the target centre is unchanged: `targetCentre (y ∘ σ) = targetCentre y`. -/
theorem pin_tc_comp {y : Config 4} (hy : SquareLabelling y) (σ : Fin 4 ≃ Fin 4)
    (hs : SquareLabelling (y ∘ σ)) (h2 : σ 2 = σ 0 + 2) :
    targetCentre (y ∘ σ) = targetCentre y := by
  have key : ∀ a : Fin 4,
      midpoint ℝ (vertexTarget y a) (vertexTarget y (a + 2)) = targetCentre y := by
    intro a
    fin_cases a
    · exact (cyc_centre_mid hy).1.symm
    · exact (cyc_centre_mid hy).2.symm
    · rw [_root_.midpoint_comm]; exact (cyc_centre_mid hy).1.symm
    · rw [_root_.midpoint_comm]; exact (cyc_centre_mid hy).2.symm
  have g := ((guideline_geometry hy).2 σ hs).1
  rw [(cyc_centre_mid hs).1, g 0, g 2, h2]
  exact key _

/-- A relabelling with opposite robots kept opposite keeps class 4 and transports the data. -/
theorem pin_lc4_comp {y : Config 4} (hy : LabelledClass 4 y) (σ : Fin 4 ≃ Fin 4)
    (hs : SquareLabelling (y ∘ σ)) (h2 : σ 2 = σ 0 + 2) :
    LabelledClass 4 (y ∘ σ) ∧ (∀ i, signedDistance (y ∘ σ) i = signedDistance y (σ i)) ∧
      (∀ i, pathway (y ∘ σ) i = pathway y (σ i)) := by
  have g := (guideline_geometry hy.1).2 σ hs
  have hsd : ∀ i, signedDistance (y ∘ σ) i = signedDistance y (σ i) := by
    intro i
    unfold signedDistance
    rw [pin_tc_comp hy.1 σ hs h2, g.1 i]
    rfl
  refine ⟨⟨hs, fun i j => ?_⟩, hsd, fun i => pathway_compat ⟨g.1, g.2⟩ i⟩
  unfold Concordant
  rw [hsd, hsd]
  exact hy.2 (σ i) (σ j)

/-- Transport of blocking along a relabelling: assuming `pathway (y ∘ σ) i = pathway y (σ i)` for every `i`, robot `i` is blocked (`PinBlk`) in `y ∘ σ` exactly when robot `σ i` is blocked in `y`. The blocking witnesses `j, k` are transported by `σ` and its inverse, preserving distinctness and difference from `i`. -/
theorem pin_blk_comp {y : Config 4} (σ : Fin 4 ≃ Fin 4)
    (hp : ∀ i, pathway (y ∘ σ) i = pathway y (σ i)) (i : Fin 4) :
    PinBlk (y ∘ σ) i ↔ PinBlk y (σ i) := by
  unfold PinBlk
  rw [hp]
  constructor
  · rintro ⟨p, hp, j, k, hjk, hj, hk, hs⟩
    exact ⟨p, hp, σ j, σ k, fun h => hjk (σ.injective h), fun h => hj (σ.injective h),
      fun h => hk (σ.injective h), hs⟩
  · rintro ⟨p, hp, j, k, hjk, hj, hk, hs⟩
    refine ⟨p, hp, σ.symm j, σ.symm k, fun h => hjk (σ.symm.injective h), ?_, ?_, ?_⟩
    · intro h; apply hj; rw [← h]; simp
    · intro h; apply hk; rw [← h]; simp
    · simpa using hs

/-- Transport of hindrance along a relabelling: assuming `pathway (y ∘ σ) i = pathway y (σ i)` for every `i`, robot `i` is hindered (`PinHnd`) in `y ∘ σ` exactly when robot `σ i` is hindered in `y`. As in `pin_blk_comp`, the witnesses `j, k` are transported by `σ` and its inverse. -/
theorem pin_hnd_comp {y : Config 4} (σ : Fin 4 ≃ Fin 4)
    (hp : ∀ i, pathway (y ∘ σ) i = pathway y (σ i)) (i : Fin 4) :
    PinHnd (y ∘ σ) i ↔ PinHnd y (σ i) := by
  unfold PinHnd
  rw [hp]
  constructor
  · rintro ⟨p, hp, j, k, hjk, hj, hk, hs⟩
    exact ⟨p, hp, σ j, σ k, fun h => hjk (σ.injective h), fun h => hj (σ.injective h),
      fun h => hk (σ.injective h), hs⟩
  · rintro ⟨p, hp, j, k, hjk, hj, hk, hs⟩
    refine ⟨p, hp, σ.symm j, σ.symm k, fun h => hjk (σ.symm.injective h), ?_, ?_, ?_⟩
    · intro h; apply hj; rw [← h]; simp
    · intro h; apply hk; rw [← h]; simp
    · simpa using hs

/-- The swap of robots 0 and 2. -/
def pinS02 : Fin 4 ≃ Fin 4 := Equiv.subLeft 2

/-- The swap of robots 1 and 3. -/
def pinR13 : Fin 4 ≃ Fin 4 := Equiv.neg _

/-- The rotation of the labels. -/
def pinRot : Fin 4 ≃ Fin 4 := Equiv.addRight 1

/-- Swapping robots 0 and 2 (`pinS02`) preserves class 4: from `LabelledClass 4 y` one gets `LabelledClass 4 (y ∘ pinS02)`, and `signedDistance` and `pathway` are transported along the swap, indexed by `2 - i` in `y`. -/
theorem pin_s02_data {y : Config 4} (hy : LabelledClass 4 y) :
    LabelledClass 4 (y ∘ pinS02) ∧ (∀ i, signedDistance (y ∘ pinS02) i = signedDistance y (2 - i)) ∧
      (∀ i, pathway (y ∘ pinS02) i = pathway y (2 - i)) := by
  have hs : SquareLabelling (y ∘ pinS02) := (compat_refl hy.1 2).2
  exact pin_lc4_comp hy pinS02 hs (by decide)

/-- Swapping robots 1 and 3 (`pinR13`, negation on `Fin 4`) preserves class 4: from `LabelledClass 4 y` one gets `LabelledClass 4 (y ∘ pinR13)`, and `signedDistance` is transported along the swap, indexed by `-i` in `y`. No `pathway` statement is claimed here. -/
theorem pin_r13_data {y : Config 4} (hy : LabelledClass 4 y) :
    LabelledClass 4 (y ∘ pinR13) ∧ (∀ i, signedDistance (y ∘ pinR13) i = signedDistance y (-i)) :=
  have hs : SquareLabelling (y ∘ pinR13) := sl_neg hy.1
  ⟨(pin_lc4_comp hy pinR13 hs (by decide)).1, (pin_lc4_comp hy pinR13 hs (by decide)).2.1⟩

/-- Rotating the labels by one (`pinRot`) preserves class 4: from `LabelledClass 4 y` one gets `LabelledClass 4 (y ∘ pinRot)`. -/
theorem pin_rot_data {y : Config 4} (hy : LabelledClass 4 y) : LabelledClass 4 (y ∘ pinRot) :=
  (pin_lc4_comp hy pinRot (sl_rot hy.1) (by decide)).1

/-- `InThin` is symmetric in its first two arguments: `InThin a b z` gives `InThin b a z`, with `z` unchanged. -/
theorem pin_inThin_symm {a b z : P} (h : InThin a b z) : InThin b a z := by
  unfold InThin at *
  simp only [sqCross, dot_eq, qt0, qt1, PiLp.sub_apply] at *
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e1 : |-(a 1 - b 1) * (z 0 - b 0) + (a 0 - b 0) * (z 1 - b 1)| =
      |-(b 1 - a 1) * (z 0 - a 0) + (b 0 - a 0) * (z 1 - a 1)| := by
    rw [← abs_neg]; congr 1; ring
  rw [e1]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- The orientation of the beacon point `beacon a b n s` relative to `a` and `b` depends only on `s`: it equals `(if s then thinSin else -thinSin) * sqDot (b - a) (b - a)`. In particular the value is independent of `n`. -/
theorem pin_orient_beacon (a b : P) (n s : Bool) :
    orient a b (beacon a b n s) = (if s then thinSin else -thinSin) * sqDot (b - a) (b - a) := by
  unfold orient beacon
  cases n <;> cases s <;>
    simp only [sqCross, dot_eq, qt0, qt1, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, ite_true, ite_false, Bool.false_eq_true] <;> ring

/-- The plan when both diagonal robots 0, 2 are finished and robot 0 alone is in the hexagon. -/
theorem pin_good_fin_one {y : Config 4} (hy : LabelledClass 4 y)
    (hd : dist (y 0) (y 2) < dist (y 1) (y 3)) (hf : Finished y 0 ∧ Finished y 2)
    (t0 : InThin (y 1) (y 3) (y 0)) (t2 : ¬ InThin (y 1) (y 3) (y 2)) : PinGood y := by
  rcases pinwheel_finished_side hy hf.1 hf.2 t0 with h | h
  · refine pin_good_id hy (d := fun j => if j = 1 then vertexTarget y 1 else y j) ⟨hd, ?_⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hf)]
    exact Or.inl ⟨t0, t2, h, by simp, fun j hj => by simp [hj]⟩
  · obtain ⟨h4, hsd⟩ := pin_r13_data hy
    apply pin_good_comp pinR13
    have e0 : (y ∘ pinR13) 0 = y 0 := rfl
    have e1 : (y ∘ pinR13) 1 = y 3 := rfl
    have e2 : (y ∘ pinR13) 2 = y 2 := rfl
    have e3 : (y ∘ pinR13) 3 = y 1 := rfl
    have hf' : Finished (y ∘ pinR13) 0 ∧ Finished (y ∘ pinR13) 2 := by
      unfold Finished; rw [hsd, hsd]; exact hf
    refine pin_good_id h4 (d := fun j => if j = 1 then vertexTarget (y ∘ pinR13) 1 else (y ∘ pinR13) j)
      ⟨?_, ?_⟩
    · rw [e0, e1, e2, e3, dist_comm (y 3)]; exact hd
    rw [ite_eq_left_of_eq_true _ _ (eq_true hf')]
    refine Or.inl ⟨?_, ?_, ?_, by simp, fun j hj => by simp [hj]⟩
    · rw [e0, e1, e3]; exact pin_inThin_symm t0
    · rw [e1, e2, e3]; exact fun h' => t2 (pin_inThin_symm h')
    · rw [e0, e1, e2]; exact h

/-- When both diagonal robots 0 and 2 are finished (`hf`), the 0–2 diagonal is shorter than the 1–3 diagonal (`hd`), and `y` does not fit class 2 (`h2`), some relabelling of `y` is in class 4 with a `PinPlan` target: `PinGood y`. The case analysis on `InThin (y 1) (y 3) (y 0)` and `InThin (y 1) (y 3) (y 2)` uses `h2` when both hold and swaps 0 and 2 when only the second holds. -/
theorem pin_good_fin {y : Config 4} (hy : LabelledClass 4 y) (h2 : ¬ FitsClass 2 y)
    (hd : dist (y 0) (y 2) < dist (y 1) (y 3)) (hf : Finished y 0 ∧ Finished y 2) :
    PinGood y := by
  by_cases t0 : InThin (y 1) (y 3) (y 0) <;> by_cases t2 : InThin (y 1) (y 3) (y 2)
  · exfalso
    apply h2
    let τ : Fin 4 ≃ Fin 4 := ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩
    refine ⟨τ, t0, t2, ?_⟩
    rintro ⟨n, s, hb0, hb2⟩
    have o0 : orient (y 1) (y 3) (y 0) = (if s then thinSin else -thinSin) *
        sqDot (y 3 - y 1) (y 3 - y 1) := by
      rw [show y 0 = beacon (y 1) (y 3) n s from hb0]; exact pin_orient_beacon _ _ _ _
    have o2 : orient (y 1) (y 3) (y 2) = (if s then thinSin else -thinSin) *
        sqDot (y 3 - y 1) (y 3 - y 1) := by
      rw [show y 2 = beacon (y 1) (y 3) (!n) s from hb2]; exact pin_orient_beacon _ _ _ _
    have hn := diag_neg (sl_rot hy.1).1
    have q : orient (y 1) (y 3) (y 2) * orient (y 1) (y 3) (y 0) < 0 := hn
    rw [o0, o2] at q
    nlinarith [sq_nonneg ((if s then thinSin else -thinSin) * sqDot (y 3 - y 1) (y 3 - y 1))]
  · exact pin_good_fin_one hy hd hf t0 t2
  · obtain ⟨h4, hsd, -⟩ := pin_s02_data hy
    apply pin_good_comp pinS02
    have e0 : (y ∘ pinS02) 0 = y 2 := rfl
    have e1 : (y ∘ pinS02) 1 = y 1 := rfl
    have e2 : (y ∘ pinS02) 2 = y 0 := rfl
    have e3 : (y ∘ pinS02) 3 = y 3 := rfl
    refine pin_good_fin_one h4 ?_ ?_ ?_ ?_
    · rw [e0, e1, e2, e3, dist_comm]; exact hd
    · unfold Finished; rw [hsd, hsd]; exact ⟨hf.2, hf.1⟩
    · rw [e0, e1, e3]; exact t2
    · rw [e1, e2, e3]; exact t0
  · refine pin_good_id hy (d := fun k => if k = 1 then vertexTarget y 1 else
      if k = 3 then vertexTarget y 3 else y k) ⟨hd, ?_⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hf)]
    exact Or.inr ⟨t0, t2, by simp, by simp, fun k h1 h3 => by simp [h1, h3]⟩

/-- When not both diagonal robots 0 and 2 are finished (`hf`) and the 0–2 diagonal is shorter than the 1–3 diagonal (`hd`), some relabelling of `y` is in class 4 with a `PinPlan` target: `PinGood y`. The proof cases on blocking (`PinBlk`) and hindrance (`PinHnd`) of robots 0 and 2, swapping 0 and 2 when needed, and otherwise sends both to their vertex targets. -/
theorem pin_good_run {y : Config 4} (hy : LabelledClass 4 y)
    (hd : dist (y 0) (y 2) < dist (y 1) (y 3)) (hf : ¬ (Finished y 0 ∧ Finished y 2)) :
    PinGood y := by
  obtain ⟨h4, hsd, hp⟩ := pin_s02_data hy
  have e0 : (y ∘ pinS02) 0 = y 2 := rfl
  have e1 : (y ∘ pinS02) 1 = y 1 := rfl
  have e2 : (y ∘ pinS02) 2 = y 0 := rfl
  have e3 : (y ∘ pinS02) 3 = y 3 := rfl
  have hd' : dist ((y ∘ pinS02) 0) ((y ∘ pinS02) 2) < dist ((y ∘ pinS02) 1) ((y ∘ pinS02) 3) := by
    rw [e0, e1, e2, e3, dist_comm]; exact hd
  have hf' : ¬ (Finished (y ∘ pinS02) 0 ∧ Finished (y ∘ pinS02) 2) := by
    unfold Finished; rw [hsd, hsd]; exact fun h => hf ⟨h.2, h.1⟩
  have b0 : PinBlk (y ∘ pinS02) 0 ↔ PinBlk y 2 := pin_blk_comp pinS02 hp 0
  have b2 : PinBlk (y ∘ pinS02) 2 ↔ PinBlk y 0 := pin_blk_comp pinS02 hp 2
  have k0 : PinHnd (y ∘ pinS02) 0 ↔ PinHnd y 2 := pin_hnd_comp pinS02 hp 0
  have k2 : PinHnd (y ∘ pinS02) 2 ↔ PinHnd y 0 := pin_hnd_comp pinS02 hp 2
  -- the plan for a configuration in which robot 0 is blocked
  have blk : ∀ z : Config 4, LabelledClass 4 z → dist (z 0) (z 2) < dist (z 1) (z 3) →
      ¬ (Finished z 0 ∧ Finished z 2) → PinBlk z 0 → PinGood z := by
    intro z hz hzd hzf hb
    obtain ⟨p, hp0, hpj⟩ := hb
    refine pin_good_id hz (d := fun j => if j = 0 then p else z j) ⟨hzd, ?_⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hzf)]
    exact Or.inl ⟨p, ⟨hp0, hpj⟩, by simp, fun j hj => by simp [hj]⟩
  have hnd : ∀ z : Config 4, LabelledClass 4 z → dist (z 0) (z 2) < dist (z 1) (z 3) →
      ¬ (Finished z 0 ∧ Finished z 2) → ¬ PinBlk z 0 → ¬ PinBlk z 2 → PinHnd z 0 → PinGood z := by
    intro z hz hzd hzf hb0 hb2 hk
    obtain ⟨p, hp0, hpj⟩ := hk
    refine pin_good_id hz (d := fun j => if j = 0 then p else z j) ⟨hzd, ?_⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hzf)]
    exact Or.inr ⟨fun q => ⟨fun h => hb0 ⟨q, h⟩, fun h => hb2 ⟨q, h⟩⟩,
      Or.inl ⟨p, ⟨hp0, hpj⟩, by simp, fun j hj => by simp [hj]⟩⟩
  by_cases hb0 : PinBlk y 0
  · exact blk y hy hd hf hb0
  by_cases hb2 : PinBlk y 2
  · exact pin_good_comp pinS02 (blk _ h4 hd' hf' (b0.2 hb2))
  by_cases hk0 : PinHnd y 0
  · exact hnd y hy hd hf hb0 hb2 hk0
  by_cases hk2 : PinHnd y 2
  · exact pin_good_comp pinS02 (hnd _ h4 hd' hf' (fun h => hb2 (b0.1 h)) (fun h => hb0 (b2.1 h))
      (k0.2 hk2))
  refine pin_good_id hy (d := fun k => if k = 0 then vertexTarget y 0 else
    if k = 2 then vertexTarget y 2 else y k) ⟨hd, ?_⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false hf)]
  exact Or.inr ⟨fun q => ⟨fun h => hb0 ⟨q, h⟩, fun h => hb2 ⟨q, h⟩⟩,
    Or.inr ⟨fun q => ⟨fun h => hk0 ⟨q, h⟩, fun h => hk2 ⟨q, h⟩⟩, by simp, by simp,
      fun k h0 h2 => by simp [h0, h2]⟩⟩

theorem pin_good_of {y : Config 4} (hy : LabelledClass 4 y) (h2 : ¬ FitsClass 2 y) : PinGood y := by
  have hne := pinwheel_diag_ne hy
  rcases lt_or_gt_of_ne hne with hd | hd
  · by_cases hf : Finished y 0 ∧ Finished y 2
    · exact pin_good_fin hy h2 hd hf
    · exact pin_good_run hy hd hf
  · apply pin_good_comp pinRot
    have h4 := pin_rot_data hy
    have hd' : dist ((y ∘ pinRot) 0) ((y ∘ pinRot) 2) < dist ((y ∘ pinRot) 1) ((y ∘ pinRot) 3) := by
      show dist (y 1) (y 3) < dist (y 2) (y 0)
      rw [dist_comm (y 2)]; exact hd
    have h2' : ¬ FitsClass 2 (y ∘ pinRot) := fun ⟨e, he⟩ => h2 ⟨e.trans pinRot, he⟩
    by_cases hf : Finished (y ∘ pinRot) 0 ∧ Finished (y ∘ pinRot) 2
    · exact pin_good_fin h4 h2' hd' hf
    · exact pin_good_run h4 hd' hf

open Classical in
theorem pinwheel_plan_exists {x : Config 4} (hx : Function.Injective x)
    (h : LabelledClass 4 x) (h1 : ¬ FitsClass 1 x) (h2 : ¬ FitsClass 2 x)
    (h3 : ¬ FitsClass 3 x) :
    ∃ (e : Fin 4 ≃ Fin 4) (d : Config 4), LabelledClass 4 (x ∘ e) ∧
      (fun y d : Config 4 =>
        dist (y 0) (y 2) < dist (y 1) (y 3) ∧
        (if Finished y 0 ∧ Finished y 2 then
          (InThin (y 1) (y 3) (y 0) ∧ ¬ InThin (y 1) (y 3) (y 2) ∧
            dist (y 1) (y 0) < dist (y 1) (y 2) ∧
            (d 1 = vertexTarget y 1 ∧ ∀ j ≠ 1, d j = y j)) ∨
          (¬ InThin (y 1) (y 3) (y 0) ∧ ¬ InThin (y 1) (y 3) (y 2) ∧
            (d 1 = vertexTarget y 1 ∧ d 3 = vertexTarget y 3 ∧
              ∀ k, k ≠ 1 → k ≠ 3 → d k = y k))
        else
          (∃ p, (p ∈ pathway y 0 ∧ ∃ j k : Fin 4, j ≠ k ∧ j ≠ 0 ∧ k ≠ 0 ∧
              p ∈ segment ℝ (y j) (y k)) ∧ (d 0 = p ∧ ∀ j ≠ 0, d j = y j)) ∨
          ((∀ p, ¬ (p ∈ pathway y 0 ∧ ∃ j k : Fin 4, j ≠ k ∧ j ≠ 0 ∧ k ≠ 0 ∧
                p ∈ segment ℝ (y j) (y k)) ∧
              ¬ (p ∈ pathway y 2 ∧ ∃ j k : Fin 4, j ≠ k ∧ j ≠ 2 ∧ k ≠ 2 ∧
                p ∈ segment ℝ (y j) (y k))) ∧
            ((∃ p, (p ∈ pathway y 0 ∧ ∃ j k : Fin 4, j ≠ k ∧ j ≠ 0 ∧ k ≠ 0 ∧
                Parallel (p - y j) (y k - y j) ∧ p ∉ segment ℝ (y j) (y k)) ∧
                (d 0 = p ∧ ∀ j ≠ 0, d j = y j)) ∨
              ((∀ p, ¬ (p ∈ pathway y 0 ∧ ∃ j k : Fin 4, j ≠ k ∧ j ≠ 0 ∧ k ≠ 0 ∧
                  Parallel (p - y j) (y k - y j) ∧ p ∉ segment ℝ (y j) (y k)) ∧
                ¬ (p ∈ pathway y 2 ∧ ∃ j k : Fin 4, j ≠ k ∧ j ≠ 2 ∧ k ≠ 2 ∧
                  Parallel (p - y j) (y k - y j) ∧ p ∉ segment ℝ (y j) (y k))) ∧
                (d 0 = vertexTarget y 0 ∧ d 2 = vertexTarget y 2 ∧
                  ∀ k, k ≠ 0 → k ≠ 2 → d k = y k)))))) (x ∘ e) d :=
  pin_good_of h h2

end MobilityMatters.Survey.UniformCircleFormation.SquarePlans
