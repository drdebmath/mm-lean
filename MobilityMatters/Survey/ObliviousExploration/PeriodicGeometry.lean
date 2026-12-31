module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.RingWholeView.System
public import MobilityMatters.Papers.Flocchini2013Ring

@[expose] public section

/-! Native full-count-view geometry for equally spaced robots.

The counting step reuses `Flocchini2013Ring.cnt_equi`, which computes the actual
cardinality of the robots on a node. No assumption about equal views is used.
Compiler and axiom audit evidence is recorded in the accompanying verification batch.
-/
namespace MobilityMatters.Survey.ObliviousExploration.PeriodicGeometry
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Papers.Flocchini2013Ring (cnt equi cnt_equi dvd_val_iff cnt_add)

/-- Equally spaced nodes; robot identities are hidden from the local view. -/
def positions (k m : ℕ) (i : Fin k) : ZMod (k * m) := (m * i.val : ℕ)

/-- Count-view at relative origin zero. -/
def view (k m : ℕ) : RingView (k * m) := ringCount (positions k m)

/-- Distinct indices occupy distinct nodes when the spacing is positive. -/
theorem positions_injective {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    Function.Injective (positions k m) := by
  letI : NeZero (k * m) := NeZero.of_pos (Nat.mul_pos hk hm)
  intro i j h
  have hi : m * i.val < k * m := by
    simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right i.isLt hm
  have hj : m * j.val < k * m := by
    simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right j.isLt hm
  have hv := congrArg ZMod.val h
  simp only [positions, ZMod.val_natCast, Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt hj] at hv
  have hv' : i.val * m = j.val * m := by
    simpa only [Nat.mul_comm] using hv
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right hm hv')

/-- Reduction modulo the spacing. Its kernel is exactly the occupied nodes. -/
def spacingReduction (k m : ℕ) : ZMod (k * m) →+* ZMod m :=
  ZMod.castHom (Dvd.intro_left k rfl) (ZMod m)

/-- Native counts are one precisely on the kernel of reduction modulo the spacing. -/
theorem ringCount_positions {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (y : ZMod (k * m)) :
    ringCount (positions k m) y =
      if spacingReduction k m y = 0 then 1 else 0 := by
  classical
  letI : NeZero (k * m) := NeZero.of_pos (Nat.mul_pos hk hm)
  have hpos : positions k m = equi k m (k * m) := by
    funext i
    exact congrArg (fun a : ℕ => (a : ZMod (k * m))) (Nat.mul_comm m i.val)
  have hcount : ringCount (positions k m) y = if m ∣ y.val then 1 else 0 := by
    change cnt (positions k m) y = if m ∣ y.val then 1 else 0
    rw [hpos]
    exact cnt_equi rfl hk hm y
  rw [hcount]
  by_cases hd : m ∣ y.val
  · have hz : spacingReduction k m y = 0 :=
      (dvd_val_iff (Dvd.intro_left k rfl) y).mp hd
    simp [hd, hz]
  · have hnz : spacingReduction k m y ≠ 0 := by
      intro hz
      exact hd ((dvd_val_iff (Dvd.intro_left k rfl) y).mpr hz)
    simp [hd, hnz]

/-- Every robot stands in the kernel of reduction modulo the spacing. -/
@[simp] theorem spacingReduction_positions (k m : ℕ) (i : Fin k) :
    spacingReduction k m (positions k m i) = 0 := by
  change ZMod.castHom (Dvd.intro_left k rfl) (ZMod m)
    ((m * i.val : ℕ) : ZMod (k * m)) = 0
  rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]

/-- Translating the query by any occupied node preserves the native count. -/
theorem ringCount_add_position {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (i : Fin k) (x : ZMod (k * m)) :
    ringCount (positions k m) (positions k m i + x) =
      ringCount (positions k m) x := by
  rw [ringCount_positions hk hm, ringCount_positions hk hm]
  simp only [map_add, spacingReduction_positions, zero_add]

/-- Reflection preserves the native count. -/
theorem ringCount_neg {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (x : ZMod (k * m)) :
    ringCount (positions k m) (-x) = ringCount (positions k m) x := by
  rw [ringCount_positions hk hm, ringCount_positions hk hm]
  simp only [map_neg, neg_eq_zero]

/-- Translating the positions translates the native counts by the same amount. -/
theorem ringCount_shift {n k : ℕ} (pos : Fin k → ZMod n) (shift y : ZMod n) :
    ringCount (fun j => pos j + shift) y = ringCount pos (y - shift) := by
  change cnt (fun j => pos j + shift) y = cnt pos (y - shift)
  exact cnt_add pos shift y

/-- Every robot has the same actual strong-multiplicity view, independently of
the common translation and of every frame chosen by the adversary. -/
theorem look_evenlySpaced (k m : ℕ) (hk : 0 < k) (hm : 0 < m)
    (shift : ZMod (k * m)) (adv : Fin k → Bool) (i : Fin k) :
    (obliviousRingSystem (k * m) k .strong).look adv
      (fun j => (positions k m j + shift, ())) i = view k m := by
  funext x
  change ringCount (fun j => positions k m j + shift)
    ((positions k m i + shift) + ringSign (k * m) (adv i) * x) =
      ringCount (positions k m) x
  rw [ringCount_shift]
  have hcancel :
      (positions k m i + shift + ringSign (k * m) (adv i) * x) - shift =
        positions k m i + ringSign (k * m) (adv i) * x := by ring
  rw [hcancel, ringCount_add_position hk hm i]
  cases h : adv i with
  | false =>
      simpa only [h, ringSign, neg_one_mul] using ringCount_neg hk hm x
  | true =>
      simp only [h, ringSign, one_mul]

end MobilityMatters.Survey.ObliviousExploration.PeriodicGeometry
