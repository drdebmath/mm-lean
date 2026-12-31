module

public import MobilityMatters.Common.Memory
public import MobilityMatters.Plane.Robots

@[expose] public section

/-!
# The lights of the plane, as light accesses

The **bridge** between the two readings of the light axis of the plane:

* the atlas reading, `MobilityMatters.Plane.LightModel` with the values `OBLOT`,
  `FSTA`, `FCOM` and `LUMI` of `MobilityMatters/Plane/Robots.lean`;
* the engine reading, `MobilityMatters.Common.LightAccess` with the values `none`,
  `own`, `others` and `both` of `MobilityMatters/Common/Memory.lean`.

The bridge is `LightAccess.ofPlane` and `LightAccess.toPlane`, together with the two
lemmas that say they are inverse to each other and the reading of the order of the
axis.  This bridge used to live in `MobilityMatters/Common/Memory.lean`; it moved
here so that the engine no longer depends on the atlas file
`MobilityMatters/Plane/Robots.lean`.  The **namespace is unchanged**: every name is
still `MobilityMatters.Common.LightAccess.…`.
-/

namespace MobilityMatters.Common

open AtlasAxis

/-! ## The relation with the light model of the plane -/

/-- The light model of the plane robots ([Das2016Lights]; [Flocchini2016Constant]),
as a light access. -/
def LightAccess.ofPlane (m : Plane.LightModel) : LightAccess :=
  match m.own, m.others with
  | false, false => .none
  | true, false => .own
  | false, true => .others
  | true, true => .both

/-- A light access, as the light model of the plane robots. -/
def LightAccess.toPlane : LightAccess → Plane.LightModel
  | .none => Plane.OBLOT
  | .own => Plane.FSTA
  | .others => Plane.FCOM
  | .both => Plane.LUMI

theorem LightAccess.toPlane_ofPlane (m : Plane.LightModel) :
    (LightAccess.ofPlane m).toPlane = m := by
  cases m with
  | mk own others =>
    cases own <;> cases others <;> rfl

theorem LightAccess.ofPlane_toPlane (a : LightAccess) : LightAccess.ofPlane a.toPlane = a := by
  cases a <;> rfl

/-- The order of the atlas on the light models of the plane is the order of the
atlas on the light accesses: `a` assumes less than `a'` when `a'` lets the robot
read everything `a` lets it read. -/
theorem LightAccess.assumesLess_iff (a a' : LightAccess) :
    AssumesLess a a' ↔ a'.toPlane.Subsumes a.toPlane := by
  cases a <;> cases a' <;> simp [AssumesLess, AtlasAxis.level, LightAccess.toPlane,
    Plane.LightModel.Subsumes, Plane.OBLOT, Plane.FSTA, Plane.FCOM, Plane.LUMI]

/-! ## The colours a robot carries -/

/-- The colours of a light model, read through the bridge: the access of the
model has a light exactly when the model has one, so the canonical measure of
the colours of a light (`Common.Lights.colours`) reads the light model of the
plane. -/
theorem Lights.colours_ofPlane (m : Plane.LightModel) (c : ℕ) :
    Lights.colours (LightAccess.ofPlane m) c = (if m.own || m.others then c else 0) := by
  cases m with
  | mk own others =>
    cases own <;> cases others <;> simp [Lights.colours, LightAccess.ofPlane]

/-- The colours of an **oblivious** light model: the model has no light at all,
and the robot carries no colour. -/
theorem Lights.colours_ofPlane_oblivious (c : ℕ) :
    Lights.colours (LightAccess.ofPlane Plane.OBLOT) c = 0 := by
  rw [Lights.colours_ofPlane]
  simp [Plane.OBLOT]

end MobilityMatters.Common
