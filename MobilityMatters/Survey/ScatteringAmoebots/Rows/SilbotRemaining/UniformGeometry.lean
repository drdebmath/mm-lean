module

public import MobilityMatters.Survey.ScatteringAmoebots.Models.Silbot

@[expose] public section

/-!
| Source | Lean | Status |
| --- | --- | --- |
| #2005 uniform SILBOT candidate | `program` and its local response properties | PROVED |
| Fixed-frame isolated-pair geometry | `departureAgainstNeighbour`, `pairProjection` | PROVED |
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.SilbotUniformGeometry

open MobilityMatters.Assemble.Matter MobilityMatters.Matter

/-- The uniform local response of a lone amoebot to its single neighbour: given the port `a : ZMod 6` of the neighbour, returns the port to expand into. Ports 0,1 map to 4; 2,3 map to 0; 4,5 map to 2, so the result is always one of `a + 2`, `a + 3`, `a + 4` (see `away`). -/
def response : ZMod 6 → ZMod 6
  | 0 => 4
  | 1 => 4
  | 2 => 0
  | 3 => 0
  | 4 => 2
  | 5 => 2

/-- Whether a cell holds an amoebot head: true for `contracted` and `expanded` cells, false for every other cell (empty, hidden, etc.). -/
def isHead : Silbot.Cell → Bool
  | .contracted | .expanded => true
  | _ => false

/-- The uniform SILBOT scattering candidate. It collects the ports whose neighbouring cell is a head. With exactly one such port `a` it expands along `response a`. With exactly two ports `a < b` that are adjacent on the hexagon (`b = a + 1`, or `a = 0` and `b = 5`) it expands along `response` of the odd one of the two (`a` if `a` is odd, else `b`). In every other case (no neighbour, non-adjacent pair, or three or more) it stays. -/
def program (v : Silbot.View) : Silbot.Action :=
  let ports : List ℕ := (List.range 6).filter (fun d => isHead (v.near (d : ZMod 6)))
  match ports with
  | [a] => .expand (response (Nat.cast a))
  | [a, b] =>
    if b = a + 1 ∨ (a = 0 ∧ b = 5) then
      .expand (response (Nat.cast (if a % 2 = 1 then a else b)))
    else .stay
  | _ => .stay

/-- A view with no neighbour at all (all cells empty, nothing visible, no flags) makes `program` return `stay`. -/
theorem isolated :
    program ⟨fun _ => .empty, fun _ _ => .hidden, fun _ => false, fun _ _ => false⟩ = .stay :=
  rfl

/-- For every port `a`, a view whose only non-empty cell is a contracted neighbour at port `a` (all other fields blank) makes `program` return `expand (response a)`. -/
theorem oneNeighbour (a : ZMod 6) :
    program ⟨fun d => if d = a then .contracted else .empty, fun _ _ => .hidden,
      fun _ => false, fun _ _ => false⟩ = .expand (response a) := by
  fin_cases a <;> rfl

theorem away : ∀ a, response a = a + 2 ∨ response a = a + 3 ∨ response a = a + 4 := by decide

theorem nonReversing : ∀ a b, response b ≠ response a + 3 := by decide

theorem uniform : ∀ a, response a ≠ a + 2 := by decide

/-- Twice the dot product in the triangular lattice's axial coordinates. -/
def latticeDot (x y : Node) : ℤ :=
  2 * x.1 * y.1 + x.1 * y.2 + x.2 * y.1 + 2 * x.2 * y.2

/-- Each one-neighbour response points strictly away from its neighbour in the global frame. -/
theorem departureAgainstNeighbour (rot a : ZMod 6) (flip : Bool) :
    latticeDot (dirVec (LocalOrientation.toGlobal ⟨rot, flip⟩ a))
        (dirVec (LocalOrientation.toGlobal ⟨rot, flip⟩ (response a))) ≤ -1 := by
  revert rot a flip
  decide

/-- Moving the endpoints weakly away along their original axis does not decrease projection. -/
theorem pairProjection (axis moveLeft moveRight : Node)
    (hleft : latticeDot axis moveLeft ≤ 0) (hright : 0 ≤ latticeDot axis moveRight) :
    latticeDot axis axis ≤ latticeDot axis (axis + moveRight - moveLeft) := by
  have h : latticeDot axis (axis + moveRight - moveLeft) =
      latticeDot axis axis + latticeDot axis moveRight - latticeDot axis moveLeft := by
    simp only [latticeDot, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [h]
  omega

end MobilityMatters.Survey.ScatteringAmoebots.SilbotUniformGeometry
