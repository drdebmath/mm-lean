module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.UniformLower

@[expose] public section

/-!
# Two colours and the exact goal: what two survivors of equal colour can do

Hub task #7377 (continues #7367). Model: `ParticleModel.lean`, unchanged, with its declared
restrictions (three particles, no Δ start, "exact" means that every survivor names the black hole), and
rotations fixed for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY |
| row `obligation_lb_DiLuna2026Proximity_exact_1`, equivalent to `thm3 ∧ thm4` | - | NOT PROVED here: it needs `thm4` |
| Theorem 4 with rotations chosen anew at each look | `thm4_fresh` (`UniformLower.lean`) | STATED ONLY; no proof was attempted here |
| not in the source: the mirror lemma of `OneColourFixed.lean` for survivors of equal colour, with two colours | `twoColourExact_mirror_fails` | NEGATION PROVED, by an algorithm with two colours. What is refuted is the mirror argument for a run; a lemma that also assumes that the algorithm solves both worlds is not refuted |
| not in the source: the same lemma, any number of colours, when a particle that sees nobody walks | `twoColourExact_walker_mirror` | PROVED (CONDITIONAL: `Walks P`; `P` solves the instance; the hole is at least `R` from the boundary, `R` depends on `P`; the area is symmetric about the midpoint of the survivors; no decision is pending) |
| not in the source: for such algorithms the survivors' nodes, colours and rotations determine the hole | `twoColourExact_walker_determined` | PROVED (CONDITIONAL: `Walks P`; `P` solves both instances; same area; both holes at least `R` from the boundary) |
| what is left of Theorem 4 | `twoColourExact_left_walk`, `twoColourExact_left_stay` | STATED ONLY; together equivalent to `thm4` by `twoColourExact_thm4_iff` (PROVED) |

**No survey row is proved here, and Theorem 4 is not refuted here.**

## The mirror lemma is false with two colours

With one colour, two contracted survivors in opposite frames lose unless the hole is their midpoint
(`OneColourFixedOpp.mirror`). With two colours this fails even if the survivors have the same colour. The
algorithm is `swap`. In `world f` the start is the straight line `y = (-1,0)`, `m = (0,0)`, `z = (1,0)`, and
the hole is `(0,1)` or `(0,-1)`. For the rotations `frames f`, those of `y` and `z` are opposite, and:

1. `m` moves into the hole. Now `y` and `z` are contracted, both have colour 0, and the hole is not
   their midpoint (`pair`).
2. Both take colour 1 and expand toward the empty centre. The scheduler lets one of them in; the other
   one stays expanded behind it. This breaks the symmetry.
3. The one in the centre takes colour 0 and tests its neighbour in its own direction `1`; the other one
   follows into the centre. If the first one dies, the lone survivor names its neighbour in direction
   `4`. The frames are opposite, so this is the same node.
4. If it does not die, the two differ in colour. The one in the centre goes around to the mirror image
   of the tested node, while the other one takes its place in the centre, and dies there. Again the
   lone survivor in the centre names the neighbour in its direction `4`.

Proof: the reachable states, 111 for each hole, are listed in `tabP` and `tabM`. `checked` verifies in the
kernel that the list is closed under every event and that a rank never grows and drops at an awaited
event; fairness brings that event. So all schedules are covered. The theorem speaks about the rotations
`frames f` only: it does **not** say that `swap` solves `world f` for all rotations, or any other world.

Consequence for Theorem 4: a proof cannot use the reduction of `oneColourFixed_thm3` (leave two
survivors of equal colour in opposite frames), because such survivors can go on searching. The only
use of the second colour is that a particle that has acted looks different to the others.

## What stays true

A lone survivor does not see its own colour, so its behaviour does not depend on the palette. If it walks
when it sees nobody (`Walks`), it never solves an instance with the hole far from the boundary
(`lone_fails`): at rest and right it would stand near the hole, see nobody, and move. So after the first
death nobody else may die, two holes cannot be told apart any more, and the survivors determine the hole
(`twin_hole`). For survivors of equal colour in opposite frames the half-turn gives the mirror lemma. No
instance that such an algorithm solves is exhibited here.

`swap` is of the other kind: a particle that sees nobody stays. For these algorithms, and for survivors
of different colours, nothing is proved here.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace TwoColourExact

/-! ## The physics, in a form that can be computed -/

section Compute
variable {c : ℕ}

/-- A living particle stands on `w`. -/
def Full (s : Config c) (w : Node) : Prop := ∃ j, s.alive j = true ∧ (s.shape j).head = w

/-- A living particle uses the edge between `h` and `w`. -/
def Used (s : Config c) (h w : Node) : Prop := ∃ j, s.alive j = true ∧
  (((s.shape j).head = h ∧ (s.shape j).tail = some w) ∨ ((s.shape j).head = w ∧ (s.shape j).tail = some h))

instance (s : Config c) (w : Node) : Decidable (Full s w) := by unfold Full; infer_instance
instance (s : Config c) (h w : Node) : Decidable (Used s h w) := by unfold Used; infer_instance

/-- `Silbot.moveShape` on the living particles, computable. -/
def mvS (s : Config c) (i : Fin 3) (a : Silbot.Decision) : Silbot.Shape :=
  match (s.shape i).tail, a with
  | some w, _ => if Full s w then s.shape i else ⟨w, none⟩
  | none, .stay => s.shape i
  | none, .toward w => if (∃ d, w = (s.shape i).head + dirVec d) ∧ ¬ Used s (s.shape i).head w
      then ⟨(s.shape i).head, some w⟩ else s.shape i

theorem full_iff (s : Config c) (w : Node) : Silbot.occupiedAt s.living w ↔ Full s w := by
  simp only [Silbot.occupiedAt, Full, Config.living, Subtype.exists, exists_prop]

theorem used_iff (s : Config c) (h w : Node) : Silbot.edgeOccupied s.living h w ↔ Used s h w := by
  simp only [Silbot.edgeOccupied, Silbot.Uses, Used, Config.living, Subtype.exists, exists_prop]

theorem adj_iff (u w : Node) : lattice.Adj u w ↔ ∃ d, w = u + dirVec d := Iff.rfl

theorem mvS_eq (s : Config c) (i : Fin 3) (h : s.alive i = true) (a : Silbot.Decision) :
    Silbot.moveShape s.living ⟨i, h⟩ a = mvS s i a := by
  unfold Silbot.moveShape mvS
  simp only [full_iff, used_iff, adj_iff]
  change (match (s.shape i).tail, a with
    | some w, _ => _
    | none, .stay => _
    | none, .toward w => _) = _
  rcases (s.shape i).tail with _ | w <;> rcases a with _ | x <;> rfl

/-- `Config.act`, computable. -/
def actS (s : Config c) (hole : Node) (i : Fin 3) (a : Decided c) : Config c :=
  { shape := Function.update s.shape i (mvS s i a.2)
    colour := Function.update s.colour i (a.1.getD (s.colour i))
    alive := Function.update s.alive i (decide ((mvS s i a.2).head ≠ hole)) }

theorem actS_eq (s : Config c) (hole : Node) (i : Fin 3) (h : s.alive i = true) (a : Decided c) :
    s.act hole i h a = actS s hole i a := by
  simp only [Config.act, actS, mvS_eq]

/-- `State.step`, computable. -/
def stepS (P : Algo) (w : World) (o : Fin 3 → LocalOrientation) (s : State (P.extra + 1)) :
    Silbot.Event (Fin 3) → State (P.extra + 1)
  | .idle => s
  | .look i => if s.cfg.alive i = true ∧ s.pending i = none then
      ⟨s.cfg, Function.update s.pending i (some (decision P w.area s.cfg i (o i)))⟩ else s
  | .move i => if s.cfg.alive i = true then
      match s.pending i with
      | none => s
      | some a => ⟨actS s.cfg w.hole i a, Function.update s.pending i none⟩ else s

theorem stepS_eq (P : Algo) (w : World) (o : Fin 3 → LocalOrientation) (s : State (P.extra + 1))
    (e : Silbot.Event (Fin 3)) : s.step P w o e = stepS P w o s e := by
  cases e with
  | idle => rfl
  | look i => rfl
  | move i =>
    simp only [State.step, stepS, actS_eq, dite_eq_ite]
    split_ifs <;> rfl

end Compute

/-! ## The rule -/

/-- The movement rule. Labels are local. -/
def swapRule (v : View 2) : Option (Fin 2) × Silbot.Action :=
  if v.near 0 = .contracted 0 ∧ v.near 3 = .contracted 0 then (none, .expand 1)
  else if v.near 0 = .empty ∧ v.far 0 0 = .contracted 0 then (some 1, .expand 0)
  else if v.near 0 = .contracted 1 then (some 1, .expand 0)
  else if v.near 0 = .expanded 1 (some 3) then (some 0, .expand 1)
  else if v.near 4 = .contracted 0 then (none, .expand 2)
  else if v.near 4 = .empty ∧ v.far 4 5 = .contracted 1 then (none, .expand 4)
  else if v.near 5 = .contracted 0 then (none, .expand 0)
  else (none, .stay)

/-- A particle that sees nobody names its neighbour in direction `4`; the others name nothing. -/
def swapOut (v : View 2) : Finset (List (ZMod 6)) :=
  if (∀ d, v.near d = .empty) ∧ ∀ d e, v.far d e = .empty ∨ v.far d e = .self then {[4]} else ∅

/-- **The algorithm**, with two colours. -/
abbrev swap : Algo := ⟨1, swapRule, swapOut⟩

theorem swap_colours : swap.colours = 2 := rfl

/-- The hole next to the centre: `(0,1)`, or its mirror image `(0,-1)`. -/
def side (f : Bool) : Node := if f then (0, -1) else (0, 1)

/-- The world: a straight start in the centre of a rhombus with 25 nodes per side. -/
def world (f : Bool) : World := Fresh.line (side f)

/-- The rotations: the two ends have opposite frames; the middle particle points at the hole. -/
def frames (f : Bool) : Fin 3 → LocalOrientation :=
  ![⟨0, false⟩, ⟨if f then 3 else 0, false⟩, ⟨3, false⟩]

/-- The pending decisions that occur. -/
def pend : ℕ → Option (Decided 2)
  | 1 => some (none, .stay)
  | 2 => some (none, .toward (0, 1))
  | 3 => some (some 1, .toward (0, 0))
  | 4 => some (some 0, .toward (0, 1))
  | 5 => some (some 0, .toward (0, -1))
  | 6 => some (none, .toward (-1, 1))
  | 7 => some (none, .toward (0, 0))
  | 8 => some (none, .toward (0, -1))
  | 9 => some (none, .toward (1, -1))
  | _ => none

/-- The configurations that occur when the hole is `side false`, in the order of a run. -/
def cfgP : List (Config 2) := [
  ⟨![⟨(-1, 0), none⟩, ⟨(0, 0), none⟩, ⟨(1, 0), none⟩], ![0, 0, 0], ![true, true, true]⟩,
  ⟨![⟨(-1, 0), none⟩, ⟨(0, 0), some (0, 1)⟩, ⟨(1, 0), none⟩], ![0, 0, 0], ![true, true, true]⟩,
  ⟨![⟨(-1, 0), none⟩, ⟨(0, 1), none⟩, ⟨(1, 0), none⟩], ![0, 0, 0], ![true, false, true]⟩,
  ⟨![⟨(-1, 0), some (0, 0)⟩, ⟨(0, 1), none⟩, ⟨(1, 0), none⟩], ![1, 0, 0], ![true, false, true]⟩,
  ⟨![⟨(-1, 0), none⟩, ⟨(0, 1), none⟩, ⟨(1, 0), some (0, 0)⟩], ![0, 0, 1], ![true, false, true]⟩,
  ⟨![⟨(0, 0), none⟩, ⟨(0, 1), none⟩, ⟨(1, 0), none⟩], ![1, 0, 0], ![true, false, true]⟩,
  ⟨![⟨(-1, 0), some (0, 0)⟩, ⟨(0, 1), none⟩, ⟨(1, 0), some (0, 0)⟩], ![1, 0, 1], ![true, false, true]⟩,
  ⟨![⟨(-1, 0), none⟩, ⟨(0, 1), none⟩, ⟨(0, 0), none⟩], ![0, 0, 1], ![true, false, true]⟩,
  ⟨![⟨(0, 0), none⟩, ⟨(0, 1), none⟩, ⟨(1, 0), some (0, 0)⟩], ![1, 0, 1], ![true, false, true]⟩,
  ⟨![⟨(-1, 0), some (0, 0)⟩, ⟨(0, 1), none⟩, ⟨(0, 0), none⟩], ![1, 0, 1], ![true, false, true]⟩,
  ⟨![⟨(0, 0), some (0, 1)⟩, ⟨(0, 1), none⟩, ⟨(1, 0), some (0, 0)⟩], ![0, 0, 1], ![true, false, true]⟩,
  ⟨![⟨(-1, 0), some (0, 0)⟩, ⟨(0, 1), none⟩, ⟨(0, 0), some (0, -1)⟩], ![1, 0, 0], ![true, false, true]⟩,
  ⟨![⟨(0, 1), none⟩, ⟨(0, 1), none⟩, ⟨(1, 0), some (0, 0)⟩], ![0, 0, 1], ![false, false, true]⟩,
  ⟨![⟨(-1, 0), some (0, 0)⟩, ⟨(0, 1), none⟩, ⟨(0, -1), none⟩], ![1, 0, 0], ![true, false, true]⟩,
  ⟨![⟨(0, 1), none⟩, ⟨(0, 1), none⟩, ⟨(0, 0), none⟩], ![0, 0, 1], ![false, false, true]⟩,
  ⟨![⟨(0, 0), none⟩, ⟨(0, 1), none⟩, ⟨(0, -1), none⟩], ![1, 0, 0], ![true, false, true]⟩,
  ⟨![⟨(0, 0), some (-1, 1)⟩, ⟨(0, 1), none⟩, ⟨(0, -1), none⟩], ![1, 0, 0], ![true, false, true]⟩,
  ⟨![⟨(-1, 1), none⟩, ⟨(0, 1), none⟩, ⟨(0, -1), none⟩], ![1, 0, 0], ![true, false, true]⟩,
  ⟨![⟨(-1, 1), none⟩, ⟨(0, 1), none⟩, ⟨(0, -1), some (0, 0)⟩], ![1, 0, 0], ![true, false, true]⟩,
  ⟨![⟨(-1, 1), none⟩, ⟨(0, 1), none⟩, ⟨(0, 0), none⟩], ![1, 0, 0], ![true, false, true]⟩,
  ⟨![⟨(-1, 1), some (0, 1)⟩, ⟨(0, 1), none⟩, ⟨(0, 0), none⟩], ![1, 0, 0], ![true, false, true]⟩,
  ⟨![⟨(0, 1), none⟩, ⟨(0, 1), none⟩, ⟨(0, 0), none⟩], ![1, 0, 0], ![false, false, true]⟩]

/-- The reachable states for the hole `side false`; the columns are explained at `row`. -/
def tabP : List (List ℕ) := [
  [0,0,0,0,58,2,1,0,2,0,3,0], [0,1,0,0,58,2,1,0,4,1,5,1], [0,0,2,0,57,3,4,2,2,6,7,2],
  [0,0,0,1,58,2,5,3,7,3,3,0], [0,1,2,0,57,3,4,2,4,8,9,4], [0,1,0,1,58,2,5,3,9,5,5,1],
  [1,0,0,0,54,2,8,6,10,6,11,6], [0,0,2,1,57,3,9,7,7,11,7,2], [1,1,0,0,54,2,8,6,12,8,13,8],
  [0,1,2,1,57,3,9,7,9,13,9,4], [1,0,1,0,53,3,12,10,10,14,15,10], [1,0,0,1,54,2,13,11,15,11,11,6],
  [1,1,1,0,53,3,12,10,12,16,17,12], [1,1,0,1,54,2,13,11,17,13,13,8],
  [2,0,0,0,50,0,18,14,14,14,19,14], [1,0,1,1,53,3,17,15,15,20,15,10],
  [2,1,0,0,51,1,16,14,16,16,21,16], [1,1,1,1,53,3,17,15,17,22,17,12],
  [2,3,0,0,49,1,18,23,18,18,24,18], [2,0,0,3,50,0,24,19,19,19,19,25],
  [2,0,0,1,50,0,26,20,20,20,20,14], [2,1,0,3,51,1,21,19,21,21,21,27],
  [2,1,0,1,51,1,22,20,22,22,22,16], [3,0,0,0,46,0,28,23,23,23,29,23],
  [2,3,0,3,49,1,24,30,24,24,24,31], [4,0,0,0,46,4,27,25,25,25,32,25],
  [2,3,0,1,49,1,26,29,26,26,26,18], [4,1,0,0,46,4,27,25,27,27,33,27],
  [3,1,0,0,45,1,28,34,28,28,35,28], [3,0,0,1,46,0,35,29,29,29,29,23],
  [3,0,0,3,46,0,36,30,30,30,30,37], [4,3,0,0,46,4,31,37,31,31,38,31],
  [4,0,0,1,45,5,33,32,32,32,32,39], [4,1,0,1,45,5,33,32,33,33,33,40],
  [5,0,0,0,18,4,41,34,34,34,42,34], [3,1,0,1,45,1,35,43,35,35,35,28],
  [3,1,0,3,45,1,36,42,36,36,36,44], [6,0,0,0,42,0,44,37,37,37,45,37],
  [4,3,0,1,45,5,38,45,38,38,38,46], [7,0,0,0,42,0,46,39,39,39,47,39],
  [7,1,0,0,43,1,40,39,40,40,48,40], [5,1,0,0,18,4,41,34,41,41,49,41],
  [5,0,0,3,17,5,49,42,42,42,42,50], [5,0,0,1,19,5,51,43,43,43,43,34],
  [6,1,0,0,41,1,44,50,44,44,52,44], [6,0,0,1,42,0,52,45,45,45,45,53],
  [7,3,0,0,41,1,46,53,46,46,54,46], [7,0,0,1,42,0,54,47,47,47,47,39],
  [7,1,0,1,43,1,48,47,48,48,48,40], [5,1,0,3,17,5,49,42,49,49,49,55],
  [8,0,0,0,14,0,56,50,50,50,57,50], [5,1,0,1,19,5,51,43,51,51,51,41],
  [6,1,0,1,41,1,52,57,52,52,52,58], [9,0,0,0,38,4,58,53,53,53,59,53],
  [7,3,0,1,41,1,54,60,54,54,54,46], [8,1,0,0,15,1,55,50,55,55,61,55],
  [8,4,0,0,13,1,56,62,56,56,63,56], [8,0,0,1,14,0,63,57,57,57,57,50],
  [9,1,0,0,38,4,58,53,58,58,64,58], [9,0,0,5,37,5,64,59,59,59,59,65],
  [9,0,0,1,39,5,66,60,60,60,60,53], [8,1,0,1,15,1,61,57,61,61,61,55],
  [10,0,0,0,10,0,67,62,62,62,68,62], [8,4,0,1,13,1,63,68,63,63,63,56],
  [9,1,0,5,37,5,64,59,64,64,64,69], [11,0,0,0,34,4,69,65,65,65,70,65],
  [9,1,0,1,39,5,66,60,66,66,66,58], [10,1,0,0,9,1,67,71,67,67,72,67],
  [10,0,0,1,10,0,72,68,68,68,68,62], [11,1,0,0,34,4,69,65,69,69,73,69],
  [11,0,0,1,33,5,73,70,70,70,70,74], [12,0,0,0,6,4,71,71,71,71,75,71],
  [10,1,0,1,9,1,72,75,72,72,72,67], [11,1,0,1,33,5,73,70,73,73,73,76],
  [13,0,0,0,30,0,76,74,74,74,77,74], [12,0,0,1,5,5,75,75,75,75,75,78],
  [13,1,0,0,29,1,76,79,76,76,80,76], [13,0,0,1,30,0,80,77,77,77,77,74],
  [14,0,0,0,0,0,78,78,78,78,81,78], [15,0,0,0,26,0,82,79,79,79,83,79],
  [13,1,0,1,29,1,80,83,80,80,80,76], [14,0,0,1,0,0,81,81,81,81,81,78],
  [15,6,0,0,25,1,82,84,82,82,85,82], [15,0,0,1,26,0,85,83,83,83,83,79],
  [16,0,0,0,22,0,86,84,84,84,87,84], [15,6,0,1,25,1,85,87,85,85,85,82],
  [16,1,0,0,21,1,86,88,86,86,89,86], [16,0,0,1,22,0,89,87,87,87,87,84],
  [17,0,0,0,18,4,90,88,88,88,91,88], [16,1,0,1,21,1,89,92,89,89,89,86],
  [17,1,0,0,18,4,90,88,90,90,93,90], [17,0,0,7,17,5,93,91,91,91,91,94],
  [17,0,0,1,19,5,95,92,92,92,92,88], [17,1,0,7,17,5,93,91,93,93,93,96],
  [18,0,0,0,14,4,96,94,94,94,97,94], [17,1,0,1,19,5,95,92,95,95,95,90],
  [18,1,0,0,14,4,96,94,96,96,98,96], [18,0,0,1,13,5,98,97,97,97,97,99],
  [18,1,0,1,13,5,98,97,98,98,98,100], [19,0,0,0,10,0,101,99,99,99,102,99],
  [19,1,0,0,11,1,100,99,100,100,103,100], [19,2,0,0,9,1,101,104,101,101,105,101],
  [19,0,0,1,10,0,105,102,102,102,102,99], [19,1,0,1,11,1,103,102,103,103,103,100],
  [20,0,0,0,6,0,106,104,104,104,107,104], [19,2,0,1,9,1,105,107,105,105,105,101],
  [20,1,0,0,5,1,106,108,106,106,109,106], [20,0,0,1,6,0,109,107,107,107,107,104],
  [21,0,0,0,0,0,108,108,108,108,110,108], [20,1,0,1,5,1,109,110,109,109,109,106],
  [21,0,0,1,0,0,110,110,110,110,110,108]]

/-- The configurations that occur when the hole is `side true`, in the order of a run. -/
def cfgM : List (Config 2) := [
  ⟨![⟨(-1, 0), none⟩, ⟨(0, 0), none⟩, ⟨(1, 0), none⟩], ![0, 0, 0], ![true, true, true]⟩,
  ⟨![⟨(-1, 0), none⟩, ⟨(0, 0), some (0, -1)⟩, ⟨(1, 0), none⟩], ![0, 0, 0], ![true, true, true]⟩,
  ⟨![⟨(-1, 0), none⟩, ⟨(0, -1), none⟩, ⟨(1, 0), none⟩], ![0, 0, 0], ![true, false, true]⟩,
  ⟨![⟨(-1, 0), some (0, 0)⟩, ⟨(0, -1), none⟩, ⟨(1, 0), none⟩], ![1, 0, 0], ![true, false, true]⟩,
  ⟨![⟨(-1, 0), none⟩, ⟨(0, -1), none⟩, ⟨(1, 0), some (0, 0)⟩], ![0, 0, 1], ![true, false, true]⟩,
  ⟨![⟨(0, 0), none⟩, ⟨(0, -1), none⟩, ⟨(1, 0), none⟩], ![1, 0, 0], ![true, false, true]⟩,
  ⟨![⟨(-1, 0), some (0, 0)⟩, ⟨(0, -1), none⟩, ⟨(1, 0), some (0, 0)⟩], ![1, 0, 1], ![true, false, true]⟩,
  ⟨![⟨(-1, 0), none⟩, ⟨(0, -1), none⟩, ⟨(0, 0), none⟩], ![0, 0, 1], ![true, false, true]⟩,
  ⟨![⟨(0, 0), none⟩, ⟨(0, -1), none⟩, ⟨(1, 0), some (0, 0)⟩], ![1, 0, 1], ![true, false, true]⟩,
  ⟨![⟨(-1, 0), some (0, 0)⟩, ⟨(0, -1), none⟩, ⟨(0, 0), none⟩], ![1, 0, 1], ![true, false, true]⟩,
  ⟨![⟨(0, 0), some (0, 1)⟩, ⟨(0, -1), none⟩, ⟨(1, 0), some (0, 0)⟩], ![0, 0, 1], ![true, false, true]⟩,
  ⟨![⟨(-1, 0), some (0, 0)⟩, ⟨(0, -1), none⟩, ⟨(0, 0), some (0, -1)⟩], ![1, 0, 0], ![true, false, true]⟩,
  ⟨![⟨(0, 1), none⟩, ⟨(0, -1), none⟩, ⟨(1, 0), some (0, 0)⟩], ![0, 0, 1], ![true, false, true]⟩,
  ⟨![⟨(-1, 0), some (0, 0)⟩, ⟨(0, -1), none⟩, ⟨(0, -1), none⟩], ![1, 0, 0], ![true, false, false]⟩,
  ⟨![⟨(0, 1), none⟩, ⟨(0, -1), none⟩, ⟨(0, 0), none⟩], ![0, 0, 1], ![true, false, true]⟩,
  ⟨![⟨(0, 0), none⟩, ⟨(0, -1), none⟩, ⟨(0, -1), none⟩], ![1, 0, 0], ![true, false, false]⟩,
  ⟨![⟨(0, 1), none⟩, ⟨(0, -1), none⟩, ⟨(0, 0), some (1, -1)⟩], ![0, 0, 1], ![true, false, true]⟩,
  ⟨![⟨(0, 1), none⟩, ⟨(0, -1), none⟩, ⟨(1, -1), none⟩], ![0, 0, 1], ![true, false, true]⟩,
  ⟨![⟨(0, 1), some (0, 0)⟩, ⟨(0, -1), none⟩, ⟨(1, -1), none⟩], ![0, 0, 1], ![true, false, true]⟩,
  ⟨![⟨(0, 0), none⟩, ⟨(0, -1), none⟩, ⟨(1, -1), none⟩], ![0, 0, 1], ![true, false, true]⟩,
  ⟨![⟨(0, 0), none⟩, ⟨(0, -1), none⟩, ⟨(1, -1), some (0, -1)⟩], ![0, 0, 1], ![true, false, true]⟩,
  ⟨![⟨(0, 0), none⟩, ⟨(0, -1), none⟩, ⟨(0, -1), none⟩], ![0, 0, 1], ![true, false, false]⟩]

/-- The reachable states for the hole `side true`; the columns are explained at `row`. -/
def tabM : List (List ℕ) := [
  [0,0,0,0,58,2,1,0,2,0,3,0], [0,1,0,0,58,2,1,0,4,1,5,1], [0,0,8,0,57,3,4,2,2,6,7,2],
  [0,0,0,1,58,2,5,3,7,3,3,0], [0,1,8,0,57,3,4,2,4,8,9,4], [0,1,0,1,58,2,5,3,9,5,5,1],
  [1,0,0,0,54,2,8,6,10,6,11,6], [0,0,8,1,57,3,9,7,7,11,7,2], [1,1,0,0,54,2,8,6,12,8,13,8],
  [0,1,8,1,57,3,9,7,9,13,9,4], [1,0,1,0,53,3,12,10,10,14,15,10], [1,0,0,1,54,2,13,11,15,11,11,6],
  [1,1,1,0,53,3,12,10,12,16,17,12], [1,1,0,1,54,2,13,11,17,13,13,8],
  [2,0,0,0,50,0,18,14,14,14,19,14], [1,0,1,1,53,3,17,15,15,20,15,10],
  [2,1,0,0,51,1,16,14,16,16,21,16], [1,1,1,1,53,3,17,15,17,22,17,12],
  [2,3,0,0,49,1,18,23,18,18,24,18], [2,0,0,3,50,0,24,19,19,19,19,25],
  [2,0,0,1,50,0,26,20,20,20,20,14], [2,1,0,3,51,1,21,19,21,21,21,27],
  [2,1,0,1,51,1,22,20,22,22,22,16], [3,0,0,0,46,0,28,23,23,23,29,23],
  [2,3,0,3,49,1,24,30,24,24,24,31], [4,0,0,0,46,4,27,25,25,25,32,25],
  [2,3,0,1,49,1,26,29,26,26,26,18], [4,1,0,0,46,4,27,25,27,27,33,27],
  [3,1,0,0,45,1,28,34,28,28,35,28], [3,0,0,1,46,0,35,29,29,29,29,23],
  [3,0,0,3,46,0,36,30,30,30,30,37], [4,3,0,0,46,4,31,37,31,31,38,31],
  [4,0,0,1,45,5,33,32,32,32,32,39], [4,1,0,1,45,5,33,32,33,33,33,40],
  [5,0,0,0,42,4,41,34,34,34,42,34], [3,1,0,1,45,1,35,43,35,35,35,28],
  [3,1,0,3,45,1,36,42,36,36,36,44], [6,0,0,0,42,0,44,37,37,37,45,37],
  [4,3,0,1,45,5,38,45,38,38,38,46], [7,0,0,0,18,0,46,39,39,39,47,39],
  [7,1,0,0,19,1,40,39,40,40,48,40], [5,1,0,0,42,4,41,34,41,41,49,41],
  [5,0,0,3,41,5,49,42,42,42,42,50], [5,0,0,1,43,5,51,43,43,43,43,34],
  [6,1,0,0,41,1,44,50,44,44,52,44], [6,0,0,1,42,0,52,45,45,45,45,53],
  [7,3,0,0,17,1,46,53,46,46,54,46], [7,0,0,1,18,0,54,47,47,47,47,39],
  [7,1,0,1,19,1,48,47,48,48,48,40], [5,1,0,3,41,5,49,42,49,49,49,55],
  [8,0,0,0,38,0,56,50,50,50,57,50], [5,1,0,1,43,5,51,43,51,51,51,41],
  [6,1,0,1,41,1,52,57,52,52,52,58], [9,0,0,0,14,4,58,53,53,53,59,53],
  [7,3,0,1,17,1,54,60,54,54,54,46], [8,1,0,0,39,1,55,50,55,55,61,55],
  [8,4,0,0,37,1,56,62,56,56,63,56], [8,0,0,1,38,0,63,57,57,57,57,50],
  [9,1,0,0,14,4,58,53,58,58,64,58], [9,0,0,5,13,5,64,59,59,59,59,65],
  [9,0,0,1,15,5,66,60,60,60,60,53], [8,1,0,1,39,1,61,57,61,61,61,55],
  [10,0,0,0,34,0,67,62,62,62,68,62], [8,4,0,1,37,1,63,68,63,63,63,56],
  [9,1,0,5,13,5,64,59,64,64,64,69], [11,0,0,0,10,4,69,65,65,65,70,65],
  [9,1,0,1,15,5,66,60,66,66,66,58], [10,1,0,0,33,1,67,71,67,67,72,67],
  [10,0,0,1,34,0,72,68,68,68,68,62], [11,1,0,0,10,4,69,65,69,69,73,69],
  [11,0,0,1,9,5,73,70,70,70,70,74], [12,0,0,0,30,4,75,71,71,71,76,71],
  [10,1,0,1,33,1,72,76,72,72,72,67], [11,1,0,1,9,5,73,70,73,73,73,77],
  [13,0,0,0,6,0,77,74,74,74,74,74], [12,1,0,0,30,4,75,71,75,75,78,75],
  [12,0,0,1,29,5,78,76,76,76,76,79], [13,1,0,0,5,1,77,80,77,77,77,77],
  [12,1,0,1,29,5,78,76,78,78,78,81], [14,0,0,0,26,4,81,79,79,79,82,79],
  [15,0,0,0,0,0,83,80,80,80,80,80], [14,1,0,0,26,4,81,79,81,81,84,81],
  [14,0,0,9,25,5,84,82,82,82,82,85], [15,1,0,0,0,1,83,80,83,83,83,83],
  [14,1,0,9,25,5,84,82,84,84,84,86], [16,0,0,0,22,4,86,85,85,85,87,85],
  [16,1,0,0,22,4,86,85,86,86,88,86], [16,0,0,1,21,5,88,87,87,87,87,89],
  [16,1,0,1,21,5,88,87,88,88,88,90], [17,0,0,0,18,0,91,89,89,89,92,89],
  [17,1,0,0,19,1,90,89,90,90,93,90], [17,7,0,0,17,1,91,94,91,91,95,91],
  [17,0,0,1,18,0,95,92,92,92,92,89], [17,1,0,1,19,1,93,92,93,93,93,90],
  [18,0,0,0,14,0,96,94,94,94,97,94], [17,7,0,1,17,1,95,97,95,95,95,91],
  [18,1,0,0,13,1,96,98,96,96,99,96], [18,0,0,1,14,0,99,97,97,97,97,94],
  [19,0,0,0,10,4,100,98,98,98,101,98], [18,1,0,1,13,1,99,102,99,99,99,96],
  [19,1,0,0,10,4,100,98,100,100,103,100], [19,0,0,8,9,5,103,101,101,101,101,104],
  [19,0,0,1,11,5,105,102,102,102,102,98], [19,1,0,8,9,5,103,101,103,103,103,106],
  [20,0,0,0,6,4,106,104,104,104,107,104], [19,1,0,1,11,5,105,102,105,105,105,100],
  [20,1,0,0,6,4,106,104,106,106,108,106], [20,0,0,1,5,5,108,107,107,107,107,109],
  [20,1,0,1,5,5,108,107,108,108,108,110], [21,0,0,0,0,0,110,109,109,109,109,109],
  [21,1,0,0,0,1,110,109,110,110,110,110]]

/-- Row `k` of a table: the number of the configuration, the three pending decisions, the rank, the
awaited event, and the rows after the events `look 0`, `move 0`, `look 1`, `move 1`, `look 2`, `move 2`. -/
def row (f : Bool) (k : ℕ) : List ℕ := (if f then tabM else tabP).getD k []

/-- The number of the configuration of row `k`. -/
def cix (f : Bool) (k : ℕ) : ℕ := (row f k).getD 0 0

/-- The rank of row `k`: it never grows, and it is `0` when the run is over. -/
def rk (f : Bool) (k : ℕ) : ℕ := (row f k).getD 4 0

/-- The configuration of row `k`. -/
def cfgAt (f : Bool) (k : ℕ) : Config 2 :=
  (if f then cfgM else cfgP).getD (cix f k) ⟨fun _ => ⟨0, none⟩, fun _ => 0, fun _ => false⟩

/-- The state of row `k`. -/
def stAt (f : Bool) (k : ℕ) : State 2 :=
  ⟨cfgAt f k, fun i => pend ((row f k).getD (1 + i.val) 0)⟩

/-- The number of an event. -/
def evNo : Silbot.Event (Fin 3) → ℕ
  | .idle => 6
  | .look i => 2 * i.val
  | .move i => 2 * i.val + 1

/-- The event with number `n < 6`. -/
def evOf (n : Fin 6) : Silbot.Event (Fin 3) :=
  if n.val % 2 = 0 then .look ⟨n.val / 2, by omega⟩ else .move ⟨n.val / 2, by omega⟩

/-- The row after an event. -/
def nxt (f : Bool) (k : ℕ) (e : Silbot.Event (Fin 3)) : ℕ := (row f k).getD (6 + evNo e) k

/-- Two configurations agree, field by field. -/
def SameC (s t : Config 2) : Prop :=
  ∀ i, s.shape i = t.shape i ∧ s.colour i = t.colour i ∧ s.alive i = t.alive i

instance (s t : Config 2) : Decidable (SameC s t) := by unfold SameC; infer_instance

theorem SameC.eq {s t : Config 2} (h : SameC s t) : s = t := by
  obtain ⟨a, b, c⟩ := s
  obtain ⟨a', b', c'⟩ := t
  have h1 : a = a' := funext fun i => (h i).1
  have h2 : b = b' := funext fun i => (h i).2.1
  have h3 : c = c' := funext fun i => (h i).2.2
  rw [h1, h2, h3]

/-- What is checked for the row `k` and the event with number `n`. -/
def Checked (f : Bool) (k : ℕ) (n : Fin 6) : Prop :=
  nxt f k (evOf n) < 111 ∧
  (SameC (stepS swap (world f) (frames f) (stAt f k) (evOf n)).cfg (cfgAt f (nxt f k (evOf n))) ∧
    ∀ i, (stepS swap (world f) (frames f) (stAt f k) (evOf n)).pending i =
      (stAt f (nxt f k (evOf n))).pending i) ∧
  rk f (nxt f k (evOf n)) ≤ rk f k ∧
  (rk f k ≠ 0 → n.val = (row f k).getD 5 0 → rk f (nxt f k (evOf n)) < rk f k) ∧
  (rk f k ≠ 0 → rk f (nxt f k (evOf n)) = rk f k →
    (row f (nxt f k (evOf n))).getD 5 0 = (row f k).getD 5 0) ∧
  (rk f k = 0 → cix f (nxt f k (evOf n)) = cix f k) ∧
  (cix f k < 2 → cix f (nxt f k (evOf n)) ≤ 2)

instance (f : Bool) (k : ℕ) (n : Fin 6) : Decidable (Checked f k n) := by unfold Checked; infer_instance

set_option maxRecDepth 4000 in
theorem checked : ∀ f, ∀ k < 111, ∀ n, Checked f k n := by decide +kernel

/-- In the last rows somebody is alive and every survivor names the hole. -/
theorem final : ∀ f, ∀ k < 111, rk f k = 0 → 2 ≤ cix f k ∧ (∃ i, (cfgAt f k).alive i = true) ∧
    ∀ i, (cfgAt f k).alive i = true →
      candidates swap (world f).area (cfgAt f k) i (frames f i) = {(world f).hole} := by
  decide +kernel

theorem awaited : ∀ f, ∀ k < 111, (row f k).getD 5 0 < 6 := by decide +kernel

theorem evOf_evNo (e : Silbot.Event (Fin 3)) : e = .idle ∨ ∃ n, e = evOf n := by
  cases e with
  | idle => exact Or.inl rfl
  | look i => right; fin_cases i; exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨4, rfl⟩]
  | move i => right; fin_cases i; exacts [⟨1, rfl⟩, ⟨3, rfl⟩, ⟨5, rfl⟩]

theorem step_row (f : Bool) {k : ℕ} (hk : k < 111) (e : Silbot.Event (Fin 3)) :
    nxt f k e < 111 ∧ (stAt f k).step swap (world f) (frames f) e = stAt f (nxt f k e) := by
  rcases evOf_evNo e with rfl | ⟨n, rfl⟩
  · have hl : ∀ f, ∀ k < 111, nxt f k .idle = k := by decide +kernel
    rw [hl f k hk]
    exact ⟨hk, rfl⟩
  · obtain ⟨h1, ⟨h2, h3⟩, -⟩ := checked f k hk n
    refine ⟨h1, ?_⟩
    refine (stepS_eq swap (world f) (frames f) (stAt f k) (evOf n)).trans ?_
    have hc := h2.eq
    have hp := funext h3
    generalize hS : stepS swap (world f) (frames f) (stAt f k) (evOf n) = S at hc hp ⊢
    obtain ⟨a, b⟩ := S
    simp only at hc hp
    rw [hc, hp]
    rfl

/-- The row of the state at time `t`. -/
def at' (f : Bool) (ev : ℕ → Silbot.Event (Fin 3)) : ℕ → ℕ
  | 0 => 0
  | t + 1 => nxt f (at' f ev t) (ev t)

theorem states_row (f : Bool) {r : Silbot.Run (Fin 3)} (ho : r.orient = frames f) (t : ℕ) :
    at' f r.ev t < 111 ∧ states swap (world f) r t = stAt f (at' f r.ev t) := by
  induction t with
  | zero =>
    refine ⟨Nat.succ_pos _, ?_⟩
    have h1 : ∀ f, SameC (initial swap (world f)).cfg (cfgAt f 0) ∧
        ∀ i, (initial swap (world f)).pending i = (stAt f 0).pending i := by decide +kernel
    exact congrArg₂ State.mk (h1 f).1.eq (funext (h1 f).2)
  | succ t ih =>
    have h := step_row f ih.1 (r.ev t)
    refine ⟨h.1, ?_⟩
    simp only [states, ih.2, ho]
    exact h.2

/-- While the rank stays the same the same event is awaited; when it comes the rank drops. -/
theorem drop (f : Bool) {r : Silbot.Run (Fin 3)} (ho : r.orient = frames f) (hf : Silbot.Fair r) (t : ℕ)
    (h0 : rk f (at' f r.ev t) ≠ 0) : ∃ u, rk f (at' f r.ev u) < rk f (at' f r.ev t) := by
  by_contra hcon
  push Not at hcon
  have key : ∀ n, rk f (at' f r.ev (t + n)) = rk f (at' f r.ev t) ∧
      (row f (at' f r.ev (t + n))).getD 5 0 = (row f (at' f r.ev t)).getD 5 0 := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      have hlt := (states_row f ho (t + n)).1
      have hge := hcon (t + (n + 1))
      have hs : at' f r.ev (t + (n + 1)) = nxt f (at' f r.ev (t + n)) (r.ev (t + n)) := rfl
      rw [hs] at hge ⊢
      rcases evOf_evNo (r.ev (t + n)) with he | ⟨m, he⟩
      · have hl : ∀ f, ∀ k < 111, nxt f k .idle = k := by decide +kernel
        rw [he, hl f _ hlt]
        exact ih
      · rw [he] at hge ⊢
        obtain ⟨-, -, c1, -, c3, -⟩ := checked f _ hlt m
        have e1 : rk f (nxt f (at' f r.ev (t + n)) (evOf m)) = rk f (at' f r.ev (t + n)) :=
          le_antisymm c1 (by rw [ih.1]; exact hge)
        exact ⟨e1.trans ih.1, (c3 (by rw [ih.1]; exact h0) e1).trans ih.2⟩
  have hb := awaited f _ (states_row f ho t).1
  obtain ⟨u, hu, he⟩ : ∃ u ≥ t, r.ev u = evOf ⟨_, hb⟩ := by
    unfold evOf
    split_ifs
    · exact (hf _ t).1
    · exact (hf _ t).2
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hu
  have hlt := (states_row f ho (t + n)).1
  obtain ⟨-, -, -, c2, -⟩ := checked f _ hlt ⟨_, hb⟩
  have := c2 (by rw [(key n).1]; exact h0) (key n).2.symm
  have h2 := hcon (t + n + 1)
  have hs : at' f r.ev (t + n + 1) = nxt f (at' f r.ev (t + n)) (r.ev (t + n)) := rfl
  rw [hs, he] at h2
  rw [(key n).1] at this
  omega

theorem run_over (f : Bool) {r : Silbot.Run (Fin 3)} (ho : r.orient = frames f) (hf : Silbot.Fair r) :
    ∃ t, rk f (at' f r.ev t) = 0 := by
  have : ∀ n t, rk f (at' f r.ev t) ≤ n → ∃ t, rk f (at' f r.ev t) = 0 := by
    intro n
    induction n with
    | zero => exact fun t h => ⟨t, by omega⟩
    | succ n ih =>
      intro t h
      by_cases h0 : rk f (at' f r.ev t) = 0
      · exact ⟨t, h0⟩
      · obtain ⟨u, hu⟩ := drop f ho hf t h0
        exact ih u (by omega)
  exact this _ 0 le_rfl

/-- After the first death: the ends stand contracted at `(-1,0)` and `(1,0)`, both of the start colour. -/
def pair (f : Bool) : Config 2 :=
  ⟨![⟨(-1, 0), none⟩, ⟨side f, none⟩, ⟨(1, 0), none⟩], fun _ => 0, ![true, false, true]⟩

theorem idle_row : ∀ f, ∀ k < 111, nxt f k .idle = k := by decide +kernel

/-- Every run passes through `pair`. -/
theorem through_pair (f : Bool) {r : Silbot.Run (Fin 3)} (ho : r.orient = frames f)
    (hf : Silbot.Fair r) : ∃ t, (states swap (world f) r t).cfg = pair f := by
  classical
  obtain ⟨T, hT⟩ := run_over f ho hf
  have hex : ∃ t, 2 ≤ cix f (at' f r.ev t) := ⟨T, (final f _ (states_row f ho T).1 hT).1⟩
  have h2 := Nat.find_spec hex
  have hmin := fun m => Nat.find_min hex (m := m)
  generalize Nat.find hex = u at h2 hmin
  cases u with
  | zero =>
    have : ∀ f, cix f 0 < 2 := by decide
    exact absurd h2 (not_le.2 (this f))
  | succ u =>
    have hl := (states_row f ho u).1
    have h3 := hmin u (Nat.lt_succ_self u)
    have hs : at' f r.ev (u + 1) = nxt f (at' f r.ev u) (r.ev u) := rfl
    have hle : cix f (at' f r.ev (u + 1)) ≤ 2 := by
      rw [hs]
      rcases evOf_evNo (r.ev u) with he | ⟨m, he⟩
      · rw [he, idle_row f _ hl]; omega
      · rw [he]; exact (checked f _ hl m).2.2.2.2.2.2 (by omega)
    have hp : ∀ f, ∀ k < 111, cix f k = 2 → SameC (cfgAt f k) (pair f) := by decide +kernel
    refine ⟨u + 1, ?_⟩
    rw [(states_row f ho (u + 1)).2]
    exact (hp f _ (states_row f ho (u + 1)).1 (by omega)).eq

theorem solved (f : Bool) {r : Silbot.Run (Fin 3)} (ho : r.orient = frames f) (hf : Silbot.Fair r) :
    ∃ t, SolvedFrom .exact swap (world f) r t := by
  obtain ⟨T, hT⟩ := run_over f ho hf
  have hl := (states_row f ho T).1
  have hfin := final f _ hl hT
  have hst : ∀ n, rk f (at' f r.ev (T + n)) = 0 ∧
      cix f (at' f r.ev (T + n)) = cix f (at' f r.ev T) := by
    intro n
    induction n with
    | zero => exact ⟨hT, rfl⟩
    | succ n ih =>
      have hl := (states_row f ho (T + n)).1
      have hs : at' f r.ev (T + (n + 1)) = nxt f (at' f r.ev (T + n)) (r.ev (T + n)) := rfl
      rw [hs]
      rcases evOf_evNo (r.ev (T + n)) with he | ⟨m, he⟩
      · rw [he, idle_row f _ hl]; exact ih
      · rw [he]
        obtain ⟨-, -, c1, -, -, c4, -⟩ := checked f _ hl m
        exact ⟨by omega, (c4 ih.1).trans ih.2⟩
  refine ⟨T, ?_, ?_, ?_⟩
  · rw [(states_row f ho T).2]; exact hfin.2.1
  · intro u hu
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hu
    rw [(states_row f ho T).2, (states_row f ho (T + n)).2]
    simp only [stAt, cfgAt, (hst n).2]
  · intro i hi
    rw [(states_row f ho T).2] at hi ⊢
    rw [ho]
    exact hfin.2.2 i hi

end TwoColourExact

/-- **The mirror lemma is false with two colours.** In an admitted world, with opposite rotations for the
particles `0` and `2`, every admissible run of `swap` leaves these two as contracted survivors of the same
colour, with the hole not at their midpoint, and is nevertheless solved. This is about the rotations
`frames f` only. -/
theorem twoColourExact_mirror_fails (f : Bool) :
    TwoColourExact.swap.colours = 2 ∧ (TwoColourExact.world f).Admitted ∧
    ((TwoColourExact.frames f 2).rot = (TwoColourExact.frames f 0).rot + 3) ∧
    (TwoColourExact.world f).hole + (TwoColourExact.world f).hole ≠ (-1, 0) + (1, 0) ∧
    ∀ r, Admissible TwoColourExact.swap (TwoColourExact.world f) r →
      r.orient = TwoColourExact.frames f →
      (∃ t, (states TwoColourExact.swap (TwoColourExact.world f) r t).cfg = TwoColourExact.pair f) ∧
      ∃ t, SolvedFrom .exact TwoColourExact.swap (TwoColourExact.world f) r t := by
  refine ⟨rfl, ?_, by cases f <;> decide, by cases f <;> decide, fun r hr ho =>
    ⟨TwoColourExact.through_pair f ho hr.2.2, TwoColourExact.solved f ho hr.2.2⟩⟩
  have hf : ∀ f, Fresh.Free (TwoColourExact.side f) := by decide
  exact line_admitted (hf f)

namespace TwoColourExact

/-! ## When a particle that sees nobody walks: any number of colours -/

section Walkers
variable {c : ℕ}

/-- The view of a particle that sees nobody and no boundary. It does not show the particle's colour. -/
def seesNobody (c : ℕ) : View c :=
  ⟨fun _ => .empty, fun d e => if dirVec d + dirVec e = 0 then .self else .empty, none⟩

/-- A particle that sees nobody and no boundary expands. -/
def Walks (P : Algo) : Prop := ∃ d, (P.rule (seesNobody _)).2 = .expand d

theorem walks_or (P : Algo) : Walks P ∨ (P.rule (seesNobody _)).2 = .stay := by
  unfold Walks
  cases (P.rule (seesNobody _)).2 with
  | stay => exact Or.inr rfl
  | expand d => exact Or.inl ⟨d, rfl⟩

/-- Living particles stand on different nodes, and an expanded one points at a neighbour. -/
structure Sound (s : Config c) : Prop where
  apart : ∀ i j, s.alive i = true → s.alive j = true → (s.shape i).head = (s.shape j).head → i = j
  next : ∀ i w, (s.shape i).tail = some w → ∃ d, w = (s.shape i).head + dirVec d

theorem Sound.act {s : Config c} (h : Sound s) (b : Node) {i : Fin 3} (hi : s.alive i = true)
    (a : Decided c) : Sound (actS s b i a) := by
  have hm : ((mvS s i a.2).head = (s.shape i).head ∨ ¬ Full s (mvS s i a.2).head) ∧
      ∀ w, (mvS s i a.2).tail = some w → ∃ d, w = (mvS s i a.2).head + dirVec d := by
    have hn := h.next i
    unfold mvS
    rcases hS : (s.shape i) with ⟨p, _ | w⟩ <;> rw [hS] at hn <;> rcases a.2 with _ | x
    · simp
    · simp only
      split_ifs with hc
      · refine ⟨Or.inl rfl, ?_⟩
        rintro w hw
        cases hw
        exact hc.1
      · simp
    · simp only
      split_ifs with hc
      · exact ⟨Or.inl rfl, hn⟩
      · exact ⟨Or.inr hc, fun _ h => nomatch h⟩
    · simp only
      split_ifs with hc
      · exact ⟨Or.inl rfl, hn⟩
      · exact ⟨Or.inr hc, fun _ h => nomatch h⟩
  have live : ∀ j, j ≠ i → s.alive j = true → s.alive i = true →
      (s.shape j).head ≠ (mvS s i a.2).head := by
    intro j hj ha hi he
    rcases hm.1 with h1 | h1
    · exact hj (h.apart j i ha hi (he.trans h1))
    · exact h1 ⟨j, ha, he⟩
  constructor
  · intro x y hx hy he
    simp only [actS] at hx hy he
    by_cases h1 : x = i <;> by_cases h2 : y = i
    · rw [h1, h2]
    · subst h1
      simp only [Function.update_self, Function.update_of_ne h2] at hx hy he
      exact absurd he.symm (live y h2 hy hi)
    · subst h2
      simp only [Function.update_self, Function.update_of_ne h1] at hx hy he
      exact absurd he (live x h1 hx hi)
    · simp only [Function.update_of_ne h1, Function.update_of_ne h2] at hx hy he
      exact h.apart x y hx hy he
  · intro x w hw
    simp only [actS] at hw ⊢
    by_cases h1 : x = i
    · subst h1; simp only [Function.update_self] at hw ⊢; exact hm.2 w hw
    · simp only [Function.update_of_ne h1] at hw ⊢; exact h.next x w hw

theorem Sound.step {P : Algo} {w : World} {o : Fin 3 → LocalOrientation} {s : State (P.extra + 1)}
    (h : Sound s.cfg) (e : Silbot.Event (Fin 3)) : Sound (stepS P w o s e).cfg := by
  cases e with
  | idle => exact h
  | look i => simp only [stepS]; split_ifs <;> exact h
  | move i =>
    simp only [stepS]
    split_ifs with hi
    · cases s.pending i with
      | none => exact h
      | some a => exact h.act _ hi a
    · exact h

theorem states_succ (P : Algo) (w : World) (r : Silbot.Run (Fin 3)) (t : ℕ) :
    states P w r (t + 1) = stepS P w r.orient (states P w r t) (r.ev t) := stepS_eq P w r.orient _ _

theorem sound_states {P : Algo} {w : World} (hw : Function.Injective w.start) (r : Silbot.Run (Fin 3))
    (t : ℕ) : Sound (states P w r t).cfg := by
  induction t with
  | zero => exact ⟨fun i j _ _ h => hw h, fun i w h => nomatch h⟩
  | succ t ih => rw [states_succ]; exact ih.step _

/-- The dead stay dead. -/
theorem alive_step {P : Algo} {w : World} {o : Fin 3 → LocalOrientation} {s : State (P.extra + 1)}
    {e : Silbot.Event (Fin 3)} {i : Fin 3} (h : (stepS P w o s e).cfg.alive i = true) :
    s.cfg.alive i = true := by
  cases e with
  | idle => exact h
  | look j => simp only [stepS] at h; split_ifs at h <;> exact h
  | move j =>
    simp only [stepS] at h
    split_ifs at h with hj
    · by_cases hij : i = j
      · rw [hij]; exact hj
      · cases hp : s.pending j with
        | none => rw [hp] at h; exact h
        | some a => rw [hp] at h; simpa only [actS, Function.update_of_ne hij] using h
    · exact h

theorem alive_back {P : Algo} {w : World} {r : Silbot.Run (Fin 3)} {t : ℕ} {i : Fin 3} (n : ℕ)
    (h : (states P w r (t + n)).cfg.alive i = true) : (states P w r t).cfg.alive i = true := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply ih
    have h' : (states P w r (t + n + 1)).cfg.alive i = true := h
    rw [states_succ] at h'
    exact alive_step h'

/-! ### One survivor -/

theorem at_some {s : Config c} (h : Sound s) {j : Fin 3} (hj : s.alive j = true) :
    s.at (s.shape j).head = some j := by
  unfold Config.at
  cases hf : [0, 1, 2].find? fun k => s.alive k && decide ((s.shape k).head = (s.shape j).head) with
  | none =>
    have := List.find?_eq_none.1 hf j (by fin_cases j <;> simp)
    simp [hj] at this
  | some k =>
    have := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    rw [h.apart k j this.1 hj this.2]

theorem at_none {s : Config c} {x : Node} (h : ∀ j, s.alive j = true → (s.shape j).head ≠ x) :
    s.at x = none := by
  unfold Config.at
  refine List.find?_eq_none.2 fun j _ hj => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
  exact h j hj.1 hj.2

theorem look_alone {A : Area} {s : Config c} {i : Fin 3} (only : ∀ j, s.alive j = true → j = i)
    (ht : (s.shape i).tail = none) (hA : ∀ x, Fresh.Box 2 (x - (s.shape i).head) → A.Has x) (k : ZMod 6) :
    look A s i ⟨k, false⟩ = seesNobody c := by
  have hn : ∀ x, x ≠ (s.shape i).head → s.at x = none := fun x hx =>
    at_none fun j hj he => hx (by rw [← he, only j hj])
  have b1 : ∀ d, Fresh.Box 1 (dirVec d) := fun d => Fresh.dirVec_le d
  have h1 : ∀ d, A.Has ((s.shape i).head + dirVec (k + d)) := fun d =>
    hA _ (by rw [add_sub_cancel_left]; exact (b1 _).mono (by norm_num))
  have h2 : ∀ d e, A.Has ((s.shape i).head + dirVec (k + d) + dirVec (k + e)) := fun d e =>
    hA _ (by rw [add_assoc, add_sub_cancel_left]; exact (b1 _).add _)
  unfold look seesNobody
  simp only [LocalOrientation.toGlobal, Bool.false_eq_true, ↓reduceIte, View.mk.injEq]
  refine ⟨funext fun d => ?_, funext fun d => funext fun e => ?_, by rw [ht]; rfl⟩
  · have hx : (s.shape i).head + dirVec (k + d) ≠ (s.shape i).head := fun h =>
      Fresh.dirVec_ne _ (by simpa using h)
    simp only [cell, h1 d, not_true_eq_false, ↓reduceIte, hx, hn _ hx]
  · by_cases h0 : dirVec d + dirVec e = 0
    · have hx : (s.shape i).head + dirVec (k + d) + dirVec (k + e) = (s.shape i).head := by
        rw [add_assoc, (Fresh.rot_zero k d e).2 h0, add_zero]
      have := h2 d e
      simp only [cell, this, not_true_eq_false, ↓reduceIte, h0]
      rw [ite_eq_left hx]
    · have hx : (s.shape i).head + dirVec (k + d) + dirVec (k + e) ≠ (s.shape i).head := fun h =>
        h0 ((Fresh.rot_zero k d e).1 (by rw [add_assoc] at h; simpa using h))
      simp only [cell, h2 d e, not_true_eq_false, ↓reduceIte, hx, hn _ hx, h0]

/-- A path of length `n` leads at most `n` away in each coordinate. -/
theorem walk_box (k : ZMod 6) (l : List (ZMod 6)) : Fresh.Box (l.length : ℤ) (Fresh.disp k l) := by
  induction l with
  | nil => simp [Fresh.disp, Fresh.Box]
  | cons d l ih =>
    have e : Fresh.disp k (d :: l) = dirVec (k + d) + Fresh.disp k l := by simp [Fresh.disp]
    have := Fresh.dirVec_le (k + d)
    rw [e]
    simp only [Fresh.Box, Prod.fst_add, Prod.snd_add, List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
    omega

/-- A pending decision waits for the next move of its particle. -/
theorem waits {P : Algo} {w : World} {r : Silbot.Run (Fin 3)} {i : Fin 3} {u : ℕ}
    {a : Decided (P.extra + 1)} (h : (states P w r u).pending i = some a) (n : ℕ)
    (hn : ∀ m < n, r.ev (u + m) ≠ .move i) : (states P w r (u + n)).pending i = some a := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have h1 := ih fun m hm => hn m (by omega)
    have h2 := hn n (by omega)
    change (states P w r (u + n + 1)).pending i = some a
    rw [states_succ]
    cases he : r.ev (u + n) with
    | idle => exact h1
    | look j =>
      simp only [stepS]
      split_ifs with hj
      · have : i ≠ j := by rintro rfl; rw [h1] at hj; exact nomatch hj.2
        simpa only [Function.update_of_ne this] using h1
      · exact h1
    | move j =>
      have hij : i ≠ j := by rintro rfl; exact h2 he
      simp only [stepS]
      split_ifs
      · cases (states P w r (u + n)).pending j with
        | none => exact h1
        | some a => simpa only [Function.update_of_ne hij] using h1
      · exact h1

/-- **A lone survivor never solves the instance** when a particle that sees nobody walks and the hole
is far from the boundary: it would have to be at rest near the hole, where it sees nobody. -/
theorem lone_fails {P : Algo} {R : ℕ} (hW : Walks P) (hR : ∀ v, ∀ l ∈ P.out v, l.length ≤ R) {w : World}
    (hd : ∀ x, Fresh.Box (R + 2 : ℕ) (x - w.hole) → w.area.Has x) (hw : Function.Injective w.start)
    {r : Silbot.Run (Fin 3)} (hr : Admissible P w r) {t : ℕ} (h : SolvedFrom .exact P w r t) {i : Fin 3}
    (hi : (states P w r t).cfg.alive i = true)
    (only : ∀ j, (states P w r t).cfg.alive j = true → j = i) : False := by
  obtain ⟨-, hc, hg⟩ := h
  have hs := sound_states (P := P) hw r t
  have hgi := hg i hi
  have ho : r.orient i = ⟨(r.orient i).rot, false⟩ := by
    rw [← hr.1 i]
  generalize hC : (states P w r t).cfg = C at *
  -- a move executed at rest does not change the shape
  have hrest : ∀ u ≥ t, ∀ a, (states P w r u).pending i = some a → r.ev u = .move i →
      mvS C i a.2 = C.shape i := by
    intro u hu a hp he
    have h1 := hc (u + 1) (by omega)
    rw [states_succ, he] at h1
    simp only [stepS, hc u hu, hi, ↓reduceIte, hp] at h1
    have := congrFun (congrArg Config.shape h1) i
    simpa only [actS, Function.update_self] using this
  cases ht : (C.shape i).tail with
  | some x =>
    obtain ⟨u, hu, he⟩ := (hr.2.2 i t).2
    have hp := (hr.2.1 u i (by rw [hc u hu]; exact hi)).2 he
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hp
    have h1 := hrest u hu a ha he
    unfold mvS at h1
    simp only [ht] at h1
    split_ifs at h1 with hf
    · obtain ⟨j, hj, hh⟩ := hf
      rw [only j hj] at hh
      obtain ⟨d, hd'⟩ := hs.next i x ht
      rw [hh] at hd'
      exact Fresh.dirVec_ne d (by simpa using hd'.symm)
    · rw [← h1] at ht
      exact nomatch ht
  | none =>
    obtain ⟨u, hu, he⟩ := (hr.2.2 i t).1
    have hp := (hr.2.1 u i (by rw [hc u hu]; exact hi)).1 he
    have hdec : (states P w r (u + 1)).pending i = some (decision P w.area C i (r.orient i)) := by
      rw [states_succ, he]
      simp only [stepS, hc u hu, hi, hp, and_self, ↓reduceIte, Function.update_self]
    have hex : ∃ n, r.ev (u + 1 + n) = .move i := by
      obtain ⟨v, hv, h⟩ := (hr.2.2 i (u + 1)).2
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hv
      exact ⟨n, h⟩
    classical
    have hv := waits hdec (Nat.find hex) fun m hm => Nat.find_min hex hm
    have h1 := hrest _ (by omega) _ hv (Nat.find_spec hex)
    -- the survivor stands near the hole
    have hnear : ∀ x, Fresh.Box 2 (x - (C.shape i).head) → w.area.Has x := by
      intro x hx
      apply hd
      have hm : w.hole ∈ candidates P w.area C i (r.orient i) := by
        rw [show candidates P w.area C i (r.orient i) = {w.hole} from hgi]; exact Finset.mem_singleton_self _
      obtain ⟨l, hl, hwl⟩ := Finset.mem_image.1 hm
      rw [ho, Fresh.walk_eq] at hwl
      have hb := walk_box (r.orient i).rot l
      have hlen := hR _ l hl
      rw [← hwl]
      simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at hx hb ⊢
      push_cast
      omega
    obtain ⟨d, hd'⟩ := hW
    rw [ho] at h1
    simp only [decision, ht, ↓reduceIte, look_alone only ht hnear, hd', resolve] at h1
    have hin : w.area.Has ((C.shape i).head + dirVec ((r.orient i).rot + d)) := by
      apply hnear
      rw [add_sub_cancel_left]
      exact Fresh.Box.mono (n := 1) (Fresh.dirVec_le _) (by norm_num)
    simp only [LocalOrientation.toGlobal, Bool.false_eq_true, ↓reduceIte, hin] at h1
    unfold mvS at h1
    simp only [ht] at h1
    have hu' : ¬ Used C (C.shape i).head ((C.shape i).head + dirVec ((r.orient i).rot + d)) := by
      rintro ⟨j, hj, h⟩
      rw [only j hj, ht] at h
      rcases h with h | h <;> exact nomatch h.2
    rw [ite_eq_left ⟨⟨_, rfl⟩, hu'⟩] at h1
    rw [← h1] at ht
    exact nomatch ht

/-! ### Two survivors in a moved copy of the area -/

/-- A motion of the lattice that keeps the orientation, with a renaming of the particles. -/
structure Motion where
  T : Node → Node
  τ : ZMod 6
  π : Equiv.Perm (Fin 3)
  add : ∀ x d, T (x + dirVec d) = T x + dirVec (d + τ)
  inj : Function.Injective T

variable (g : Motion)

/-- The moved shape. -/
def Motion.sh (S : Silbot.Shape) : Silbot.Shape := ⟨g.T S.head, S.tail.map g.T⟩

/-- The moved decision. -/
def Motion.de : Silbot.Decision → Silbot.Decision
  | .stay => .stay
  | .toward x => .toward (g.T x)

/-- The event of the renamed particle. -/
def Motion.evt : Silbot.Event (Fin 3) → Silbot.Event (Fin 3)
  | .idle => .idle
  | .look i => .look (g.π i)
  | .move i => .move (g.π i)

/-- The living particles of `s'` are the moved living particles of `s`, colours included. -/
def TwinC (s s' : Config c) : Prop := ∀ i, s'.alive (g.π i) = s.alive i ∧
  (s.alive i = true → s'.shape (g.π i) = g.sh (s.shape i) ∧ s'.colour (g.π i) = s.colour i)

/-- The same for states, with the pending decisions. -/
def Twin (s s' : State c) : Prop := TwinC g s.cfg s'.cfg ∧ ∀ i, s.cfg.alive i = true →
  s'.pending (g.π i) = (s.pending i).map fun a => (a.1, g.de a.2)

variable {g}

theorem Motion.nbr (x y : Node) (e : ZMod 6) : g.T y = g.T x + dirVec (e + g.τ) ↔ y = x + dirVec e := by
  rw [← g.add, g.inj.eq_iff]

theorem Motion.nbr_ex (x y : Node) : (∃ d, g.T y = g.T x + dirVec d) ↔ ∃ d, y = x + dirVec d := by
  constructor
  · rintro ⟨d, h⟩
    exact ⟨d - g.τ, (g.nbr x y _).1 (by rw [sub_add_cancel]; exact h)⟩
  · rintro ⟨d, h⟩
    exact ⟨d + g.τ, (g.nbr x y d).2 h⟩

theorem Motion.dir (k : ZMod 6) (x y : Node) :
    dirTo ⟨k + g.τ, false⟩ (g.T x) (g.T y) = dirTo ⟨k, false⟩ x y := by
  unfold dirTo
  congr 1
  funext d
  refine decide_eq_decide.2 ?_
  simp only [LocalOrientation.toGlobal, Bool.false_eq_true, ↓reduceIte]
  rw [show k + g.τ + d = k + d + g.τ by ring]
  exact g.nbr x y _

theorem Motion.in2 (u y : Node) : InN2 (g.T u) (g.T y) ↔ InN2 u y := by
  unfold InN2
  rw [g.inj.ne_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨d, h | ⟨e, h⟩⟩
    · obtain ⟨a, ha⟩ := (g.nbr_ex u y).1 ⟨d, h⟩
      exact ⟨a, Or.inl ha⟩
    · refine ⟨d - g.τ, Or.inr ⟨e - g.τ, g.inj ?_⟩⟩
      rw [g.add, g.add, sub_add_cancel, sub_add_cancel]; exact h
  · rintro ⟨d, h | ⟨e, h⟩⟩
    · exact ⟨d + g.τ, Or.inl (by rw [h, g.add])⟩
    · exact ⟨d + g.τ, Or.inr ⟨e + g.τ, by rw [h, g.add, g.add]⟩⟩

theorem Motion.path (k : ZMod 6) (l : List (ZMod 6)) (u : Node) :
    walk ⟨k + g.τ, false⟩ (g.T u) l = g.T (walk ⟨k, false⟩ u l) := by
  induction l generalizing u with
  | nil => rfl
  | cons d l ih =>
    have h1 : ∀ k u, walk ⟨k, false⟩ u (d :: l) = walk ⟨k, false⟩ (u + dirVec (k + d)) l :=
      fun _ _ => rfl
    rw [h1, h1, ← ih, g.add]
    congr 3; ring

section Area
variable {A A' : Area} (hA : ∀ x, A'.Has (g.T x) ↔ A.Has x) {s s' : Config c}
include hA

theorem cell_twin (hs : Sound s) (hs' : Sound s') (tw : TwinC g s s') (u x : Node) (k : ZMod 6) :
    cell A' s' (g.T u) ⟨k + g.τ, false⟩ (g.T x) = cell A s u ⟨k, false⟩ x := by
  unfold cell
  simp only [hA, g.inj.eq_iff]
  by_cases h1 : A.Has x
  swap
  · simp only [h1, not_false_eq_true, ↓reduceIte]
  by_cases h2 : x = u
  · simp only [h2, ↓reduceIte]
  simp only [h1, h2, not_true_eq_false, ↓reduceIte]
  by_cases h3 : ∃ j, s.alive j = true ∧ (s.shape j).head = x
  · obtain ⟨j, hj, rfl⟩ := h3
    obtain ⟨t1, t2⟩ := tw j
    obtain ⟨t2, t3⟩ := t2 hj
    have e : s'.at (g.T (s.shape j).head) = some (g.π j) := by
      have := at_some hs' (j := g.π j) (by rw [t1]; exact hj)
      rwa [t2] at this
    rw [e, at_some hs hj]
    simp only [t2, t3, Motion.sh]
    cases (s.shape j).tail with
    | none => rfl
    | some y => simp only [Option.map_some, g.inj.eq_iff, g.in2, g.dir]
  · push Not at h3
    rw [at_none h3, at_none]
    intro j hj he
    obtain ⟨i, rfl⟩ := g.π.surjective j
    obtain ⟨t1, t2⟩ := tw i
    have hi : s.alive i = true := by rw [← t1]; exact hj
    rw [(t2 hi).1] at he
    exact h3 i hi (g.inj he)

theorem look_twin (hs : Sound s) (hs' : Sound s') (tw : TwinC g s s') {i : Fin 3}
    (hi : s.alive i = true) (k : ZMod 6) :
    look A' s' (g.π i) ⟨k + g.τ, false⟩ = look A s i ⟨k, false⟩ := by
  have hS := ((tw i).2 hi).1
  have e1 : ∀ x d, g.T x + dirVec (k + g.τ + d) = g.T (x + dirVec (k + d)) := fun x d => by
    rw [g.add]; congr 2; ring
  unfold look
  simp only [hS, Motion.sh, LocalOrientation.toGlobal, Bool.false_eq_true, ↓reduceIte, e1,
    cell_twin hA hs hs' tw, View.mk.injEq, true_and]
  cases (s.shape i).tail with
  | none => rfl
  | some y => exact g.dir _ _ _

theorem decision_twin {P : Algo} {s s' : Config (P.extra + 1)} (hs : Sound s) (hs' : Sound s')
    (tw : TwinC g s s') {i : Fin 3} (hi : s.alive i = true) (k : ZMod 6) :
    decision P A' s' (g.π i) ⟨k + g.τ, false⟩ =
      ((decision P A s i ⟨k, false⟩).1, g.de (decision P A s i ⟨k, false⟩).2) := by
  have hS := ((tw i).2 hi).1
  unfold decision
  rw [look_twin hA hs hs' tw hi, hS]
  simp only [Motion.sh, Option.map_eq_none_iff]
  split_ifs
  · simp only [Prod.mk.injEq, true_and]
    cases (P.rule (look A s i ⟨k, false⟩)).2 with
    | stay => rfl
    | expand d =>
      simp only [resolve, LocalOrientation.toGlobal, Bool.false_eq_true, ↓reduceIte]
      rw [show g.T (s.shape i).head + dirVec (k + g.τ + d) = g.T ((s.shape i).head + dirVec (k + d)) by
        rw [g.add]; congr 2; ring]
      simp only [hA]
      split_ifs <;> rfl
  · rfl

theorem candidates_twin {P : Algo} {s s' : Config (P.extra + 1)} (hs : Sound s) (hs' : Sound s')
    (tw : TwinC g s s') {i : Fin 3} (hi : s.alive i = true) (k : ZMod 6) :
    candidates P A' s' (g.π i) ⟨k + g.τ, false⟩ = (candidates P A s i ⟨k, false⟩).image g.T := by
  unfold candidates
  rw [look_twin hA hs hs' tw hi, ((tw i).2 hi).1, Finset.image_image]
  exact Finset.image_congr fun l _ => g.path k l _

end Area

theorem mvS_twin {s s' : Config c} (tw : TwinC g s s') {i : Fin 3} (hi : s.alive i = true)
    (a : Silbot.Decision) : mvS s' (g.π i) (g.de a) = g.sh (mvS s i a) := by
  have hF : ∀ x, Full s' (g.T x) ↔ Full s x := by
    intro x
    constructor
    · rintro ⟨j, hj, he⟩
      obtain ⟨m, rfl⟩ := g.π.surjective j
      have hm : s.alive m = true := by rw [← (tw m).1]; exact hj
      rw [((tw m).2 hm).1] at he
      exact ⟨m, hm, g.inj he⟩
    · rintro ⟨m, hm, he⟩
      exact ⟨g.π m, by rw [(tw m).1]; exact hm, by rw [((tw m).2 hm).1, ← he]; rfl⟩
  have ho : ∀ (o : Option Node) x, o.map g.T = some (g.T x) ↔ o = some x := by
    intro o x
    cases o with
    | none => simp
    | some y => simp [g.inj.eq_iff]
  have hU : ∀ x y, Used s' (g.T x) (g.T y) ↔ Used s x y := by
    intro x y
    constructor
    · rintro ⟨j, hj, he⟩
      obtain ⟨m, rfl⟩ := g.π.surjective j
      have hm : s.alive m = true := by rw [← (tw m).1]; exact hj
      rw [((tw m).2 hm).1] at he
      simp only [Motion.sh, g.inj.eq_iff, ho] at he
      exact ⟨m, hm, he⟩
    · rintro ⟨m, hm, he⟩
      refine ⟨g.π m, by rw [(tw m).1]; exact hm, ?_⟩
      rw [((tw m).2 hm).1]
      simp only [Motion.sh, g.inj.eq_iff, ho]
      exact he
  unfold mvS
  rw [((tw i).2 hi).1]
  rcases hS : s.shape i with ⟨p, _ | x⟩ <;> rcases a with _ | y
  · rfl
  · simp only [Motion.sh, Motion.de, Option.map_none, g.nbr_ex, hU]
    split_ifs <;> rfl
  · simp only [Motion.sh, Motion.de, Option.map_some, hF]
    split_ifs <;> rfl
  · simp only [Motion.sh, Motion.de, Option.map_some, hF]
    split_ifs <;> rfl

/-- One event and its copy keep the twins, as long as the same particles are alive afterwards. -/
theorem step_twin {P : Algo} {w w' : World} {o o' : Fin 3 → LocalOrientation}
    (hA : ∀ x, w'.area.Has (g.T x) ↔ w.area.Has x) {s s' : State (P.extra + 1)} (hs : Sound s.cfg)
    (hs' : Sound s'.cfg) (tw : Twin g s s') (hc : CommonChirality o)
    (hO : ∀ i, s.cfg.alive i = true → o' (g.π i) = ⟨(o i).rot + g.τ, false⟩) (e : Silbot.Event (Fin 3))
    (hal : ∀ i, (stepS P w' o' s' (g.evt e)).cfg.alive (g.π i) = (stepS P w o s e).cfg.alive i) :
    Twin g (stepS P w o s e) (stepS P w' o' s' (g.evt e)) := by
  cases e with
  | idle => exact tw
  | look i =>
    simp only [Motion.evt, stepS] at hal ⊢
    by_cases hi : s.cfg.alive i = true
    · have hi' : s'.cfg.alive (g.π i) = true := by rw [(tw.1 i).1]; exact hi
      have hp := tw.2 i hi
      by_cases h0 : s.pending i = none
      · rw [h0] at hp
        rw [ite_eq_left ⟨hi, h0⟩, ite_eq_left ⟨hi', hp⟩]
        refine ⟨tw.1, fun j hj => ?_⟩
        by_cases hij : j = i
        · subst hij
          simp only [Function.update_self, Option.map_some]
          have hk : o j = ⟨(o j).rot, false⟩ := by rw [← hc j]
          rw [hO j hi, decision_twin hA hs hs' tw.1 hi, ← hk]
        · simp only [Function.update_of_ne hij, Function.update_of_ne (g.π.injective.ne hij)]
          exact tw.2 j hj
      · have h0' : s'.pending (g.π i) ≠ none := by
          rw [hp]; simpa using h0
        rw [ite_eq_right fun h => h0 h.2, ite_eq_right fun h => h0' h.2]
        exact tw
    · have hi' : ¬ s'.cfg.alive (g.π i) = true := by rw [(tw.1 i).1]; exact hi
      rw [ite_eq_right fun h => hi h.1, ite_eq_right fun h => hi' h.1]
      exact tw
  | move i =>
    simp only [Motion.evt, stepS] at hal ⊢
    by_cases hi : s.cfg.alive i = true
    · have hi' : s'.cfg.alive (g.π i) = true := by rw [(tw.1 i).1]; exact hi
      have hp := tw.2 i hi
      rw [ite_eq_left hi, ite_eq_left hi'] at hal ⊢
      cases h0 : s.pending i with
      | none =>
        rw [h0] at hp
        rw [show s'.pending (g.π i) = none from hp]
        exact tw
      | some a =>
        rw [h0] at hp
        rw [show s'.pending (g.π i) = some (a.1, g.de a.2) from hp] at hal ⊢
        rw [h0] at hal
        have hal2 := hal
        simp only at hal2 ⊢
        have back : ∀ j, j ≠ i → (actS s.cfg w.hole i a).alive j = true → s.cfg.alive j = true := by
          intro j hj h
          simpa only [actS, Function.update_of_ne hj] using h
        refine ⟨fun j => ⟨hal2 j, fun hj => ?_⟩, fun j hj => ?_⟩
        · by_cases hij : j = i
          · subst hij
            simp only [actS, Function.update_self]
            exact ⟨mvS_twin tw.1 hi a.2, by rw [((tw.1 j).2 hi).2]⟩
          · simp only [actS, Function.update_of_ne hij, Function.update_of_ne (g.π.injective.ne hij)]
            exact (tw.1 j).2 (back j hij hj)
        · by_cases hij : j = i
          · subst hij; simp only [Function.update_self, Option.map_none]
          · simp only [Function.update_of_ne hij, Function.update_of_ne (g.π.injective.ne hij)]
            exact tw.2 j (back j hij hj)
    · have hi' : ¬ s'.cfg.alive (g.π i) = true := by rw [(tw.1 i).1]; exact hi
      rw [ite_eq_right hi, ite_eq_right hi']
      exact tw

/-! ### The survivors determine the hole -/

/-- The run is still solved later. -/
theorem solved_mono {P : Algo} {w : World} {r : Silbot.Run (Fin 3)} {t : ℕ}
    (h : SolvedFrom .exact P w r t) (n : ℕ) : SolvedFrom .exact P w r (t + n) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e := h2 (t + n) (by omega)
  exact ⟨by rw [e]; exact h1, fun u hu => by rw [e]; exact h2 u (by omega), by rw [e]; exact h3⟩

/-- After the first death nobody else dies. -/
theorem both_live {P : Algo} {R : ℕ} (hW : Walks P) (hR : ∀ v, ∀ l ∈ P.out v, l.length ≤ R) {w : World}
    (hd : ∀ x, Fresh.Box (R + 2 : ℕ) (x - w.hole) → w.area.Has x) (hw : Function.Injective w.start)
    {r : Silbot.Run (Fin 3)} (hr : Admissible P w r) (hs : ∃ t, SolvedFrom .exact P w r t) {t : ℕ}
    {k : Fin 3} (hk : (states P w r t).cfg.alive k = false) (n : ℕ) (i : Fin 3) (hi : i ≠ k) :
    (states P w r (t + n)).cfg.alive i = true := by
  obtain ⟨T, hT⟩ := hs
  have h := solved_mono hT (t + n)
  have hkd : (states P w r (T + (t + n))).cfg.alive k = false := by
    by_contra hc
    have := alive_back (t := t) (n + T) (i := k) (P := P) (w := w) (r := r)
      (by rw [show t + (n + T) = T + (t + n) by omega]; simpa using hc)
    rw [hk] at this
    exact nomatch this
  apply alive_back (t := t + n) T
  rw [show t + n + T = T + (t + n) by omega]
  by_contra hc
  obtain ⟨m, hm⟩ := h.1
  have hmi : m ≠ i := by rintro rfl; exact hc hm
  have hmk : m ≠ k := by rintro rfl; rw [hkd] at hm; exact nomatch hm
  refine lone_fails hW hR hd hw hr h hm fun j hj => ?_
  have hji : j ≠ i := by rintro rfl; exact hc hj
  have hjk : j ≠ k := by rintro rfl; rw [hkd] at hj; exact nomatch hj
  have pick : ∀ i j k m : Fin 3, i ≠ k → m ≠ i → m ≠ k → j ≠ i → j ≠ k → j = m := by decide
  exact pick i j k m hi hmi hmk hji hjk

/-- What an event does to the phase of a particle that lives on. -/
theorem phase_step {P : Algo} {w : World} {o : Fin 3 → LocalOrientation} {s : State (P.extra + 1)}
    {i : Fin 3} (hi : s.cfg.alive i = true) (e : Silbot.Event (Fin 3)) :
    (stepS P w o s e).pending i = none ↔ e = .move i ∨ (s.pending i = none ∧ e ≠ .look i) := by
  cases e with
  | idle => simp [stepS]
  | look j =>
    by_cases hij : i = j
    · subst hij
      simp only [stepS, hi, true_and]
      split_ifs with h <;> simp [h]
    · have : Silbot.Event.look j ≠ Silbot.Event.look i := fun h => hij (Silbot.Event.look.inj h).symm
      simp only [stepS]
      split_ifs <;> simp [Function.update_of_ne hij, this]
  | move j =>
    by_cases hij : i = j
    · subst hij
      simp only [stepS, hi, ↓reduceIte, true_or, iff_true]
      cases h : s.pending i with
      | none => exact h
      | some a => simp
    · have : Silbot.Event.move j ≠ Silbot.Event.move i := fun h => hij (Silbot.Event.move.inj h).symm
      simp only [stepS]
      split_ifs
      · cases s.pending j <;> simp [Function.update_of_ne hij, this]
      · simp [this]

/-- **The survivors determine the hole.** Two runs of a solver reach states with one dead particle, and
the survivors of the second state are the moved survivors of the first. Then the second hole is the
moved first hole. -/
theorem twin_hole {P : Algo} {R : ℕ} (hW : Walks P) (hR : ∀ v, ∀ l ∈ P.out v, l.length ≤ R) {w w' : World}
    (hd : ∀ x, Fresh.Box (R + 2 : ℕ) (x - w.hole) → w.area.Has x)
    (hd' : ∀ x, Fresh.Box (R + 2 : ℕ) (x - w'.hole) → w'.area.Has x)
    (hw : Function.Injective w.start) (hw' : Function.Injective w'.start)
    (hS : Solves .exact P w) (hS' : Solves .exact P w') (hA : ∀ x, w'.area.Has (g.T x) ↔ w.area.Has x)
    {r r' : Silbot.Run (Fin 3)} (hr : Admissible P w r) (hr' : Admissible P w' r') {t t' : ℕ} {k : Fin 3}
    (hk : (states P w r t).cfg.alive k = false) (tw : Twin g (states P w r t) (states P w' r' t'))
    (hO : ∀ i, i ≠ k → r'.orient (g.π i) = ⟨(r.orient i).rot + g.τ, false⟩) :
    w'.hole = g.T w.hole := by
  -- the second run, continued by the copy of the first one
  let q : Silbot.Run (Fin 3) :=
    ⟨fun u => if u < t' then r'.ev u else g.evt (r.ev (t + (u - t'))), r'.orient⟩
  have hq0 : ∀ u ≤ t', states P w' q u = states P w' r' u := by
    intro u
    induction u with
    | zero => exact fun _ => rfl
    | succ u ih =>
      intro hu
      have : q.ev u = r'.ev u := ite_eq_left (by omega)
      rw [states_succ, states_succ, ih (by omega), this]
  have hqe : ∀ n, q.ev (t' + n) = g.evt (r.ev (t + n)) := by
    intro n
    change (if t' + n < t' then _ else _) = _
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have hlive := both_live hW hR hd hw hr (hS r hr) hk
  have hkd' : ∀ n, (states P w' q (t' + n)).cfg.alive (g.π k) = false := by
    intro n
    by_contra hc
    have h1 := alive_back (P := P) (w := w') (r := q) (t := t') n (by simpa using hc)
    rw [hq0 t' le_rfl, (tw.1 k).1, hk] at h1
    exact nomatch h1
  have hphase : ∀ n i, (states P w' q (t' + n)).cfg.alive (g.π i) = true →
      ((states P w' q (t' + n)).pending (g.π i) = none ↔ (states P w r (t + n)).pending i = none) := by
    intro n
    induction n with
    | zero =>
      intro i hi
      have hi0 : (states P w r t).cfg.alive i = true := by
        rw [← (tw.1 i).1, ← hq0 t' le_rfl]; exact hi
      change (states P w' q t').pending _ = none ↔ (states P w r t).pending i = none
      rw [hq0 t' le_rfl, tw.2 i hi0, Option.map_eq_none_iff]
    | succ n ih =>
      intro i hi
      have hik : i ≠ k := by rintro rfl; rw [hkd'] at hi; exact nomatch hi
      have h1 := alive_back (P := P) (w := w') (r := q) (t := t' + n) 1 hi
      change (states P w' q (t' + n + 1)).pending _ = none ↔ (states P w r (t + n + 1)).pending i = none
      rw [states_succ, states_succ, phase_step h1, phase_step (hlive n i hik), ih i h1, hqe]
      have hm : ∀ e : Silbot.Event (Fin 3), g.evt e = .move (g.π i) ↔ e = .move i := by
        intro e; cases e <;> simp [Motion.evt]
      have hl : ∀ e : Silbot.Event (Fin 3), g.evt e = .look (g.π i) ↔ e = .look i := by
        intro e; cases e <;> simp [Motion.evt]
      rw [hm, Ne, hl]
  have hq : Admissible P w' q := by
    refine ⟨hr'.1, fun u i hi => ?_, fun i u => ?_⟩
    · by_cases hu : u < t'
      · have he : q.ev u = r'.ev u := ite_eq_left hu
        rw [hq0 u hu.le] at hi ⊢
        rw [he]
        exact hr'.2.1 u i hi
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hu)
        obtain ⟨m, rfl⟩ := g.π.surjective i
        have hmk : m ≠ k := by rintro rfl; rw [hkd'] at hi; exact nomatch hi
        have hp := hr.2.1 (t + n) m (hlive n m hmk)
        rw [hqe, hphase n m hi, Ne, hphase n m hi]
        constructor
        · intro he
          apply hp.1
          cases h : r.ev (t + n) <;> rw [h] at he <;> simp [Motion.evt] at he ⊢
          exact he
        · intro he
          apply hp.2
          cases h : r.ev (t + n) <;> rw [h] at he <;> simp [Motion.evt] at he ⊢
          exact he
    · obtain ⟨m, rfl⟩ := g.π.surjective i
      obtain ⟨⟨a, ha, h1⟩, b, hb, h2⟩ := hr.2.2 m (t + u)
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le ha
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hb
      refine ⟨⟨t' + (u + a), by omega, ?_⟩, t' + (u + b), by omega, ?_⟩
      · rw [hqe, ← add_assoc, h1]; rfl
      · rw [hqe, ← add_assoc, h2]; rfl
  have hlive' := both_live hW hR hd' hw' hq (hS' q hq) (t := t') (k := g.π k) (hkd' 0)
  have hkd : ∀ n, (states P w r (t + n)).cfg.alive k = false := by
    intro n
    by_contra hc
    have h1 := alive_back (P := P) (w := w) (r := r) (t := t) n (by simpa using hc)
    rw [hk] at h1
    exact nomatch h1
  have htw : ∀ n, Twin g (states P w r (t + n)) (states P w' q (t' + n)) := by
    intro n
    induction n with
    | zero => change Twin g (states P w r t) (states P w' q t'); rw [hq0 t' le_rfl]; exact tw
    | succ n ih =>
      have e1 := states_succ P w r (t + n)
      have e2 := states_succ P w' q (t' + n)
      rw [hqe] at e2
      change Twin g (states P w r (t + n + 1)) (states P w' q (t' + n + 1))
      rw [e1, e2]
      refine step_twin hA (sound_states hw r _) (sound_states hw' q _) ih hr.1 (fun i hi => ?_) _ fun i => ?_
      · exact hO i (by rintro rfl; rw [hkd] at hi; exact nomatch hi)
      · rw [← e1, ← e2]
        by_cases hik : i = k
        · subst hik; exact (hkd' (n + 1)).trans (hkd (n + 1)).symm
        · exact (hlive' (n + 1) _ (g.π.injective.ne hik)).trans (hlive (n + 1) i hik).symm
  obtain ⟨T, hT⟩ := hS r hr
  obtain ⟨T', hT'⟩ := hS' q hq
  have f1 := solved_mono hT (t + T')
  have f2 := solved_mono hT' (t' + T)
  rw [show T + (t + T') = t + (T + T') by omega] at f1
  rw [show T' + (t' + T) = t' + (T + T') by omega] at f2
  obtain ⟨i, hi⟩ := f1.1
  have hik : i ≠ k := by rintro rfl; rw [hkd] at hi; exact nomatch hi
  have hi' := hlive' (T + T') _ (g.π.injective.ne hik)
  have g1 : candidates P w.area _ i (r.orient i) = {w.hole} := f1.2.2 i hi
  have g2 : candidates P w'.area _ (g.π i) (r'.orient (g.π i)) = {w'.hole} := f2.2.2 _ hi'
  have hk1 : r.orient i = ⟨(r.orient i).rot, false⟩ := by rw [← hr.1 i]
  rw [hO i hik, candidates_twin hA (sound_states hw r _) (sound_states hw' q _) (htw _).1 hi, ← hk1, g1,
    Finset.image_singleton] at g2
  exact (Finset.singleton_injective g2).symm

theorem finite_cell (c : ℕ) : Finite (Cell c) := by
  refine Finite.of_surjective
    (fun x : Option (Option (Option (Fin c ⊕ Fin c × Option (ZMod 6)))) =>
    match x with
    | none => (.self : Cell c)
    | some none => .boundary
    | some (some none) => .empty
    | some (some (some (.inl k))) => .contracted k
    | some (some (some (.inr (k, t)))) => .expanded k t) ?_
  intro x
  cases x with
  | self => exact ⟨none, rfl⟩
  | boundary => exact ⟨some none, rfl⟩
  | empty => exact ⟨some (some none), rfl⟩
  | contracted k => exact ⟨some (some (some (.inl k))), rfl⟩
  | expanded k t => exact ⟨some (some (some (.inr (k, t)))), rfl⟩

/-- There are finitely many views, so the paths in the output have a bounded length. -/
theorem out_bound (P : Algo) : ∃ R : ℕ, ∀ v, ∀ l ∈ P.out v, l.length ≤ R := by
  have := finite_cell (P.extra + 1)
  have : Finite (View (P.extra + 1)) := by
    refine Finite.of_injective (fun v : View (P.extra + 1) => (v.near, v.far, v.own)) ?_
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  obtain ⟨R, hR⟩ := (Set.finite_range fun v => (P.out v).sup List.length).bddAbove
  exact ⟨R, fun v l hl => (Finset.le_sup (f := List.length) hl).trans (hR ⟨v, rfl⟩)⟩

/-- The half-turn `x ↦ σ - x`, which exchanges the particles `i` and `j`. -/
def halfTurn (σ : Node) (i j : Fin 3) : Motion where
  T x := σ - x
  τ := 3
  π := Equiv.swap i j
  add x d := by rw [dirVec_add_three]; abel
  inj := fun _ _ h => sub_right_injective h

/-- The motion that moves nothing. -/
def rest : Motion := ⟨id, 0, 1, fun x d => by rw [add_zero]; rfl, fun _ _ h => h⟩

end Walkers

end TwoColourExact

/-- **The mirror lemma for survivors of equal colour, for walkers**, with any number of colours. If a
particle that sees nobody walks, then two contracted survivors of equal colour in opposite frames can
only solve the instance if the hole is their midpoint. -/
theorem twoColourExact_walker_mirror (P : Algo) (hW : TwoColourExact.Walks P) :
    ∃ R : ℕ, ∀ w : World, w.Admitted → Solves .exact P w →
      (∀ x, Fresh.Box R (x - w.hole) → w.area.Has x) →
      ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ p q : Node, (∀ x, w.area.Has (p + q - x) ↔ w.area.Has x) →
      ∀ r, Admissible P w r → (r.orient j).rot = (r.orient i).rot + 3 → ∀ t,
      (states P w r t).cfg.alive k = false →
      (states P w r t).cfg.alive i = true → (states P w r t).cfg.alive j = true →
      (states P w r t).cfg.shape i = ⟨p, none⟩ → (states P w r t).cfg.shape j = ⟨q, none⟩ →
      (states P w r t).cfg.colour i = (states P w r t).cfg.colour j →
      (states P w r t).pending i = none → (states P w r t).pending j = none →
      w.hole + w.hole = p + q := by
  obtain ⟨R, hR⟩ := TwoColourExact.out_bound P
  refine ⟨R + 2, ?_⟩
  intro w hw hS hd i j k hij hik hjk p q hA r hr ho t hk hi hj hp hq hc h1 h2
  have three : ∀ x, x = i ∨ x = j ∨ x = k := by
    clear * - hij hik hjk
    revert i j k
    decide
  have pk : Equiv.swap i j k = k := Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm
  have oi : r.orient i = ⟨(r.orient i).rot, false⟩ := by rw [← hr.1 i]
  have oj : r.orient j = ⟨(r.orient j).rot, false⟩ := by rw [← hr.1 j]
  have key := TwoColourExact.twin_hole (g := TwoColourExact.halfTurn (p + q) i j) hW hR hd hd hw.distinct
    hw.distinct hS hS hA hr hr (t := t) (t' := t) hk ?_ ?_
  · have key : w.hole = p + q - w.hole := key
    exact eq_sub_iff_add_eq.1 key
  · refine ⟨fun x => ?_, fun x hx => ?_⟩
    · change _ = _ ∧ (_ → (states P w r t).cfg.shape (Equiv.swap i j x) = _ ∧
        (states P w r t).cfg.colour (Equiv.swap i j x) = _)
      change (states P w r t).cfg.alive (Equiv.swap i j x) = _ ∧ _
      rcases three x with rfl | rfl | rfl
      · rw [Equiv.swap_apply_left, hi, hj, hp, hq, hc]
        exact ⟨rfl, fun _ => ⟨by simp [TwoColourExact.Motion.sh, TwoColourExact.halfTurn], rfl⟩⟩
      · rw [Equiv.swap_apply_right, hi, hj, hp, hq, hc]
        exact ⟨rfl, fun _ => ⟨by simp [TwoColourExact.Motion.sh, TwoColourExact.halfTurn], rfl⟩⟩
      · rw [pk, hk]
        exact ⟨rfl, fun h => nomatch h⟩
    · change (states P w r t).pending (Equiv.swap i j x) = _
      rcases three x with rfl | rfl | rfl
      · rw [Equiv.swap_apply_left, h1, h2]; rfl
      · rw [Equiv.swap_apply_right, h1, h2]; rfl
      · rw [hk] at hx; exact nomatch hx
  · intro x hx
    change r.orient (Equiv.swap i j x) = ⟨(r.orient x).rot + 3, false⟩
    rcases three x with rfl | rfl | rfl
    · rw [Equiv.swap_apply_left, oj, ho]
    · rw [Equiv.swap_apply_right, oi, ho]
      congr 1
      generalize (r.orient i).rot = a
      revert a; decide
    · exact absurd rfl hx

/-- **The survivors determine the hole, for walkers**, whatever their colours and rotations. -/
theorem twoColourExact_walker_determined (P : Algo) (hW : TwoColourExact.Walks P) :
    ∃ R : ℕ, ∀ w w' : World, w.Admitted → w'.Admitted → Solves .exact P w → Solves .exact P w' →
      w'.area = w.area → (∀ x, Fresh.Box R (x - w.hole) → w.area.Has x) →
      (∀ x, Fresh.Box R (x - w'.hole) → w.area.Has x) →
      ∀ r r', Admissible P w r → Admissible P w' r' → ∀ t t' k, (states P w r t).cfg.alive k = false →
      (∀ i, (states P w' r' t').cfg.alive i = (states P w r t).cfg.alive i) →
      (∀ i, i ≠ k → r'.orient i = r.orient i ∧
        (states P w' r' t').cfg.shape i = (states P w r t).cfg.shape i ∧
        (states P w' r' t').cfg.colour i = (states P w r t).cfg.colour i ∧
        (states P w' r' t').pending i = (states P w r t).pending i) →
      w'.hole = w.hole := by
  obtain ⟨R, hR⟩ := TwoColourExact.out_bound P
  refine ⟨R + 2, ?_⟩
  intro w w' hw hw' hS hS' ha hd hd' r r' hr hr' t t' k hk hal h
  have ne : ∀ i, (states P w r t).cfg.alive i = true → i ≠ k := by
    rintro i hi rfl; rw [hk] at hi; exact nomatch hi
  refine TwoColourExact.twin_hole (g := TwoColourExact.rest) hW hR hd (by rw [ha]; exact hd') hw.distinct
    hw'.distinct hS hS' (fun x => by rw [ha]; exact Iff.rfl) hr hr' (t := t) (t' := t') hk
    ⟨fun i => ⟨hal i, fun hi => ?_⟩, fun i hi => ?_⟩ fun i hi => ?_
  · obtain ⟨-, h1, h2, -⟩ := h i (ne i hi)
    refine ⟨h1.trans ?_, h2⟩
    rcases (states P w r t).cfg.shape i with ⟨p, _ | x⟩ <;> rfl
  · refine (h i (ne i hi)).2.2.2.trans ?_
    rcases (states P w r t).pending i with _ | ⟨a, _ | x⟩ <;> rfl
  · refine (h i hi).1.trans ?_
    change r.orient i = ⟨(r.orient i).rot + 0, false⟩
    rw [add_zero, ← hr.1 i]

/-! ## What is left of Theorem 4 -/

/-- Theorem 4 for algorithms in which a particle that sees nobody walks. STATED ONLY. -/
def twoColourExact_left_walk : Prop := ∀ P : Algo, P.colours = 2 → TwoColourExact.Walks P →
  ∃ w : World, w.Admitted ∧ ¬ Solves .exact P w

/-- Theorem 4 for algorithms in which a particle that sees nobody stays. STATED ONLY. -/
def twoColourExact_left_stay : Prop := ∀ P : Algo, P.colours = 2 →
  (P.rule (TwoColourExact.seesNobody _)).2 = .stay → ∃ w : World, w.Admitted ∧ ¬ Solves .exact P w

/-- Theorem 4 is these two statements together. -/
theorem twoColourExact_thm4_iff : thm4 ↔ twoColourExact_left_walk ∧ twoColourExact_left_stay :=
  ⟨fun h => ⟨fun P hP _ => h P hP, fun P hP _ => h P hP⟩, fun h P hP =>
    (TwoColourExact.walks_or P).elim (h.1 P hP) (h.2 P hP)⟩

end MobilityMatters.Survey.BlackHoleSearchAmoebots
