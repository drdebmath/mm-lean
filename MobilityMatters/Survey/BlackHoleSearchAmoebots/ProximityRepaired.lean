module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.ParticleModel

@[expose] public section

/-!
# A two-colour rule of our own for three particles: solved on one area, and along a straight side

Hub task #7376 (continues #6802). Model: `model_proximity` of `ParticleModel.lean`, unchanged, with its
declared restrictions. Source: [DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages.

**The rule in this file is ours and not the source's.** It is not the algorithm OPBHS of the paper
(Tables II-VI) and not OPBHS with one entry changed. Recolouring in the last branch of the action `a₂`
(the change the text of p. 8 suggests) was tried in task #6802, by computer: the walk still misses nodes.

| Source | Lean name | Status |
|---|---|---|
| Theorem 5 (p. 21) for OPBHS as printed | `theorem5_printed_false` in `ProximityOpbhs.lean` | NEGATION PROVED there |
| row `obligation_DiLuna2026Proximity_proximity_0_at_model`: some rule with at most two colours solves every admitted instance | - | STATED ONLY (in `Formalization/Bound/BlackHoleSearchAmoebots/Proximity.lean`); neither proved nor refuted here |
| the bound `18N` (p. 22) | - | NOT FORMALISED here |
| a rule with two colours (ours) | `repaired`, `repaired_colours` | DEFINED |
| the rule solves an instance if its hole-free walk reaches the black hole (ours) | `solves_of_hits` | PROVED for every admitted world. Hypothesis: `Hits`, the walk of the rule from the start enters the hole, with one particle enabled at a time |
| Theorem 5 on one area, for our rule | `hexagon_solved` | PROVED for the hexagon with 19 nodes and three nodes per side: every admitted start, every black hole, every admissible run. Hypothesis: `w.area = hexagon` |
| progress along a straight side (ours) | `straight_side` | PROVED for every length, all six directions, both colourings of the gait. Hypothesis: near the walk the area looks like a lane `lo ≤ height ≤ hi`, for the pairs in `lanes` |
| corner turn, shift to the next layer, for areas of every size | - | NOT FORMALISED; checked by computer only (below) |

## The idea

The rule is *sequential*: in each configuration that occurs exactly one particle is enabled, and it
moves to a free node next to one of the others and within distance 2 of both. So a decision that is
stale when it is executed is a decision to stay, and the schedule does not matter. When a particle is
destroyed, each survivor sees only one other particle and stays for ever. The black hole is then within
distance 2 of both survivors and next to one of them, which is what the output `outRule` names. The
frame of a particle matters only in a symmetric view; `res` lists the results for all six frames.

## What the computer check covers (not proved in Lean)

An independent program followed the same rule on all proper areas with six sides of at least three nodes
and extents at most 7 (55 areas, all 11391 starts that are not a Δ, both choices in symmetric views).
The walk visited every node. The same holds for samples of starts on the 65 such areas of extent 8 and
on 7 of extent 9. **On areas with fewer than six sides the rule fails in many cases**, for example on
the rhombus with seven nodes per side (the area of `loopWorld` in `ProximityOpbhs.lean`). As it stands
it is therefore no witness for the row.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace ProximityRepaired

/-! ## The rule -/

/-- A search tree for the table. -/
inductive Tree where
  | nil
  | node (l : Tree) (k a : ℕ) (r : Tree)

/-- Look a key up. -/
def Tree.find : Tree → ℕ → Option ℕ
  | .nil, _ => none
  | .node l k a r, n => if n = k then some a else if n < k then l.find n else r.find n

/-- **The table.** A key is a view, written with 18 digits in base 8 (`horn`): 0 empty, 1 boundary,
2 a particle of colour B, 3 a particle of colour H. The value `a < 18` means: expand in direction `a / 3`
and keep the colour (`a % 3 = 0`), take B (1) or take H (2); 18 and 19 mean: stay, and take B or H. In a
view that is not in the table the particle stays. -/
def table : Tree :=
  (.node (.node (.node (.node (.node (.node (.node (.node .nil 65664 2 .nil) 67072 6 .nil) 73728 0
  (.node (.node .nil 99328 6 .nil) 110592 0 .nil)) 19203584 6 (.node (.node (.node .nil 19210240 0
  .nil) 19235840 6 .nil) 19247104 0 (.node (.node .nil 1224803840 6 .nil) 1224810496 0 .nil)))
  1224836096 6 (.node (.node (.node (.node .nil 1224847360 0 .nil) 1227163136 6 .nil) 1227169792 0
  (.node (.node .nil 1227195392 6 .nil) 1227206656 0 .nil)) 9816835144 2 (.node (.node (.node .nil
  9816835656 12 .nil) 9816842312 0 .nil) 9817097288 19 (.node (.node .nil 9817097800 12 .nil)
  9817104456 0 .nil)))) 9817130056 0 (.node (.node (.node (.node (.node .nil 78383218816 2 .nil)
  78383220224 6 .nil) 78383226880 0 (.node (.node .nil 78383252480 6 .nil) 78534213760 2 .nil))
  78534215168 6 (.node (.node (.node .nil 78534221824 0 .nil) 78534247424 6 .nil) 78534258688 0
  (.node (.node .nil 78536311880 12 .nil) 78536319048 0 .nil))) 78536574024 12 (.node (.node
  (.node (.node .nil 78536581192 0 .nil) 78536606792 0 .nil) 628273259072 0 (.node (.node .nil
  628273283664 12 .nil) 628290036288 0 .nil)) 628290060880 12 (.node (.node (.node .nil
  628292133448 0 .nil) 1727650660352 12 .nil) 1727801655296 12 (.node (.node .nil 5016521868288 2
  .nil) 5016521868800 6 .nil))))) 5016521875456 0 (.node (.node (.node (.node (.node (.node .nil
  5026185544704 2 .nil) 5026185545216 6 .nil) 5026185551872 0 (.node (.node .nil 5026185576640 0
  .nil) 5026185588736 0 .nil)) 5026319770176 0 (.node (.node (.node .nil 5026319794768 12 .nil)
  5026336547392 0 .nil) 5026336571984 12 (.node (.node .nil 40209483895488 4 .nil) 40210691887704
  2 .nil))) 75385266077696 12 (.node (.node (.node (.node .nil 75394929754112 12 .nil)
  105553116332032 1 .nil) 321057395376256 2 (.node (.node .nil 321057395377152 19 .nil)
  321057395377664 6 .nil)) 321057395384320 0 (.node (.node (.node .nil 321057395409024 5 .nil)
  321057395409920 6 .nil) 321057395421184 0 (.node (.node .nil 321077796405248 6 .nil)
  321085312598016 6 .nil)))) 321675870666880 2 (.node (.node (.node (.node (.node .nil
  321675870668288 6 .nil) 321675870674944 0 .nil) 321675870699648 2 (.node (.node .nil
  321684460606144 4 .nil) 321696271695872 6 .nil)) 321703787888640 6 (.node (.node (.node .nil
  322363065368576 9 .nil) 322844101705728 9 .nil) 562949972623360 12 (.node (.node .nil
  562951180582912 12 .nil) 2533274790725120 6 .nil))) 2533274790731776 0 (.node (.node (.node
  (.node .nil 2533274790756480 5 .nil) 2533274790757376 6 .nil) 2533274790768640 0 (.node (.node
  .nil 2533274809599488 6 .nil) 2533274809606144 0 .nil)) 2533274809630848 5 (.node (.node (.node
  .nil 2533274809631744 6 .nil) 2533274809643008 0 .nil) 2572857209325056 6 (.node .nil
  2572857209331712 0 .nil)))))) 2572857209368576 0 (.node (.node (.node (.node (.node (.node
  (.node .nil 2572857213550592 18 .nil) 2573406964847744 4 .nil) 2573406964848144 0 (.node (.node
  .nil 2573406964848320 3 .nil) 2573406965109888 4 .nil)) 2573406965110288 0 (.node (.node (.node
  .nil 2573406965110464 3 .nil) 2573406969041088 18 .nil) 2573406969827328 0 (.node (.node .nil
  2573406971662336 0 .nil) 2573407004692480 0 .nil))) 2573407004954624 0 (.node (.node (.node
  (.node .nil 2573407019372544 2 .nil) 2573407283613696 3 .nil) 2573407283875840 3 (.node (.node
  .nil 2573407401054208 3 .nil) 2573407401316352 3 .nil)) 2573407418093568 4 (.node (.node (.node
  .nil 2573409514983424 3 .nil) 2573409515245568 3 .nil) 2573424144717312 8 (.node (.node .nil
  2573424144979456 8 .nil) 2573434882134016 6 .nil)))) 2573434882396160 6 (.node (.node (.node
  (.node (.node .nil 2573475684324480 4 .nil) 2573475684324880 0 .nil) 2573475684325056 3 (.node
  (.node .nil 2573475684586624 4 .nil) 2573475684587024 0 .nil)) 2573475684587200 3 (.node (.node
  (.node .nil 2573475688517824 18 .nil) 2573475689304064 0 .nil) 2573475691139072 0 (.node (.node
  .nil 2573475724169216 0 .nil) 2573475724431360 0 .nil))) 2573475738849280 2 (.node (.node (.node
  (.node .nil 2573476003090432 3 .nil) 2573476003352576 3 .nil) 2573476120530944 3 (.node (.node
  .nil 2573476120793088 3 .nil) 2573476137570304 7 .nil)) 2573484274258576 1 (.node (.node (.node
  .nil 2573484278452928 18 .nil) 2573484279239168 0 .nil) 2573484281074176 0 (.node .nil
  2573484328784384 2 .nil))))) 2573484542694016 18 (.node (.node (.node (.node (.node (.node .nil
  2573484710466048 3 .nil) 2573486421742208 5 .nil) 2573487763919360 6 (.node (.node .nil
  2573492864192640 5 .nil) 2573492864454784 5 .nil)) 2573501454127296 3 (.node (.node (.node .nil
  2573501454389440 3 .nil) 2573503601610752 6 .nil) 2573503601872896 6 (.node (.node .nil
  2573544403801088 8 .nil) 2573544404063232 8 .nil))) 2573630303145984 9 (.node (.node (.node
  (.node .nil 2573630303408128 9 .nil) 4503599627436032 2 .nil) 4503600852172800 2 (.node (.node
  .nil 4503678010589184 2 .nil) 4503678161584128 2 .nil)) 4504227900621376 2 (.node (.node (.node
  .nil 4504227917398592 2 .nil) 4504227919495752 14 .nil) 4508616149237760 2 (.node (.node .nil
  4508625812914176 2 .nil) 4508625947132480 2 .nil)))) 4508625963909696 2 (.node (.node (.node
  (.node (.node .nil 4543809111265792 2 .nil) 4543810185007616 2 .nil) 4543810319225408 2 (.node
  (.node .nil 4824657022779392 12 .nil) 4825284087976448 2 .nil)) 4825284088009216 1 (.node (.node
  (.node .nil 4825285161718272 2 .nil) 4825285161751040 1 .nil) 5348024557502464 15 (.node (.node
  .nil 5348102940655616 15 .nil) 5348103091650560 15 .nil))) 5353041079304192 15 (.node (.node
  (.node (.node .nil 5353050742980608 15 .nil) 7077083901661696 19 .nil) 7077084975403520 19
  (.node (.node .nil 7318349394477056 15 .nil) 7318427777630208 15 .nil)) 7318427928625152 15
  (.node (.node (.node .nil 7323365916278784 15 .nil) 7323375579955200 15 .nil) 7604840892989440 0
  (.node .nil 7604850556665856 0 .nil)))))))

/-- The number with the 18 given digits in base 8. -/
def horn (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 : ℕ) : ℕ :=
  a0 + 8 * (a1 + 8 * (a2 + 8 * (a3 + 8 * (a4 + 8 * (a5 + 8 * (a6 + 8 * (a7 + 8 * (a8 + 8 * (a9 +
    8 * (a10 + 8 * (a11 + 8 * (a12 + 8 * (a13 + 8 * (a14 + 8 * (a15 + 8 * (a16 + 8 * a17))))))))))))))))

/-- The digit of a cell. -/
def cdig : Cell 2 → ℕ
  | .boundary => 1
  | .contracted k => 2 + k.val
  | _ => 0

/-- Does the cell show a contracted particle? -/
def isC : Cell 2 → Bool
  | .contracted _ => true
  | _ => false

/-- The key of a view that is read from the local direction `k` on. -/
def vcode (v : View 2) (k : ZMod 6) : ℕ :=
  horn (cdig (v.near (k + 0))) (cdig (v.near (k + 1))) (cdig (v.near (k + 2)))
    (cdig (v.near (k + 3))) (cdig (v.near (k + 4))) (cdig (v.near (k + 5)))
    (cdig (v.far (k + 0) (k + 0))) (cdig (v.far (k + 0) (k + 1))) (cdig (v.far (k + 1) (k + 1)))
    (cdig (v.far (k + 1) (k + 2))) (cdig (v.far (k + 2) (k + 2))) (cdig (v.far (k + 2) (k + 3)))
    (cdig (v.far (k + 3) (k + 3))) (cdig (v.far (k + 3) (k + 4))) (cdig (v.far (k + 4) (k + 4)))
    (cdig (v.far (k + 4) (k + 5))) (cdig (v.far (k + 5) (k + 5))) (cdig (v.far (k + 5) (k + 0)))

/-- The 18 places of a view: a direction, or two. -/
def place : Fin 18 → ZMod 6 × Option (ZMod 6) :=
  ![(0, none), (1, none), (2, none), (3, none), (4, none), (5, none),
    (0, some 0), (0, some 1), (1, some 1), (1, some 2), (2, some 2), (2, some 3),
    (3, some 3), (3, some 4), (4, some 4), (4, some 5), (5, some 5), (5, some 0)]

/-- The cell at a place. -/
def ringC (v : View 2) (m : Fin 18) : Cell 2 :=
  match place m with
  | (d, none) => v.near d
  | (d, some e) => v.far d e

/-- The particle sees two contracted particles. -/
def Two (v : View 2) : Prop :=
  ∃ m n : Fin 18, m ≠ n ∧ isC (ringC v m) = true ∧ isC (ringC v n) = true

instance (v : View 2) : Decidable (Two v) := by unfold Two; infer_instance

/-- The local direction with a given number. -/
def ldir : ℕ → ZMod 6
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | _ => 5

/-- The action for a table value found from direction `k` on. -/
def act (k : ZMod 6) (a : ℕ) : Option (Fin 2) × Silbot.Action :=
  if 18 ≤ a then (some (if a = 18 then 0 else 1), .stay)
  else (if a % 3 = 0 then none else some (if a % 3 = 1 then 0 else 1), .expand (k + ldir (a / 3)))

/-- **The rule**: a particle that does not see two contracted particles stays; otherwise it follows the
table, with the first of its six directions from which the view is in the table. -/
def rule (v : View 2) : Option (Fin 2) × Silbot.Action :=
  if Two v then
    ((dirs.findSome? fun k => (table.find (vcode v k)).map (act k)).getD (none, .stay))
  else (none, .stay)

/-- The two-step path `a, b` ends at a node next to a particle that is seen. -/
def NextTo (v : View 2) (p : ZMod 6 × ZMod 6) : Prop :=
  dirVec p.1 + dirVec p.2 ≠ 0 ∧ ∃ d e g : ZMod 6, isC (v.far d e) = true ∧
    dirVec p.1 + dirVec p.2 = dirVec d + dirVec e + dirVec g

instance (v : View 2) : DecidablePred (NextTo v) := fun _ => by unfold NextTo; infer_instance

/-- **The output**: all neighbours, and all nodes at distance two next to a particle that is seen. -/
def outRule (v : View 2) : Finset (List (ZMod 6)) :=
  (Finset.univ.image fun a : ZMod 6 => [a]) ∪
    ((Finset.univ.filter (NextTo v)).image fun p => [p.1, p.2])

/-- **The algorithm of this file** (ours, not the source's). -/
abbrev repaired : Algo := ⟨1, rule, outRule⟩

/-- It has two colours. -/
theorem repaired_colours : repaired.colours = 2 := rfl

/-! ## The rule on contracted configurations, for all frames at once -/

/-- A contracted particle: its node and its colour. -/
abbrev Pawn := Node × Fin 2

/-- The digit at `x` for a particle whose fellows are `a` and `b`; `H` is the area. -/
def dig (H : Node → Bool) (a b : Pawn) (x : Node) : ℕ :=
  if H x = false then 1 else if x = a.1 then 2 + a.2.val else if x = b.1 then 2 + b.2.val else 0

/-- The key read from the global direction number `k` on. -/
def codeN (g : Node → ℕ) : ℕ → ℕ
  | 0 => horn (g (1,0)) (g (0,1)) (g (-1,1)) (g (-1,0)) (g (0,-1)) (g (1,-1))
      (g (2,0)) (g (1,1)) (g (0,2)) (g (-1,2)) (g (-2,2)) (g (-2,1))
      (g (-2,0)) (g (-1,-1)) (g (0,-2)) (g (1,-2)) (g (2,-2)) (g (2,-1))
  | 1 => horn (g (0,1)) (g (-1,1)) (g (-1,0)) (g (0,-1)) (g (1,-1)) (g (1,0))
      (g (0,2)) (g (-1,2)) (g (-2,2)) (g (-2,1)) (g (-2,0)) (g (-1,-1))
      (g (0,-2)) (g (1,-2)) (g (2,-2)) (g (2,-1)) (g (2,0)) (g (1,1))
  | 2 => horn (g (-1,1)) (g (-1,0)) (g (0,-1)) (g (1,-1)) (g (1,0)) (g (0,1))
      (g (-2,2)) (g (-2,1)) (g (-2,0)) (g (-1,-1)) (g (0,-2)) (g (1,-2))
      (g (2,-2)) (g (2,-1)) (g (2,0)) (g (1,1)) (g (0,2)) (g (-1,2))
  | 3 => horn (g (-1,0)) (g (0,-1)) (g (1,-1)) (g (1,0)) (g (0,1)) (g (-1,1))
      (g (-2,0)) (g (-1,-1)) (g (0,-2)) (g (1,-2)) (g (2,-2)) (g (2,-1))
      (g (2,0)) (g (1,1)) (g (0,2)) (g (-1,2)) (g (-2,2)) (g (-2,1))
  | 4 => horn (g (0,-1)) (g (1,-1)) (g (1,0)) (g (0,1)) (g (-1,1)) (g (-1,0))
      (g (0,-2)) (g (1,-2)) (g (2,-2)) (g (2,-1)) (g (2,0)) (g (1,1))
      (g (0,2)) (g (-1,2)) (g (-2,2)) (g (-2,1)) (g (-2,0)) (g (-1,-1))
  | _ => horn (g (1,-1)) (g (1,0)) (g (0,1)) (g (-1,1)) (g (-1,0)) (g (0,-1))
      (g (2,-2)) (g (2,-1)) (g (2,0)) (g (1,1)) (g (0,2)) (g (-1,2))
      (g (-2,2)) (g (-2,1)) (g (-2,0)) (g (-1,-1)) (g (0,-2)) (g (1,-2))

/-- The unit vectors by number. -/
def unit : ℕ → Node
  | 0 => (1,0) | 1 => (0,1) | 2 => (-1,1) | 3 => (-1,0) | 4 => (0,-1) | _ => (1,-1)

/-- The pawn after the action with table value `a`, found from the global direction `k` on. -/
def app (u : Pawn) (k a : ℕ) : Pawn :=
  if 18 ≤ a then (u.1, if a = 18 then 0 else 1)
  else (u.1 + unit ((k + a / 3) % 6), if a % 3 = 0 then u.2 else if a % 3 = 1 then 0 else 1)

/-- **All results of an activation of `u` with fellows `a`, `b`**, over the six frames. -/
def res (H : Node → Bool) (u a b : Pawn) : List Pawn :=
  [0, 1, 2, 3, 4, 5].filterMap fun k =>
    (table.find (codeN (fun z => dig H a b (u.1 + z)) k)).map (app u k)

/-- The nodes of an area as a Boolean function. -/
def hasB (A : Area) (x : Node) : Bool := decide (A.Has x)

theorem codeN_eq (g : Node → ℕ) (r : ZMod 6) : codeN g r.val = horn
    (g (dirVec (r + 0))) (g (dirVec (r + 1))) (g (dirVec (r + 2)))
    (g (dirVec (r + 3))) (g (dirVec (r + 4))) (g (dirVec (r + 5)))
    (g (dirVec (r + 0) + dirVec (r + 0))) (g (dirVec (r + 0) + dirVec (r + 1)))
    (g (dirVec (r + 1) + dirVec (r + 1))) (g (dirVec (r + 1) + dirVec (r + 2)))
    (g (dirVec (r + 2) + dirVec (r + 2))) (g (dirVec (r + 2) + dirVec (r + 3)))
    (g (dirVec (r + 3) + dirVec (r + 3))) (g (dirVec (r + 3) + dirVec (r + 4)))
    (g (dirVec (r + 4) + dirVec (r + 4))) (g (dirVec (r + 4) + dirVec (r + 5)))
    (g (dirVec (r + 5) + dirVec (r + 5))) (g (dirVec (r + 5) + dirVec (r + 0))) := by
  fin_cases r <;> rfl

theorem app_dir : ∀ (k : ZMod 6) (n : Fin 6), dirVec (k + ldir n) = unit ((k.val + n) % 6) := by
  decide

/-- Distance one or two. -/
def N2 (u x : Node) : Prop := x ≠ u ∧ (-2 ≤ x.1 - u.1 ∧ x.1 - u.1 ≤ 2) ∧
  (-2 ≤ x.2 - u.2 ∧ x.2 - u.2 ≤ 2) ∧ -2 ≤ x.1 - u.1 + (x.2 - u.2) ∧ x.1 - u.1 + (x.2 - u.2) ≤ 2

/-- Distance one. -/
def N1 (u x : Node) : Prop := x ≠ u ∧ (-1 ≤ x.1 - u.1 ∧ x.1 - u.1 ≤ 1) ∧
  (-1 ≤ x.2 - u.2 ∧ x.2 - u.2 ≤ 1) ∧ -1 ≤ x.1 - u.1 + (x.2 - u.2) ∧ x.1 - u.1 + (x.2 - u.2) ≤ 1

instance (u x : Node) : Decidable (N2 u x) := by unfold N2; infer_instance
instance (u x : Node) : Decidable (N1 u x) := by unfold N1; infer_instance

theorem N2.symm {u x : Node} (h : N2 u x) : N2 x u := by
  obtain ⟨h0, h⟩ := h
  exact ⟨h0.symm, by omega, by omega, by omega, by omega⟩

/-- The box of displacements of size two. -/
def win : Finset Node := Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2

theorem mem_win {z : Node} (h1 : -2 ≤ z.1 ∧ z.1 ≤ 2) (h2 : -2 ≤ z.2 ∧ z.2 ≤ 2) : z ∈ win := by
  simp only [win, Finset.mem_product, Finset.mem_Icc]; exact ⟨h1, h2⟩

theorem two_dirs : ∀ z ∈ win, -2 ≤ z.1 + z.2 → z.1 + z.2 ≤ 2 →
    ∃ a b : ZMod 6, z = dirVec a + dirVec b := by decide +kernel

theorem one_dir : ∀ z ∈ win, z ≠ 0 → (-1 ≤ z.1 ∧ z.1 ≤ 1) → (-1 ≤ z.2 ∧ z.2 ≤ 1) →
    -1 ≤ z.1 + z.2 → z.1 + z.2 ≤ 1 → ∃ a : ZMod 6, z = dirVec a := by decide +kernel

theorem N2.dirs {u x : Node} (h : N2 u x) :
    ∃ a b : ZMod 6, x = u + (dirVec a + dirVec b) ∧ dirVec a + dirVec b ≠ 0 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  obtain ⟨a, b, hab⟩ := two_dirs (x - u) (mem_win h1 h2) h3 h4
  exact ⟨a, b, by rw [← hab]; abel, by rw [← hab]; exact sub_ne_zero.2 h0⟩

theorem N1.adj {u x : Node} (h : N1 u x) : lattice.Adj u x := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  obtain ⟨a, ha⟩ := one_dir (x - u)
    (mem_win ⟨le_trans (by decide) h1.1, le_trans h1.2 (by decide)⟩
      ⟨le_trans (by decide) h2.1, le_trans h2.2 (by decide)⟩) (sub_ne_zero.2 h0) h1 h2 h3 h4
  exact ⟨a, by rw [← ha]; abel⟩

/-- The displacement of a place for the rotation `r`. -/
def goff (r : ZMod 6) (m : Fin 18) : Node :=
  match place m with
  | (d, none) => dirVec (r + d)
  | (d, some e) => dirVec (r + d) + dirVec (r + e)

theorem goff_inj : ∀ (r : ZMod 6) (m n : Fin 18), goff r m = goff r n → m = n := by decide +kernel

theorem goff_sur : ∀ r : ZMod 6, ∀ z ∈ win, z ≠ 0 → -2 ≤ z.1 + z.2 → z.1 + z.2 ≤ 2 →
    ∃ m, z = goff r m := by decide +kernel

theorem ringC_look (A : Area) (s : Config 2) (i : Fin 3) (r : ZMod 6) (m : Fin 18) :
    ringC (look A s i ⟨r, false⟩) m =
      cell A s (s.shape i).head ⟨r, false⟩ ((s.shape i).head + goff r m) := by
  unfold ringC goff
  rcases place m with ⟨d, _ | e⟩
  · rfl
  · show cell A s (s.shape i).head ⟨r, false⟩
      ((s.shape i).head + dirVec (r + d) + dirVec (r + e)) = _
    rw [add_assoc]

/-! ### Reading particles -/

theorem at_some {s : Config 2} {x : Node} {j : Fin 3} (h : s.at x = some j) :
    s.alive j = true ∧ (s.shape j).head = x := by
  have := List.find?_some h
  simpa using this

theorem at_none {s : Config 2} {x : Node} (h : s.at x = none) (j : Fin 3)
    (ha : s.alive j = true) : (s.shape j).head ≠ x := by
  have hm : ∀ j : Fin 3, j ∈ ([0, 1, 2] : List (Fin 3)) := by decide
  have := List.find?_eq_none.1 h j (hm j)
  simpa [ha] using this

theorem at_eq {s : Config 2} {x : Node} {k : Fin 3} (ha : s.alive k = true)
    (hk : (s.shape k).head = x) (hu : ∀ l, s.alive l = true → (s.shape l).head = x → l = k) :
    s.at x = some k := by
  cases h : s.at x with
  | none => exact absurd hk (at_none h k ha)
  | some j => rw [hu j (at_some h).1 (at_some h).2]

theorem cell_isC {A : Area} {s : Config 2} {u x : Node} {o : LocalOrientation}
    (h : isC (cell A s u o x) = true) :
    x ≠ u ∧ ∃ l, s.alive l = true ∧ (s.shape l).tail = none ∧ (s.shape l).head = x := by
  unfold cell at h
  by_cases h1 : A.Has x
  · by_cases h2 : x = u
    · rw [ite_eq_right (not_not.2 h1), ite_eq_left h2] at h; simp [isC] at h
    · rw [ite_eq_right (not_not.2 h1), ite_eq_right h2] at h
      refine ⟨h2, ?_⟩
      cases h3 : s.at x with
      | none => simp [h3, isC] at h
      | some l =>
        refine ⟨l, (at_some h3).1, ?_, (at_some h3).2⟩
        cases h4 : (s.shape l).tail with
        | none => rfl
        | some y => simp [h3, h4, isC] at h
  · rw [ite_eq_left h1] at h; simp [isC] at h

theorem cell_contracted {A : Area} {s : Config 2} {u x : Node} {o : LocalOrientation} {k : Fin 3}
    (hx : A.Has x) (hu : x ≠ u) (hs : s.at x = some k) (ht : (s.shape k).tail = none) :
    cell A s u o x = .contracted (s.colour k) := by
  unfold cell
  rw [ite_eq_right (not_not.2 hx), ite_eq_right hu]
  simp [hs, ht]

/-- A particle that can see at most one contracted fellow stays. -/
theorem rule_null {A : Area} {s : Config 2} {i k : Fin 3}
    (h : ∀ j, s.alive j = true → (s.shape j).tail = none → j = i ∨ j = k) (r : ZMod 6) :
    rule (look A s i ⟨r, false⟩) = (none, .stay) := by
  unfold rule
  refine ite_eq_right ?_
  rintro ⟨m, n, hne, hm, hn⟩
  rw [ringC_look] at hm hn
  have key : ∀ x, isC (cell A s (s.shape i).head ⟨r, false⟩ x) = true → x = (s.shape k).head := by
    intro x hx
    obtain ⟨hu, l, ha, ht, hl⟩ := cell_isC hx
    rcases h l ha ht with h' | h'
    · exact absurd (by rw [← hl, h']) hu
    · rw [← hl, h']
  exact hne (goff_inj r m n (add_left_cancel ((key _ hm).trans (key _ hn).symm)))

theorem decision_null {A : Area} {s : Config 2} {i k : Fin 3}
    (h : ∀ j, s.alive j = true → (s.shape j).tail = none → j = i ∨ j = k) (r : ZMod 6) :
    decision repaired A s i ⟨r, false⟩ = (none, .stay) := by
  have hr := rule_null (A := A) h r
  unfold decision
  split
  · show ((rule (look A s i ⟨r, false⟩)).1,
      resolve A (s.shape i) ⟨r, false⟩ (rule (look A s i ⟨r, false⟩)).2) = _
    rw [hr]; rfl
  · rfl

/-- The configuration with the given contracted particles. -/
def cfgOf (f : Fin 3 → Pawn) : Config 2 := ⟨fun i => ⟨(f i).1, none⟩, fun i => (f i).2, fun _ => true⟩

/-- A decision that changes nothing for a particle of colour `c`. -/
def Null (c : Fin 2) (d : Decided 2) : Prop := d.2 = .stay ∧ d.1.getD c = c

/-- The decision `d` turns the pawn `u` into the pawn `p`. -/
def Does (A : Area) (u p : Pawn) (d : Decided 2) : Prop :=
  d.1.getD u.2 = p.2 ∧ ((p.1 = u.1 ∧ d.2 = .stay) ∨
    (lattice.Adj u.1 p.1 ∧ d.2 = if A.Has p.1 then .toward p.1 else .stay))

theorem three : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ l, l = i ∨ l = j ∨ l = k := by decide

theorem cdig_cell {A : Area} {f : Fin 3 → Pawn} {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (nij : N2 (f i).1 (f j).1) (nik : N2 (f i).1 (f k).1) (njk : N2 (f j).1 (f k).1)
    (o : LocalOrientation) (x : Node) :
    cdig (cell A (cfgOf f) (f i).1 o x) = dig (hasB A) (f j) (f k) x := by
  have hl : ∀ l, l = i ∨ l = j ∨ l = k := three i j k hij hik hjk
  by_cases h1 : A.Has x
  · have hb : ¬ hasB A x = false := by simp [hasB, h1]
    unfold dig
    rw [ite_eq_right hb]
    by_cases h2 : x = (f i).1
    · rw [ite_eq_right (h2 ▸ nij.1.symm), ite_eq_right (h2 ▸ nik.1.symm)]
      unfold cell
      rw [ite_eq_right (not_not.2 h1), ite_eq_left h2]; rfl
    · by_cases h3 : x = (f j).1
      · rw [ite_eq_left h3, cell_contracted (k := j) h1 h2 (at_eq rfl h3.symm ?_) rfl]
        · rfl
        · intro l _ hx
          replace hx : (f l).1 = x := hx
          rcases hl l with h | h | h
          · exact absurd (by rw [← hx, h]) h2
          · exact h
          · exact absurd (by rw [← h3, ← hx, h]) njk.1
      · rw [ite_eq_right h3]
        by_cases h4 : x = (f k).1
        · rw [ite_eq_left h4, cell_contracted (k := k) h1 h2 (at_eq rfl h4.symm ?_) rfl]
          · rfl
          · intro l _ hx
            replace hx : (f l).1 = x := hx
            rcases hl l with h | h | h
            · exact absurd (by rw [← hx, h]) h2
            · exact absurd (by rw [← hx, h]) h3
            · exact h
        · rw [ite_eq_right h4]
          have hn : (cfgOf f).at x = none := by
            cases hs : (cfgOf f).at x with
            | none => rfl
            | some l =>
              exfalso
              have hx : (f l).1 = x := (at_some hs).2
              rcases hl l with h | h | h
              · exact h2 (by rw [← hx, h])
              · exact h3 (by rw [← hx, h])
              · exact h4 (by rw [← hx, h])
          unfold cell
          rw [ite_eq_right (not_not.2 h1), ite_eq_right h2]
          simp [hn, cdig]
  · have hb : hasB A x = false := by simp [hasB, h1]
    unfold dig cell
    rw [ite_eq_left hb, ite_eq_left h1]; rfl

theorem vcode_look {A : Area} {f : Fin 3 → Pawn} {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (nij : N2 (f i).1 (f j).1) (nik : N2 (f i).1 (f k).1) (njk : N2 (f j).1 (f k).1)
    (r q : ZMod 6) : vcode (look A (cfgOf f) i ⟨r, false⟩) q =
      codeN (fun z => dig (hasB A) (f j) (f k) ((f i).1 + z)) (r + q).val := by
  have hc := cdig_cell (A := A) hij hik hjk nij nik njk ⟨r, false⟩
  have hn : ∀ d, cdig ((look A (cfgOf f) i ⟨r, false⟩).near d) =
      dig (hasB A) (f j) (f k) ((f i).1 + dirVec (r + d)) := fun d => hc _
  have hf : ∀ d e, cdig ((look A (cfgOf f) i ⟨r, false⟩).far d e) =
      dig (hasB A) (f j) (f k) ((f i).1 + (dirVec (r + d) + dirVec (r + e))) := by
    intro d e; rw [← add_assoc]; exact hc _
  rw [codeN_eq]
  unfold vcode
  simp only [hn, hf, add_assoc]

theorem two_look {A : Area} {f : Fin 3 → Pawn} {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (nij : N2 (f i).1 (f j).1) (nik : N2 (f i).1 (f k).1) (njk : N2 (f j).1 (f k).1)
    (hj : A.Has (f j).1) (hk : A.Has (f k).1) (r : ZMod 6) :
    Two (look A (cfgOf f) i ⟨r, false⟩) := by
  have key : ∀ l, N2 (f i).1 (f l).1 → A.Has (f l).1 → (∀ l', (f l').1 = (f l).1 → l' = l) →
      ∃ m, (f l).1 = (f i).1 + goff r m ∧ isC (ringC (look A (cfgOf f) i ⟨r, false⟩) m) = true := by
    intro l hn hl hu
    obtain ⟨h0, h1, h2, h3, h4⟩ := hn
    obtain ⟨m, hm⟩ := goff_sur r ((f l).1 - (f i).1) (mem_win h1 h2) (sub_ne_zero.2 h0) h3 h4
    have hm' : (f l).1 = (f i).1 + goff r m := by rw [← hm]; abel
    refine ⟨m, hm', ?_⟩
    rw [ringC_look]
    show isC (cell A (cfgOf f) (f i).1 _ ((f i).1 + goff r m)) = true
    rw [← hm', cell_contracted (k := l) hl h0 (at_eq rfl rfl fun l' _ h => hu l' h) rfl]
    rfl
  have cover := three i j k hij hik hjk
  have uj : ∀ l', (f l').1 = (f j).1 → l' = j := by
    intro l' he
    rcases cover l' with h | h | h
    · rw [h] at he; exact absurd he.symm nij.1
    · exact h
    · rw [h] at he; exact absurd he njk.1
  have uk : ∀ l', (f l').1 = (f k).1 → l' = k := by
    intro l' he
    rcases cover l' with h | h | h
    · rw [h] at he; exact absurd he.symm nik.1
    · rw [h] at he; exact absurd he.symm njk.1
    · exact h
  obtain ⟨m, hm, cm⟩ := key j nij hj uj
  obtain ⟨n, hn, cn⟩ := key k nik hk uk
  exact ⟨m, n, fun h => njk.1 (by rw [hm, hn, h]), cm, cn⟩

/-- **The decision of a contracted particle, in every frame, is one of `res`.** -/
theorem decision_rest {A : Area} {f : Fin 3 → Pawn} {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (nij : N2 (f i).1 (f j).1) (nik : N2 (f i).1 (f k).1) (njk : N2 (f j).1 (f k).1)
    (hj : A.Has (f j).1) (hk : A.Has (f k).1) (r : ZMod 6) :
    (res (hasB A) (f i) (f j) (f k) = [] ∧
      decision repaired A (cfgOf f) i ⟨r, false⟩ = (none, .stay)) ∨
    ∃ p ∈ res (hasB A) (f i) (f j) (f k),
      Does A (f i) p (decision repaired A (cfgOf f) i ⟨r, false⟩) := by
  have hd : decision repaired A (cfgOf f) i ⟨r, false⟩ =
      ((rule (look A (cfgOf f) i ⟨r, false⟩)).1,
        resolve A ⟨(f i).1, none⟩ ⟨r, false⟩ (rule (look A (cfgOf f) i ⟨r, false⟩)).2) := by
    unfold decision; exact ite_eq_left rfl
  rw [hd]
  unfold rule
  rw [ite_eq_left (two_look hij hik hjk nij nik njk hj hk r)]
  simp only [vcode_look hij hik hjk nij nik njk]
  cases hs : dirs.findSome? fun q => (table.find (codeN (fun z => dig (hasB A) (f j) (f k)
      ((f i).1 + z)) (r + q).val)).map (act q) with
  | none =>
    refine Or.inl ⟨?_, rfl⟩
    rw [List.findSome?_eq_none_iff] at hs
    unfold res
    rw [List.filterMap_eq_nil_iff]
    intro n hn
    have hq : ∃ q ∈ dirs, (r + q).val = n := by
      have : ∀ r : ZMod 6, ∀ n ∈ [0, 1, 2, 3, 4, 5], ∃ q ∈ dirs, (r + q).val = n := by decide
      exact this r n hn
    obtain ⟨q, hq, rfl⟩ := hq
    have := hs q hq
    rw [Option.map_eq_none_iff] at this ⊢
    exact this
  | some b =>
    obtain ⟨q, -, hq⟩ := List.exists_of_findSome?_eq_some hs
    rw [Option.map_eq_some_iff] at hq
    obtain ⟨a, ha, rfl⟩ := hq
    refine Or.inr ⟨app (f i) (r + q).val a, ?_, ?_⟩
    · unfold res
      rw [List.mem_filterMap]
      refine ⟨(r + q).val, ?_, by rw [ha]; rfl⟩
      have : ∀ n : ZMod 6, n.val ∈ [0, 1, 2, 3, 4, 5] := by decide
      exact this _
    · show Does A (f i) (app (f i) (r + q).val a)
        ((act q a).1, resolve A ⟨(f i).1, none⟩ ⟨r, false⟩ (act q a).2)
      unfold app act
      by_cases h18 : 18 ≤ a
      · rw [ite_eq_left h18, ite_eq_left h18]
        exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
      · rw [ite_eq_right h18, ite_eq_right h18]
        have hu : unit (((r + q).val + a / 3) % 6) = dirVec (r + (q + ldir (a / 3))) := by
          rw [← add_assoc]
          exact (app_dir (r + q) ⟨a / 3, by omega⟩).symm
        rw [hu]
        refine ⟨?_, Or.inr ⟨⟨_, rfl⟩, rfl⟩⟩
        by_cases h0 : a % 3 = 0
        · simp [h0]
        · simp [h0]

/-! ## The walk -/

/-- The particle `u` with fellows `a`, `b` changes nothing, in every frame. -/
def Idle (H : Node → Bool) (u a b : Pawn) : Prop := ∀ p ∈ res H u a b, p = u

/-- **One safe step**: `q` and `r` are idle, `p` acts in every frame, and each of its results is a new
colour or a move to a free node of the area, next to one fellow and within distance 2 of both. -/
def Good (H : Node → Bool) (p q r : Pawn) : Prop :=
  (N2 p.1 q.1 ∧ N2 p.1 r.1 ∧ N2 q.1 r.1) ∧ Idle H q p r ∧ Idle H r p q ∧ res H p q r ≠ [] ∧
    ∀ x ∈ res H p q r, x ≠ p ∧ (x.1 = p.1 ∨
      (H x.1 = true ∧ N2 x.1 q.1 ∧ N2 x.1 r.1 ∧ (N1 q.1 x.1 ∨ N1 r.1 x.1)))

instance (H : Node → Bool) (u a b : Pawn) : Decidable (Idle H u a b) := by
  unfold Idle; infer_instance
instance (H : Node → Bool) (p q r : Pawn) : Decidable (Good H p q r) := by
  unfold Good; infer_instance

/-- **The walk enters `h`**, whatever the frames: after finitely many safe steps the moving particle is
on `h`. -/
inductive Hits (A : Area) (h : Node) : (Fin 3 → Pawn) → Prop
  | step (f : Fin 3 → Pawn) (m i j : Fin 3) (hmi : m ≠ i) (hmj : m ≠ j) (hij : i ≠ j)
      (good : Good (hasB A) (f m) (f i) (f j))
      (next : ∀ p ∈ res (hasB A) (f m) (f i) (f j), p.1 ≠ h → Hits A h (Function.update f m p)) :
      Hits A h f

/-! ## From the walk to every admissible run -/

section Run

/-- The configuration is `C`, the pending decision of `m` satisfies `Q`, and what the others have pending
changes nothing. -/
structure Phase (C : Config 2) (m : Fin 3) (Q : Option (Decided 2) → Prop) (s : State 2) : Prop where
  cfg : s.cfg = C
  mover : Q (s.pending m)
  rest : ∀ i ≠ m, ∀ d, s.pending i = some d → Null (C.colour i) d

/-- Every particle but `m` stays as it is in `C`. -/
def Bystand (A : Area) (h : Node) (C : Config 2) (m : Fin 3) : Prop :=
  ∀ i ≠ m, C.alive i = true ∧ (C.shape i).tail = none ∧ (C.shape i).head ≠ h ∧
    ∀ r : ZMod 6, Null (C.colour i) (decision repaired A C i ⟨r, false⟩)

theorem act_null {s : Config 2} {h : Node} {i : Fin 3} (ha : s.alive i = true)
    (ht : (s.shape i).tail = none) (hh : (s.shape i).head ≠ h) {d : Decided 2}
    (hd : Null (s.colour i) d) : s.act h i ha d = s := by
  obtain ⟨a, b⟩ := d
  obtain ⟨hb, hc⟩ := hd
  change b = .stay at hb
  change a.getD (s.colour i) = s.colour i at hc
  subst hb
  have hm : Silbot.moveShape s.living ⟨i, ha⟩ .stay = s.shape i := by
    simp [Silbot.moveShape, Config.living, ht]
  have hl : decide ((s.shape i).head ≠ h) = s.alive i := by simp [ha, hh]
  simp only [Config.act, hm, hc, hl, Function.update_eq_self]

theorem Phase.keep {w : World} {o : Fin 3 → LocalOrientation} (ho : CommonChirality o) {C : Config 2}
    {m : Fin 3} {Q : Option (Decided 2) → Prop} (hb : Bystand w.area w.hole C m) {s : State 2}
    (hs : Phase C m Q s) (e : Silbot.Event (Fin 3)) (h1 : e ≠ .look m) (h2 : e ≠ .move m) :
    Phase C m Q (State.step repaired w o s e) := by
  obtain ⟨cfg, pend⟩ := s
  obtain ⟨hc, hQ, hr⟩ := hs
  change cfg = C at hc
  subst hc
  change Q (pend m) at hQ
  change ∀ i ≠ m, ∀ d, pend i = some d → Null (cfg.colour i) d at hr
  have upd : ∀ i ≠ m, ∀ a : Option (Decided 2), (∀ d, a = some d → Null (cfg.colour i) d) →
      Phase cfg m Q ⟨cfg, Function.update pend i a⟩ := by
    intro i hi a ha
    refine ⟨rfl, ?_, ?_⟩
    · show Q (Function.update pend i a m)
      rw [Function.update_of_ne hi.symm]; exact hQ
    · intro l hl d hd
      change Function.update pend i a l = some d at hd
      by_cases hli : l = i
      · subst hli; rw [Function.update_self] at hd; exact ha d hd
      · rw [Function.update_of_ne hli] at hd; exact hr l hl d hd
  cases e with
  | idle => exact ⟨rfl, hQ, hr⟩
  | look i =>
    have hi : i ≠ m := fun h => h1 (by rw [h])
    by_cases h : cfg.alive i = true ∧ pend i = none
    · rw [step_look (s := ⟨cfg, pend⟩) repaired w o h.1 h.2]
      refine upd i hi _ fun d hd => ?_
      rw [← Option.some.inj hd, oriented (ho i)]
      exact (hb i hi).2.2.2 _
    · rw [step_look_idle (s := ⟨cfg, pend⟩) repaired w o h]; exact ⟨rfl, hQ, hr⟩
  | move i =>
    have hi : i ≠ m := fun h => h2 (by rw [h])
    cases hp : pend i with
    | none =>
      rw [step_move_idle (s := ⟨cfg, pend⟩) repaired w o (Or.inr hp)]; exact ⟨rfl, hQ, hr⟩
    | some d =>
      obtain ⟨ha, ht, hh, -⟩ := hb i hi
      rw [step_move (s := ⟨cfg, pend⟩) repaired w o ha hp, act_null ha ht hh (hr i hi d hp)]
      exact upd i hi none fun d hd => nomatch hd

/-- Fairness brings the awaited event, and what every other event keeps still holds then. -/
theorem await {w : World} {r : Silbot.Run (Fin 3)} {e : Silbot.Event (Fin 3)} {I : State 2 → Prop}
    (hI : ∀ t, I (states repaired w r t) → r.ev t ≠ e → I (states repaired w r (t + 1))) :
    ∀ n t, I (states repaired w r t) → r.ev (t + n) = e →
      ∃ v ≥ t, r.ev v = e ∧ I (states repaired w r v) := by
  intro n
  induction n with
  | zero => exact fun t h he => ⟨t, le_rfl, he, h⟩
  | succ n ih =>
    intro t h he
    by_cases h' : r.ev t = e
    · exact ⟨t, le_rfl, h', h⟩
    · obtain ⟨v, hv, h2⟩ := ih (t + 1) (hI t h h') (by rw [← he]; congr 1; omega)
      exact ⟨v, by omega, h2⟩

/-- The mover `m` is expanded toward the node of `p`, with the colour of `p`. -/
def expd (f : Fin 3 → Pawn) (m : Fin 3) (p : Pawn) : Config 2 :=
  ⟨Function.update (fun i => ⟨(f i).1, none⟩) m ⟨(f m).1, some p.1⟩,
    Function.update (fun i => (f i).2) m p.2, fun _ => true⟩

/-- The mover `m` has been destroyed on the node of `p`. -/
def dead (f : Fin 3 → Pawn) (m : Fin 3) (p : Pawn) : Config 2 :=
  ⟨Function.update (fun i => ⟨(f i).1, none⟩) m ⟨p.1, none⟩,
    Function.update (fun i => (f i).2) m p.2, Function.update (fun _ => true) m false⟩

theorem act_colour {f : Fin 3 → Pawn} {m : Fin 3} {p : Pawn} {h : Node} {d : Decided 2}
    (ha : (cfgOf f).alive m = true) (h1 : p.1 = (f m).1) (h2 : d.2 = .stay)
    (h3 : d.1.getD (f m).2 = p.2) (hh : p.1 ≠ h) :
    (cfgOf f).act h m ha d = cfgOf (Function.update f m p) := by
  have hm : Silbot.moveShape (cfgOf f).living ⟨m, ha⟩ d.2 = ⟨p.1, none⟩ := by
    rw [h2, h1]; rfl
  unfold Config.act
  simp only [hm]
  unfold cfgOf
  simp only [Config.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext l <;> by_cases hl : l = m
  · subst hl; simp
  · simp [Function.update_of_ne hl]
  · subst hl; simpa using h3
  · simp [Function.update_of_ne hl]
  · subst hl; simpa using hh
  · simp [Function.update_of_ne hl]

theorem act_expand' {f : Fin 3 → Pawn} {m : Fin 3} {p : Pawn} {h : Node} {d : Decided 2}
    (ha : (cfgOf f).alive m = true) (h1 : lattice.Adj (f m).1 p.1) (h2 : d.2 = .toward p.1)
    (h3 : d.1.getD (f m).2 = p.2) (hh : (f m).1 ≠ h) :
    (cfgOf f).act h m ha d = expd f m p := by
  have hm : Silbot.moveShape (cfgOf f).living ⟨m, ha⟩ d.2 = ⟨(f m).1, some p.1⟩ := by
    rw [h2]
    refine Silbot.expand_on_free_edge _ _ _ rfl h1 ?_
    rintro ⟨⟨j, hj⟩, hu⟩
    simp [Silbot.Uses, Config.living, cfgOf] at hu
  unfold Config.act
  simp only [hm]
  unfold cfgOf expd
  simp only [Config.mk.injEq]
  refine ⟨trivial, ?_, ?_⟩
  · rw [← h3]
  · funext l
    by_cases hl : l = m
    · subst hl; simpa using hh
    · simp [Function.update_of_ne hl]

theorem act_contract {f : Fin 3 → Pawn} {m : Fin 3} {p : Pawn} {h : Node}
    (ha : (expd f m p).alive m = true) (hfree : ∀ j ≠ m, (f j).1 ≠ p.1) (hne : (f m).1 ≠ p.1) :
    (expd f m p).act h m ha (none, .stay) =
      if p.1 = h then dead f m p else cfgOf (Function.update f m p) := by
  have hm : Silbot.moveShape (expd f m p).living ⟨m, ha⟩ .stay = ⟨p.1, none⟩ := by
    refine Silbot.contract_forced _ _ _ _ (by simp [Config.living, expd]) ?_
    rintro ⟨⟨j, hj⟩, hu⟩
    by_cases hjm : j = m
    · subst hjm; exact hne (by simpa [Config.living, expd] using hu)
    · exact hfree j hjm (by simpa [Config.living, expd, Function.update_of_ne hjm] using hu)
  unfold Config.act
  simp only [hm]
  split_ifs with hp
  · unfold expd dead
    simp [hp]
  · unfold expd cfgOf
    simp only [Config.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> funext l <;> by_cases hl : l = m
    · subst hl; simp
    · simp [Function.update_of_ne hl]
    · subst hl; simp
    · simp [Function.update_of_ne hl]
    · subst hl; simpa using hp
    · simp [Function.update_of_ne hl]

/-! ### The output of the survivors -/

/-- The linear map that sends direction `d` to direction `r + d`. -/
def lin (r : ZMod 6) (z : Node) : Node :=
  (z.1 * (dirVec r).1 + z.2 * (dirVec (r + 1)).1, z.1 * (dirVec r).2 + z.2 * (dirVec (r + 1)).2)

theorem lin_add (r : ZMod 6) (y z : Node) : lin r (y + z) = lin r y + lin r z := by
  unfold lin
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

theorem lin_dir : ∀ r d : ZMod 6, lin r (dirVec d) = dirVec (r + d) := by decide +kernel

theorem sum_ne : ∀ r a b : ZMod 6, dirVec a + dirVec b ≠ 0 →
    dirVec (r + a) + dirVec (r + b) ≠ 0 := by decide +kernel

/-- **After the destruction each survivor `i` meets the goal.** -/
theorem goal_met {w : World} {s : Config 2} {i k : Fin 3} (hi : s.alive i = true)
    (hk : s.alive k = true) (hkt : (s.shape k).tail = none)
    (only : ∀ l, s.alive l = true → l = i ∨ l = k) (hn : N2 (s.shape i).head (s.shape k).head)
    (hA : w.area.Has (s.shape k).head) (hh : N2 (s.shape i).head w.hole)
    (adj : lattice.Adj (s.shape i).head w.hole ∨ lattice.Adj (s.shape k).head w.hole) (r : ZMod 6) :
    GoalAt repaired w s i ⟨r, false⟩ .proximity := by
  have walk1 : ∀ u : Node, ∀ a, walk ⟨r, false⟩ u [a] = u + dirVec (r + a) := fun _ _ => rfl
  have walk2 : ∀ u : Node, ∀ a b, walk ⟨r, false⟩ u [a, b] = u + dirVec (r + a) + dirVec (r + b) :=
    fun _ _ _ => rfl
  have back : ∀ a : ZMod 6, r + (-r + a) = a := fun a => add_neg_cancel_left r a
  have far_eq : ∀ d e, (look w.area s i ⟨r, false⟩).far d e = cell w.area s (s.shape i).head ⟨r, false⟩
      ((s.shape i).head + dirVec (r + d) + dirVec (r + e)) := fun _ _ => rfl
  show w.hole ∈ (outRule (look w.area s i ⟨r, false⟩)).image (walk ⟨r, false⟩ (s.shape i).head) ∧
    ∀ x ∈ (outRule (look w.area s i ⟨r, false⟩)).image (walk ⟨r, false⟩ (s.shape i).head),
      InN2 (s.shape i).head x ∧ ∃ j, s.alive j = true ∧ lattice.Adj (s.shape j).head x
  constructor
  · rw [Finset.mem_image]
    rcases adj with ⟨a, ha⟩ | ⟨g, hg⟩
    · refine ⟨[-r + a], ?_, by rw [walk1, back, ha]⟩
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · obtain ⟨a, b, hab, h0⟩ := hh.dirs
      obtain ⟨d, e, hde, -⟩ := hn.dirs
      refine ⟨[-r + a, -r + b], ?_, by rw [walk2, back, back, hab, add_assoc]⟩
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(-r + a, -r + b), ?_, rfl⟩)
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, sum_ne _ _ _ h0, -r + d, -r + e, -r + g, ?_, ?_⟩
      · rw [far_eq, back, back, add_assoc, ← hde, cell_contracted (k := k) hA hn.1 ?_ hkt]
        · rfl
        · refine at_eq hk rfl fun l hl hx => (only l hl).resolve_left fun h => ?_
          rw [h] at hx
          exact hn.1 hx.symm
      · have he : dirVec a + dirVec b = dirVec d + dirVec e + dirVec g := by
          have := hab.symm.trans hg
          rw [hde, add_assoc] at this
          exact add_left_cancel this
        have := congrArg (lin (-r)) he
        simpa only [lin_add, lin_dir] using this
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    rcases Finset.mem_union.1 hl with hl | hl
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hl
      rw [walk1]
      refine ⟨⟨?_, r + a, Or.inl rfl⟩, i, hi, r + a, rfl⟩
      have : ∀ d : ZMod 6, dirVec d ≠ 0 := by decide
      simpa using this (r + a)
    · obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.1 hl
      obtain ⟨-, h0, d, e, g, hc, he⟩ := Finset.mem_filter.1 hp
      change dirVec a + dirVec b ≠ 0 at h0
      change dirVec a + dirVec b = _ at he
      rw [walk2]
      refine ⟨⟨?_, r + a, Or.inr ⟨r + b, rfl⟩⟩, ?_⟩
      · rw [add_assoc]; simpa using sum_ne r a b h0
      · rw [far_eq] at hc
        obtain ⟨-, l, ha, -, hx⟩ := cell_isC hc
        refine ⟨l, ha, r + g, ?_⟩
        have := congrArg (lin r) he
        simp only [lin_add, lin_dir] at this
        rw [hx, add_assoc, this]; abel

/-- **The main lemma**: if the walk enters the black hole, every admissible run is solved. -/
theorem solved_of_hits {w : World} {r : Silbot.Run (Fin 3)} (hr : Admissible repaired w r)
    {f : Fin 3 → Pawn} (H : Hits w.area w.hole f) :
    (∀ i, w.area.Has (f i).1 ∧ (f i).1 ≠ w.hole) →
    ∀ t, (states repaired w r t).cfg = cfgOf f →
      (∀ i d, (states repaired w r t).pending i = some d → Null (f i).2 d) →
      ∃ t', SolvedFrom .proximity repaired w r t' := by
  obtain ⟨ho, hph, hf⟩ := hr
  induction H with
  | step f m i j hmi hmj hij hG _ ih =>
  intro safe t ht hpt
  obtain ⟨⟨nmi, nmj, nij⟩, idi, idj, hne, hres⟩ := hG
  have hcases := three m i j hmi hmj hij
  have only : ∀ l, l ≠ m → l = i ∨ l = j := fun l hl => (hcases l).resolve_left hl
  have nullOf : ∀ (u : Pawn) (d : Decided 2), Does w.area u u d → Null u.2 d := by
    rintro u d ⟨h1, ⟨-, h2⟩ | ⟨h2, -⟩⟩
    · exact ⟨h2, h1⟩
    · exact absurd h2 (SimpleGraph.irrefl lattice)
  have nulli : ∀ q : ZMod 6, Null (f i).2 (decision repaired w.area (cfgOf f) i ⟨q, false⟩) := by
    intro q
    rcases decision_rest (A := w.area) hmi.symm hij hmj nmi.symm nij nmj (safe m).1 (safe j).1 q with
      ⟨-, h⟩ | ⟨p, hp, h⟩
    · rw [h]; exact ⟨rfl, rfl⟩
    · rw [idi p hp] at h; exact nullOf _ _ h
  have nullj : ∀ q : ZMod 6, Null (f j).2 (decision repaired w.area (cfgOf f) j ⟨q, false⟩) := by
    intro q
    rcases decision_rest (A := w.area) hmj.symm hij.symm hmi nmj.symm nij.symm nmi (safe m).1
      (safe i).1 q with ⟨-, h⟩ | ⟨p, hp, h⟩
    · rw [h]; exact ⟨rfl, rfl⟩
    · rw [idj p hp] at h; exact nullOf _ _ h
  -- the two others stay while nobody is expanded
  have by1 : Bystand w.area w.hole (cfgOf f) m := by
    intro l hl
    refine ⟨rfl, rfl, (safe l).2, ?_⟩
    rcases only l hl with h | h
    · rw [h]; exact nulli
    · rw [h]; exact nullj
  -- 1. wait until the mover looks
  obtain ⟨⟨u, hu, hlook⟩, -⟩ := hf m t
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨t1, -, hl1, P1⟩ := await (w := w) (r := r) (e := .look m)
    (I := Phase (cfgOf f) m fun o => ∀ d, o = some d → Null (f m).2 d)
    (fun t P he => by
      by_cases he' : r.ev t = .move m
      · show Phase _ _ _ (State.step repaired w r.orient (states repaired w r t) (r.ev t))
        rw [he']
        generalize states repaired w r t = s at P
        obtain ⟨cfg, pend⟩ := s
        obtain ⟨hc, hQ, hrr⟩ := P
        change cfg = cfgOf f at hc
        subst hc
        cases hp : pend m with
        | none =>
          rw [step_move_idle (s := ⟨cfgOf f, pend⟩) repaired w _ (Or.inr hp)]
          exact ⟨rfl, hQ, hrr⟩
        | some d =>
          rw [step_move (s := ⟨cfgOf f, pend⟩) repaired w _ rfl hp,
            act_null (s := cfgOf f) rfl rfl (safe m).2 (hQ d hp)]
          refine ⟨rfl, ?_, fun l hl d hd => hrr l hl d ?_⟩
          · intro d hd
            change Function.update pend m none m = some d at hd
            rw [Function.update_self] at hd; exact nomatch hd
          · change Function.update pend m none l = some d at hd
            rwa [Function.update_of_ne hl] at hd
      · exact P.keep ho by1 _ he he')
    n t ⟨ht, hpt m, fun l _ => hpt l⟩ hlook
  -- its decision
  obtain ⟨p, hp, hdoes⟩ : ∃ p ∈ res (hasB w.area) (f m) (f i) (f j),
      Does w.area (f m) p (decision repaired w.area (cfgOf f) m (r.orient m)) := by
    rw [oriented (ho m)]
    rcases decision_rest (A := w.area) hmi hmj hij nmi nmj nij (safe i).1 (safe j).1
      (r.orient m).rot with ⟨h, -⟩ | h
    · exact absurd h hne
    · exact h
  obtain ⟨-, hpos⟩ := hres p hp
  generalize hdec : decision repaired w.area (cfgOf f) m (r.orient m) = dec at hdoes
  have P2 : Phase (cfgOf f) m (fun o => o = some dec) (states repaired w r (t1 + 1)) := by
    have hnone : (states repaired w r t1).pending m = none :=
      (hph t1 m (by rw [P1.cfg]; rfl)).1 hl1
    show Phase _ _ _ (State.step repaired w r.orient (states repaired w r t1) (r.ev t1))
    rw [hl1, step_look repaired w _ (by rw [P1.cfg]; rfl) hnone]
    refine ⟨P1.cfg, ?_, fun l hl d hd => P1.rest l hl d ?_⟩
    · show Function.update _ m _ m = _
      rw [Function.update_self, P1.cfg, hdec]
    · change Function.update (states repaired w r t1).pending m _ l = some d at hd
      rwa [Function.update_of_ne hl] at hd
  -- 2. wait until it moves
  obtain ⟨-, ⟨u, hu, hmove⟩⟩ := hf m (t1 + 1)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨t2, -, hl2, P3⟩ := await (w := w) (r := r) (e := .move m)
    (I := Phase (cfgOf f) m fun o => o = some dec)
    (fun t P he => by
      by_cases he' : r.ev t = .look m
      · show Phase _ _ _ (State.step repaired w r.orient (states repaired w r t) (r.ev t))
        rw [he', step_look_idle repaired w _ fun h => nomatch P.mover.symm.trans h.2]
        exact P
      · exact P.keep ho by1 _ he' he)
    n (t1 + 1) P2 hmove
  have pend_after : ∀ l d, Function.update (states repaired w r t2).pending m none l = some d →
      l ≠ m ∧ Null (f l).2 d := by
    intro l d hd
    by_cases hl : l = m
    · rw [hl, Function.update_self] at hd; exact nomatch hd
    · rw [Function.update_of_ne hl] at hd; exact ⟨hl, P3.rest l hl d hd⟩
  have hstep : ∀ C, (∀ ha, (cfgOf f).act w.hole m ha dec = C) →
      states repaired w r (t2 + 1) =
        ⟨C, Function.update (states repaired w r t2).pending m none⟩ := by
    intro C hC
    show State.step repaired w r.orient (states repaired w r t2) (r.ev t2) = _
    have hcfg := P3.cfg
    have hmov := P3.mover
    rw [hl2]
    generalize states repaired w r t2 = s at hcfg hmov
    obtain ⟨cfg, pend⟩ := s
    change cfg = cfgOf f at hcfg
    subst hcfg
    rw [step_move (s := ⟨cfgOf f, pend⟩) repaired w _ rfl hmov]
    exact congrArg (fun c => State.mk c (Function.update pend m none)) (hC rfl)
  -- the next configuration of the walk is reached
  have goOn : p.1 ≠ w.hole → w.area.Has p.1 → ∀ t3,
      (states repaired w r t3).cfg = cfgOf (Function.update f m p) →
      (∀ l d, (states repaired w r t3).pending l = some d → l ≠ m ∧ Null (f l).2 d) →
      ∃ t', SolvedFrom .proximity repaired w r t' := by
    intro hpo hpA t3 hc hq
    refine ih p hp hpo ?_ t3 hc ?_
    · intro l
      by_cases hl : l = m
      · rw [hl, Function.update_self]; exact ⟨hpA, hpo⟩
      · rw [Function.update_of_ne hl]; exact safe l
    · intro l d hd
      obtain ⟨hl, hn⟩ := hq l d hd
      rw [Function.update_of_ne hl]; exact hn
  obtain ⟨hcol, ⟨hsame, hstay⟩ | ⟨hadj, hto⟩⟩ := hdoes
  · -- a new colour only
    have hh : p.1 ≠ w.hole := by rw [hsame]; exact (safe m).2
    have hs := hstep _ fun ha => act_colour ha hsame hstay hcol hh
    exact goOn hh (by rw [hsame]; exact (safe m).1) (t2 + 1) (by rw [hs])
      (by rw [hs]; exact pend_after)
  · -- an expansion
    have hne' : p.1 ≠ (f m).1 := hadj.ne'
    obtain ⟨hA, npi, npj, hnext⟩ := hpos.resolve_left hne'
    have hpA : w.area.Has p.1 := by simpa [hasB] using hA
    rw [ite_eq_left hpA] at hto
    have hs := hstep _ fun ha => act_expand' ha hadj hto hcol (safe m).2
    have hfree : ∀ l ≠ m, (f l).1 ≠ p.1 := by
      intro l hl
      rcases only l hl with h | h
      · rw [h]; exact npi.1
      · rw [h]; exact npj.1
    have exp_tail : ((expd f m p).shape m).tail = some p.1 := by simp [expd]
    have exp_other : ∀ l ≠ m, (expd f m p).shape l = ⟨(f l).1, none⟩ := by
      intro l hl; simp [expd, Function.update_of_ne hl]
    have exp_col : ∀ l ≠ m, (expd f m p).colour l = (f l).2 := by
      intro l hl; simp [expd, Function.update_of_ne hl]
    -- the fellow of a bystander
    have fellow : ∀ l ≠ m, ∃ k, ∀ a, a ≠ m → a = l ∨ a = k := by
      intro l hl
      rcases only l hl with h | h
      · exact ⟨j, fun a ha => by rw [h]; exact only a ha⟩
      · exact ⟨i, fun a ha => by rw [h]; exact (only a ha).symm⟩
    have by2 : Bystand w.area w.hole (expd f m p) m := by
      intro l hl
      refine ⟨rfl, by rw [exp_other l hl], by rw [exp_other l hl]; exact (safe l).2, fun q => ?_⟩
      obtain ⟨k, hk⟩ := fellow l hl
      rw [decision_null (k := k) (fun a _ hat => hk a fun h => by
        rw [h, exp_tail] at hat; exact nomatch hat)]
      exact ⟨rfl, rfl⟩
    have P4 : Phase (expd f m p) m (fun o => o = none) (states repaired w r (t2 + 1)) := by
      rw [hs]
      refine ⟨rfl, Function.update_self .., fun l hl d hd => ?_⟩
      rw [exp_col l hl]; exact (pend_after l d hd).2
    -- 3. wait until it looks again
    obtain ⟨⟨u, hu, hlook⟩, -⟩ := hf m (t2 + 1)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hu
    obtain ⟨t3, -, hl3, P5⟩ := await (w := w) (r := r) (e := .look m)
      (I := Phase (expd f m p) m fun o => o = none)
      (fun t P he => by
        by_cases he' : r.ev t = .move m
        · show Phase _ _ _ (State.step repaired w r.orient (states repaired w r t) (r.ev t))
          rw [he', step_move_idle repaired w _ (Or.inr P.mover)]
          exact P
        · exact P.keep ho by2 _ he he')
      n (t2 + 1) P4 hlook
    have P6 : Phase (expd f m p) m (fun o => o = some (none, .stay))
        (states repaired w r (t3 + 1)) := by
      show Phase _ _ _ (State.step repaired w r.orient (states repaired w r t3) (r.ev t3))
      rw [hl3, step_look repaired w _ (by rw [P5.cfg]; rfl) P5.mover]
      refine ⟨P5.cfg, ?_, fun l hl d hd => P5.rest l hl d ?_⟩
      · show Function.update _ m _ m = _
        rw [Function.update_self, P5.cfg]
        unfold decision
        rw [ite_eq_right (by rw [exp_tail]; exact fun h => nomatch h)]
      · change Function.update (states repaired w r t3).pending m _ l = some d at hd
        rwa [Function.update_of_ne hl] at hd
    -- 4. wait until it contracts
    obtain ⟨-, ⟨u, hu, hmove⟩⟩ := hf m (t3 + 1)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hu
    obtain ⟨t4, -, hl4, P7⟩ := await (w := w) (r := r) (e := .move m)
      (I := Phase (expd f m p) m fun o => o = some (none, .stay))
      (fun t P he => by
        by_cases he' : r.ev t = .look m
        · show Phase _ _ _ (State.step repaired w r.orient (states repaired w r t) (r.ev t))
          rw [he', step_look_idle repaired w _ fun h => nomatch P.mover.symm.trans h.2]
          exact P
        · exact P.keep ho by2 _ he' he)
      n (t3 + 1) P6 hmove
    have hs4 : states repaired w r (t4 + 1) =
        ⟨if p.1 = w.hole then dead f m p else cfgOf (Function.update f m p),
          Function.update (states repaired w r t4).pending m none⟩ := by
      show State.step repaired w r.orient (states repaired w r t4) (r.ev t4) = _
      have hcfg := P7.cfg
      have hmov := P7.mover
      rw [hl4]
      generalize states repaired w r t4 = s at hcfg hmov
      obtain ⟨cfg, pend⟩ := s
      change cfg = expd f m p at hcfg
      subst hcfg
      rw [step_move (s := ⟨expd f m p, pend⟩) repaired w _ rfl hmov, act_contract rfl hfree hne'.symm]
    have pend4 : ∀ l d, Function.update (states repaired w r t4).pending m none l = some d →
        l ≠ m ∧ Null (f l).2 d := by
      intro l d hd
      by_cases hl : l = m
      · rw [hl, Function.update_self] at hd; exact nomatch hd
      · rw [Function.update_of_ne hl] at hd
        have := P7.rest l hl d hd
        rw [exp_col l hl] at this
        exact ⟨hl, this⟩
    by_cases hh : p.1 = w.hole
    · -- the mover is destroyed
      rw [ite_eq_left hh] at hs4
      have dead_m : (dead f m p).alive m = false := by simp [dead]
      have dead_alive : ∀ l ≠ m, (dead f m p).alive l = true := by
        intro l hl; simp [dead, Function.update_of_ne hl]
      have dead_shape : ∀ l ≠ m, (dead f m p).shape l = ⟨(f l).1, none⟩ := by
        intro l hl; simp [dead, Function.update_of_ne hl]
      have dead_ne : ∀ l, (dead f m p).alive l = true → l ≠ m := by
        intro l h h'; rw [h', dead_m] at h; exact nomatch h
      have by3 : Bystand w.area w.hole (dead f m p) m := by
        intro l hl
        refine ⟨dead_alive l hl, by rw [dead_shape l hl], by rw [dead_shape l hl]; exact (safe l).2,
          fun q => ?_⟩
        obtain ⟨k, hk⟩ := fellow l hl
        rw [decision_null (k := k) (fun a haa _ => hk a (dead_ne a haa))]
        exact ⟨rfl, rfl⟩
      have P8 : ∀ n, Phase (dead f m p) m (fun _ => True) (states repaired w r (t4 + 1 + n)) := by
        intro n
        induction n with
        | zero =>
          rw [Nat.add_zero, hs4]
          refine ⟨rfl, trivial, fun l hl d hd => ?_⟩
          have : (dead f m p).colour l = (f l).2 := by simp [dead, Function.update_of_ne hl]
          rw [this]; exact (pend4 l d hd).2
        | succ n ihn =>
          show Phase _ _ _ (State.step repaired w r.orient (states repaired w r (t4 + 1 + n))
            (r.ev (t4 + 1 + n)))
          have hd : (states repaired w r (t4 + 1 + n)).cfg.alive m = false := by
            rw [ihn.cfg]; exact dead_m
          by_cases h1 : r.ev (t4 + 1 + n) = .look m
          · rw [h1, step_look_idle repaired w _ fun h => by rw [hd] at h; exact nomatch h.1]
            exact ihn
          · by_cases h2 : r.ev (t4 + 1 + n) = .move m
            · rw [h2, step_move_idle repaired w _ (Or.inl hd)]; exact ihn
            · exact ihn.keep ho by3 _ h1 h2
      have h0 : (states repaired w r (t4 + 1)).cfg = dead f m p := (P8 0).cfg
      have ai := dead_alive i hmi.symm
      have aj := dead_alive j hmj.symm
      have si := dead_shape i hmi.symm
      have sj := dead_shape j hmj.symm
      have gi : ∀ q, GoalAt repaired w (dead f m p) i ⟨q, false⟩ .proximity := by
        refine goal_met (k := j) ai aj (by rw [sj]) (fun a ha => only a (dead_ne a ha)) ?_ ?_ ?_ ?_
        · rw [si, sj]; exact nij
        · rw [sj]; exact (safe j).1
        · rw [si, ← hh]; exact npi.symm
        · rw [si, sj, ← hh]; exact hnext.imp N1.adj N1.adj
      have gj : ∀ q, GoalAt repaired w (dead f m p) j ⟨q, false⟩ .proximity := by
        refine goal_met (k := i) aj ai (by rw [si]) (fun a ha => (only a (dead_ne a ha)).symm)
          ?_ ?_ ?_ ?_
        · rw [si, sj]; exact nij.symm
        · rw [si]; exact (safe i).1
        · rw [sj, ← hh]; exact npj.symm
        · rw [si, sj, ← hh]; exact hnext.symm.imp N1.adj N1.adj
      refine ⟨t4 + 1, ⟨i, by rw [h0]; exact ai⟩, fun u hu => ?_, fun l hl => ?_⟩
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hu
        rw [(P8 n).cfg, h0]
      · rw [h0] at hl ⊢
        rw [oriented (ho l)]
        rcases only l (dead_ne l hl) with h | h
        · rw [h]; exact gi _
        · rw [h]; exact gj _
    · rw [ite_eq_right hh] at hs4
      exact goOn hh hpA (t4 + 1) (by rw [hs4]) (by rw [hs4]; exact pend4)

/-- **Reduction** (ours): the rule solves an admitted world if its walk from the start, all particles of
colour B, enters the black hole. No schedule and no pending decision is left in the hypothesis. -/
theorem solves_of_hits {w : World} (hw : w.Admitted)
    (H : Hits w.area w.hole fun i => (w.start i, 0)) : Solves .proximity repaired w := by
  intro r hr
  exact solved_of_hits hr H (fun i => ⟨hw.start_mem i, hw.start_safe i⟩) 0 rfl
    fun i d hd => by simp [states, initial] at hd

end Run

/-! ## Unordered configurations -/

/-- The three particles of `f` are `p`, `q`, `r`, in some order. -/
def Real (f : Fin 3 → Pawn) (p q r : Pawn) : Prop :=
  ∃ m i j : Fin 3, m ≠ i ∧ m ≠ j ∧ i ≠ j ∧ f m = p ∧ f i = q ∧ f j = r

theorem Real.rot {f : Fin 3 → Pawn} {p q r : Pawn} (h : Real f p q r) : Real f q r p := by
  obtain ⟨m, i, j, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨i, j, m, h3, h1.symm, h2.symm, h5, h6, h4⟩

theorem Real.swap {f : Fin 3 → Pawn} {p q r : Pawn} (h : Real f p q r) : Real f p r q := by
  obtain ⟨m, i, j, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨m, j, i, h2, h1, h3.symm, h4, h6, h5⟩

theorem link {A : Area} {h : Node} {p q r : Pawn} (hG : Good (hasB A) p q r)
    (next : ∀ x ∈ res (hasB A) p q r, x.1 ≠ h → ∀ g, Real g x q r → Hits A h g)
    {f : Fin 3 → Pawn} (hf : Real f p q r) : Hits A h f := by
  obtain ⟨m, i, j, h1, h2, h3, rfl, rfl, rfl⟩ := hf
  refine .step f m i j h1 h2 h3 hG fun x hx hh => next x hx hh _ ⟨m, i, j, h1, h2, h3, ?_, ?_, ?_⟩
  · exact Function.update_self ..
  · exact Function.update_of_ne h1.symm ..
  · exact Function.update_of_ne h2.symm ..

/-! ## The hexagon with 19 nodes -/

/-- The hexagon with three nodes on each of its six sides. -/
def hexagon : Area := ⟨0, 4, 0, 4, 2, 6⟩

theorem hexagon_proper : hexagon.Proper := by decide +kernel

theorem hexagon_card : hexagon.nodes.card = 19 := by decide +kernel

/-- A pawn from its number `10 x + 2 y + colour`. -/
def pw (n : ℕ) : Pawn :=
  ((((n / 10 : ℕ) : ℤ), ((n % 10 / 2 : ℕ) : ℤ)), if n % 2 = 0 then 0 else 1)

/-- The number of a pawn. -/
def enc (p : Pawn) : ℕ := p.1.1.toNat * 10 + p.1.2.toNat * 2 + p.2.val

/-- Three numbers of pawns; the mover comes first. -/
abbrev Triple := ℕ × ℕ × ℕ

/-- Equal up to the order. -/
def same (a b c : ℕ) (e : Triple) : Bool :=
  (a == e.1 && (b == e.2.1 && c == e.2.2 || b == e.2.2 && c == e.2.1)) ||
  (a == e.2.1 && (b == e.1 && c == e.2.2 || b == e.2.2 && c == e.1)) ||
  (a == e.2.2 && (b == e.1 && c == e.2.1 || b == e.2.1 && c == e.1))

theorem same_real {a b c : ℕ} {e : Triple} (h : same a b c e = true) {f : Fin 3 → Pawn}
    (hf : Real f (pw a) (pw b) (pw c)) : Real f (pw e.1) (pw e.2.1) (pw e.2.2) := by
  obtain ⟨x, y, z⟩ := e
  simp only [same, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  show Real f (pw x) (pw y) (pw z)
  rcases h with (⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ | ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩) | ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ <;>
    rw [← h1, ← h2, ← h3]
  · exact hf
  · exact hf.swap
  · exact hf.swap.rot.rot
  · exact hf.rot.rot
  · exact hf.rot
  · exact hf.swap.rot

/-- The walk from the configuration `e` enters `h`. -/
def Ends (h : Node) (e : Triple) : Prop :=
  ∀ f, Real f (pw e.1) (pw e.2.1) (pw e.2.2) → Hits hexagon h f

/-- One step of a cycle: the mover of `e` becomes the pawn `t`, which gives `e'`. -/
def stepB (e : Triple) (t : ℕ) (e' : Triple) : Bool :=
  decide (Good (hasB hexagon) (pw e.1) (pw e.2.1) (pw e.2.2)) &&
    (res (hasB hexagon) (pw e.1) (pw e.2.1) (pw e.2.2)).all (fun x => decide (x = pw t)) &&
    same t e.2.1 e.2.2 e'

/-- A chain of steps that ends in `z`. -/
def chainB : List (Triple × ℕ) → Triple → Bool
  | [], _ => true
  | [(e, t)], z => stepB e t z
  | (e, t) :: (e', t') :: L, z => stepB e t e' && chainB ((e', t') :: L) z

theorem step_ends {h : Node} {e e' : Triple} {t : ℕ} (hs : stepB e t e' = true)
    (h' : (pw t).1 = h ∨ Ends h e') : Ends h e := by
  simp only [stepB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  obtain ⟨⟨hG, hres⟩, hsame⟩ := hs
  intro f hf
  refine link hG (fun x hx hh g hg => ?_) hf
  rw [hres x hx] at hh hg
  exact h'.resolve_left hh g (same_real hsame hg)

/-- A chain that enters `h` proves `Ends` for its first configuration. -/
theorem chain_ends {h : Node} {z : Triple} : ∀ (L : List (Triple × ℕ)), chainB L z = true →
    (∃ x ∈ L, (pw x.2).1 = h) → ∀ x ∈ L.head?, Ends h x.1
  | [], _, _ => fun x hx => by simp at hx
  | [(e, t)], hc, hx => by
    intro x hxe
    obtain rfl : (e, t) = x := by simpa using hxe
    refine step_ends hc (Or.inl ?_)
    simpa using hx
  | (e, t) :: (e', t') :: L, hc, hx => by
    intro x hxe
    obtain rfl : (e, t) = x := by simpa using hxe
    simp only [chainB, Bool.and_eq_true] at hc
    refine step_ends hc.1 ?_
    by_cases ht : (pw t).1 = h
    · exact Or.inl ht
    · refine Or.inr (chain_ends ((e', t') :: L) hc.2 ?_ (e', t') (by simp))
      obtain ⟨y, hy, hy'⟩ := hx
      rcases List.mem_cons.1 hy with h1 | hy
      · rw [h1] at hy'; exact absurd hy' ht
      · exact ⟨y, hy, hy'⟩

/-- The first of the three cycles; each entry is a configuration and the new pawn of its mover. -/
def cycle1 : List (Triple × ℕ) := [
  ((45,34,36),43), ((34,36,43),32), ((36,32,43),34), ((43,32,34),41), ((32,34,41),30),
  ((34,30,41),32), ((41,30,32),42), ((42,30,32),35), ((35,30,32),25), ((32,25,30),34),
  ((30,25,34),32), ((25,32,34),27), ((34,27,32),36), ((32,27,36),34), ((27,34,36),29),
  ((29,34,36),28), ((36,28,34),26), ((28,26,34),19), ((26,19,34),17), ((34,17,19),24),
  ((17,19,24),15), ((19,15,24),17), ((24,15,17),22), ((15,17,22),13), ((17,13,22),15),
  ((22,13,15),20), ((13,15,20),5), ((15,5,20),14), ((20,5,14),12), ((5,12,14),7), ((14,7,12),16),
  ((12,7,16),14), ((7,14,16),9), ((16,9,14),18), ((14,9,18),16), ((9,16,18),6), ((6,16,18),15),
  ((15,16,18),25), ((16,18,25),14), ((18,14,25),16), ((25,14,16),23), ((14,16,23),12),
  ((16,12,23),14), ((23,12,14),21), ((21,12,14),20), ((12,14,20),22), ((20,14,22),31),
  ((22,14,31),33), ((14,31,33),24), ((33,24,31),35), ((31,24,35),33), ((24,33,35),26),
  ((35,26,33),37), ((33,26,37),35), ((26,35,37),28), ((37,28,35),45), ((35,28,45),34),
  ((28,34,45),36)]

/-- The second cycle. -/
def cycle2 : List (Triple × ℕ) := [
  ((29,18,26),37), ((26,18,37),34), ((18,34,37),26), ((37,26,34),45), ((34,26,45),42),
  ((26,42,45),34), ((45,34,42),36), ((36,34,42),27), ((27,34,42),25), ((34,25,42),26),
  ((42,25,26),34), ((25,26,34),17), ((26,17,34),18), ((34,17,18),26), ((17,18,26),9),
  ((9,18,26),8), ((18,8,26),16), ((8,16,26),7), ((16,7,26),15), ((26,7,15),24), ((15,7,24),23),
  ((7,23,24),15), ((24,15,23),32), ((23,15,32),31), ((15,31,32),23), ((32,23,31),40),
  ((31,23,40),21), ((23,21,40),22), ((40,21,22),30), ((21,22,30),13), ((22,13,30),14),
  ((30,13,14),22), ((13,14,22),5), ((14,5,22),6), ((22,5,6),14), ((5,6,14),12), ((12,6,14),23),
  ((23,6,14),25), ((14,6,25),22), ((6,22,25),14), ((25,14,22),33), ((22,14,33),30),
  ((14,30,33),22), ((33,22,30),41), ((41,22,30),40), ((30,22,40),32), ((40,22,32),43),
  ((32,22,43),35), ((22,35,43),24), ((35,24,43),27), ((43,24,27),35), ((24,27,35),16),
  ((27,16,35),19), ((35,16,19),27), ((16,19,27),8), ((19,8,27),29), ((27,8,29),26),
  ((8,26,29),18)]

/-- The third cycle. -/
def cycle3 : List (Triple × ℕ) := [
  ((6,4,16),14), ((4,14,16),13), ((14,13,16),23), ((16,13,23),24), ((23,13,24),33),
  ((13,24,33),23), ((24,23,33),34), ((33,23,34),43), ((23,34,43),33), ((34,33,43),44),
  ((43,33,44),41), ((33,41,44),32), ((44,32,41),42), ((41,32,42),31), ((32,31,42),22),
  ((42,22,31),32), ((31,22,32),21), ((22,21,32),12), ((32,12,21),22), ((21,12,22),30),
  ((30,12,22),33), ((33,12,22),25), ((22,12,25),32), ((12,25,32),22), ((25,22,32),35),
  ((32,22,35),42), ((22,35,42),32), ((35,32,42),45), ((45,32,42),44), ((42,32,44),34),
  ((44,32,34),37), ((34,32,37),27), ((32,27,37),24), ((27,24,37),17), ((37,17,24),27),
  ((24,17,27),14), ((17,14,27),7), ((27,7,14),17), ((14,7,17),4), ((7,4,17),9), ((17,4,9),16),
  ((4,9,16),6), ((9,6,16),19), ((16,6,19),26), ((6,19,26),16), ((19,16,26),29), ((26,16,29),36),
  ((16,29,36),26), ((29,26,36),18), ((18,26,36),17), ((17,26,36),25), ((26,25,36),16),
  ((36,16,25),26), ((25,16,26),15), ((16,15,26),6), ((26,6,15),16), ((15,6,16),5), ((5,6,16),4)]

/-- The first configurations of the cycles. -/
def bases : List Triple := [(45,34,36), (29,18,26), (6,4,16)]

/-- **All 465 configurations** that occur on the hexagon, each before its successors, except for the
steps that enter a member of `bases`. -/
def confs : List Triple := [
  (44,40,42), (42,36,44), (35,36,44), (40,34,42), (33,34,42), (34,32,36), (30,40,42), (33,40,42),
  (42,35,40), (40,35,44), (35,42,44), (42,37,44), (44,37,43), (37,35,43), (35,27,43), (43,25,27),
  (25,27,32), (27,23,32), (32,23,25), (23,25,30), (25,21,30), (30,21,23), (23,21,32), (21,13,32),
  (32,13,20), (13,20,22), (22,15,20), (34,30,32), (28,36,44), (36,27,44), (44,27,28), (27,28,36),
  (36,19,28), (28,19,37), (19,27,37), (27,17,37), (37,17,25), (25,17,34), (17,33,34), (34,25,33),
  (33,25,42), (25,41,42), (42,33,41), (33,34,41), (41,31,34), (34,31,40), (31,32,40), (32,23,40),
  (44,26,36), (35,26,36), (26,34,42), (32,26,34), (34,24,44), (42,24,34), (24,34,36), (24,32,42),
  (32,24,40), (40,23,24), (30,24,32), (23,24,32), (24,15,32), (26,24,32), (26,24,28), (32,22,42),
  (22,32,34), (34,22,24), (24,22,30), (24,22,26), (40,20,30), (20,30,32), (23,30,32), (22,20,24),
  (20,15,24), (36,18,28), (27,18,28), (26,18,34), (24,18,26), (16,26,36), (36,24,26), (34,16,26),
  (16,24,34), (24,16,32), (32,15,16), (22,16,24), (15,16,24), (16,7,24), (24,7,8), (7,8,16),
  (28,16,18), (27,16,18), (24,14,34), (32,14,24), (14,24,26), (14,22,32), (22,14,30), (26,14,16),
  (16,14,22), (14,16,18), (18,16,24), (32,12,22), (12,22,24), (15,22,24), (24,17,22), (22,17,26),
  (17,24,26), (26,19,24), (24,19,28), (19,26,28), (26,16,28), (28,16,25), (25,16,19), (16,14,19),
  (19,7,14), (7,9,14), (9,5,14), (14,5,7), (7,5,12), (12,20,30), (23,20,30), (30,20,33),
  (20,33,40), (33,30,40), (30,40,43), (40,31,43), (43,31,33), (33,31,35), (31,25,35), (25,22,35),
  (35,15,22), (22,15,25), (15,12,25), (25,5,12), (12,5,15), (15,5,22), (5,7,22), (22,4,7),
  (7,4,14), (14,4,17), (24,12,14), (14,12,16), (8,18,28), (18,17,28), (28,8,17), (17,8,18),
  (18,7,8), (8,7,19), (7,17,19), (17,15,19), (19,15,25), (25,15,26), (15,26,35), (26,25,35),
  (35,25,36), (25,36,45), (36,35,45), (35,26,45), (45,26,43), (26,43,44), (43,34,44), (34,33,44),
  (44,24,33), (33,24,34), (24,23,34), (34,14,23), (23,14,24), (14,13,24), (24,4,13), (13,4,14),
  (16,8,24), (16,8,14), (8,14,25), (25,7,14), (14,7,22), (7,13,22), (13,5,22), (5,21,22),
  (22,13,21), (13,21,30), (16,6,26), (24,6,16), (22,6,14), (6,14,24), (18,6,8), (17,6,8),
  (8,6,14), (17,6,14), (14,4,24), (4,17,24), (17,14,24), (24,14,27), (14,27,34), (27,24,34),
  (34,24,37), (24,37,44), (37,34,44), (34,26,44), (44,25,26), (25,26,37), (26,16,37), (37,16,19),
  (19,16,29), (29,9,16), (16,9,19), (19,6,9), (14,4,22), (4,22,25), (25,13,22), (22,13,32),
  (13,31,32), (31,21,32), (21,32,41), (32,31,41), (31,41,42), (4,12,22), (15,12,22), (20,4,12),
  (6,4,12), (15,4,12), (12,4,23), (4,20,23), (23,12,20), (12,20,31), (20,13,31), (31,13,23),
  (23,13,33), (13,25,33), (25,14,33), (33,14,17), (14,17,25), (17,6,25), (25,6,9), (6,9,17),
  (17,9,14), (9,14,19), (14,8,19), (19,8,16), (16,8,27), (8,24,27), (27,16,24), (24,16,35),
  (16,32,35), (35,24,32), (32,24,43), (24,40,43), (43,32,40), (32,34,40), (40,25,34), (25,34,43),
  (34,26,43), (43,26,37), (37,26,45), (45,26,29), (26,29,37), (37,18,29), (4,6,8), (6,8,15),
  (8,4,15), (15,4,6), (6,4,13), (4,7,13), (13,7,15), (15,7,23), (7,23,25), (25,16,23),
  (23,16,27), (16,25,27), (27,18,25), (25,18,29), (18,27,29), (27,16,29), (29,16,37), (16,28,37),
  (37,26,28), (26,28,35), (28,24,35), (35,24,26), (24,26,33), (26,22,33), (33,22,24), (22,24,31),
  (24,20,31), (31,20,22), (22,20,32), (20,25,32), (25,31,32), (32,31,34), (31,34,43), (43,34,41),
  (41,34,45), (34,43,45), (43,36,45), (4,14,16), (14,13,16), (16,13,23), (23,13,24), (13,24,33),
  (24,23,33), (33,23,34), (23,34,43), (34,33,43), (43,33,44), (33,41,44), (44,32,41), (41,32,42),
  (32,31,42), (42,22,31), (31,22,32), (22,21,32), (32,12,21), (21,12,22), (30,12,22), (33,12,22),
  (22,12,25), (12,25,32), (25,22,32), (32,22,35), (22,35,42), (35,32,42), (45,32,42), (42,32,44),
  (44,32,34), (34,32,37), (32,27,37), (27,24,37), (37,17,24), (24,17,27), (17,14,27), (27,7,14),
  (14,7,17), (7,4,17), (17,4,9), (4,9,16), (9,6,16), (16,6,19), (6,19,26), (19,16,26),
  (26,16,29), (16,29,36), (29,26,36), (18,26,36), (17,26,36), (26,25,36), (36,16,25), (25,16,26),
  (16,15,26), (26,6,15), (15,6,16), (5,6,16), (6,4,16), (26,18,37), (18,34,37), (37,26,34),
  (34,26,45), (26,42,45), (45,34,42), (36,34,42), (27,34,42), (34,25,42), (42,25,26), (25,26,34),
  (26,17,34), (34,17,18), (17,18,26), (9,18,26), (18,8,26), (8,16,26), (16,7,26), (26,7,15),
  (15,7,24), (7,23,24), (24,15,23), (23,15,32), (15,31,32), (32,23,31), (31,23,40), (23,21,40),
  (40,21,22), (21,22,30), (22,13,30), (30,13,14), (13,14,22), (14,5,22), (22,5,6), (5,6,14),
  (12,6,14), (23,6,14), (14,6,25), (6,22,25), (25,14,22), (22,14,33), (14,30,33), (33,22,30),
  (41,22,30), (30,22,40), (40,22,32), (32,22,43), (22,35,43), (35,24,43), (43,24,27), (24,27,35),
  (27,16,35), (35,16,19), (16,19,27), (19,8,27), (27,8,29), (8,26,29), (29,18,26), (34,36,43),
  (36,32,43), (43,32,34), (32,34,41), (34,30,41), (41,30,32), (42,30,32), (35,30,32), (32,25,30),
  (30,25,34), (25,32,34), (34,27,32), (32,27,36), (27,34,36), (29,34,36), (36,28,34), (28,26,34),
  (26,19,34), (34,17,19), (17,19,24), (19,15,24), (24,15,17), (15,17,22), (17,13,22), (22,13,15),
  (13,15,20), (15,5,20), (20,5,14), (5,12,14), (14,7,12), (12,7,16), (7,14,16), (16,9,14),
  (14,9,18), (9,16,18), (6,16,18), (15,16,18), (16,18,25), (18,14,25), (25,14,16), (14,16,23),
  (16,12,23), (23,12,14), (21,12,14), (12,14,20), (20,14,22), (22,14,31), (14,31,33), (33,24,31),
  (31,24,35), (24,33,35), (35,26,33), (33,26,37), (26,35,37), (37,28,35), (35,28,45), (28,34,45),
  (45,34,36)]

/-- Every result of the mover of `e` gives a member of `L`. -/
def nextB (e : Triple) (L : List Triple) : Bool :=
  decide (Good (hasB hexagon) (pw e.1) (pw e.2.1) (pw e.2.2)) &&
    (res (hasB hexagon) (pw e.1) (pw e.2.1) (pw e.2.2)).all fun x =>
      decide (pw (enc x) = x) && L.any (same (enc x) e.2.1 e.2.2)

/-- Every configuration of the list is a base or steps to a later one. -/
def allB : List Triple → Bool
  | [] => true
  | e :: L => (decide (e ∈ bases) || nextB e L) && allB L

theorem all_ends {h : Node} (hb : ∀ e ∈ bases, Ends h e) :
    ∀ L, allB L = true → ∀ e ∈ L, Ends h e
  | [], _ => fun e he => by simp at he
  | e :: L, hL => by
    simp only [allB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hL
    have ih := all_ends hb L hL.2
    intro x hx
    rcases List.mem_cons.1 hx with hxe | hx
    · rw [hxe]
      rcases hL.1 with h1 | h1
      · exact hb _ h1
      · simp only [nextB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h1
        intro f hf
        refine link h1.1 (fun y hy _ g hg => ?_) hf
        obtain ⟨he, e', he', hs⟩ := h1.2 y hy
        rw [← he] at hg
        exact ih e' he' g (same_real hs hg)
    · exact ih x hx

theorem cycle1_ok : chainB cycle1 (45,34,36) = true := by decide +kernel
theorem cycle2_ok : chainB cycle2 (29,18,26) = true := by decide +kernel
theorem cycle3_ok : chainB cycle3 (6,4,16) = true := by decide +kernel

/-- Each cycle enters every node. -/
theorem cycles_cover : ∀ h ∈ hexagon.nodes, (∃ x ∈ cycle1, (pw x.2).1 = h) ∧
    (∃ x ∈ cycle2, (pw x.2).1 = h) ∧ ∃ x ∈ cycle3, (pw x.2).1 = h := by decide +kernel

theorem confs_ok : allB confs = true := by decide +kernel

theorem confs_end {h : Node} (hh : hexagon.Has h) : ∀ e ∈ confs, Ends h e := by
  obtain ⟨h1, h2, h3⟩ := cycles_cover h (Area.mem_nodes.2 hh)
  refine all_ends ?_ confs confs_ok
  intro e he
  simp only [bases, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact chain_ends cycle1 cycle1_ok h1 ((45,34,36), 43) rfl
  · exact chain_ends cycle2 cycle2_ok h2 ((29,18,26), 37) rfl
  · exact chain_ends cycle3 cycle3_ok h3 ((6,4,16), 14) rfl

/-- Every connected start that is not a Δ is in the list. -/
theorem starts_ok : ∀ v ∈ hexagon.nodes, ∀ d e : ZMod 6, d ≠ e → hexagon.Has (v + dirVec d) →
    hexagon.Has (v + dirVec e) → N1 (v + dirVec d) (v + dirVec e) ∨
      (pw (enc (v, 0)) = (v, 0) ∧ pw (enc (v + dirVec d, 0)) = (v + dirVec d, 0) ∧
        pw (enc (v + dirVec e, 0)) = (v + dirVec e, 0) ∧
        confs.any (same (enc (v, 0)) (enc (v + dirVec d, 0)) (enc (v + dirVec e, 0))) = true) := by
  decide +kernel

theorem walk_next {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (h : a ≠ b) :
    ∃ c, G.Adj a c := by
  cases p with
  | nil => exact absurd rfl h
  | cons h' _ => exact ⟨_, h'⟩

/-- In a connected configuration of three particles one of them is next to both others. -/
theorem centre {s : Fin 3 → Node} (hs : Function.Injective s) (hc : ConnectedShape (Set.range s)) :
    ∃ m i j : Fin 3, m ≠ i ∧ m ≠ j ∧ i ≠ j ∧ lattice.Adj (s m) (s i) ∧ lattice.Adj (s m) (s j) := by
  have succ_ne : ∀ i : Fin 3, i ≠ i + 1 := by decide
  have nb : ∀ i, ∃ j, i ≠ j ∧ lattice.Adj (s i) (s j) := by
    intro i
    obtain ⟨p⟩ := hc.preconnected ⟨s i, i, rfl⟩ ⟨s (i + 1), i + 1, rfl⟩
    obtain ⟨⟨_, j, rfl⟩, hj⟩ := walk_next p fun h => succ_ne i (hs (Subtype.mk.inj h))
    have hj' : lattice.Adj (s i) (s j) := hj
    exact ⟨j, fun h => hj'.ne (by rw [h]), hj'⟩
  obtain ⟨a, ha, ha'⟩ := nb 0
  obtain ⟨b, hb, hb'⟩ := nb 1
  obtain ⟨c, hc, hc'⟩ := nb 2
  have ca : ∀ a : Fin 3, 0 ≠ a → a = 1 ∨ a = 2 := by decide
  have cb : ∀ b : Fin 3, 1 ≠ b → b = 0 ∨ b = 2 := by decide
  have cc : ∀ c : Fin 3, 2 ≠ c → c = 0 ∨ c = 1 := by decide
  rcases ca a ha with rfl | rfl
  · rcases cc c hc with rfl | rfl
    · exact ⟨0, 1, 2, by decide, by decide, by decide, ha', hc'.symm⟩
    · exact ⟨1, 0, 2, by decide, by decide, by decide, ha'.symm, hc'.symm⟩
  · rcases cb b hb with rfl | rfl
    · exact ⟨0, 1, 2, by decide, by decide, by decide, hb'.symm, ha'⟩
    · exact ⟨2, 0, 1, by decide, by decide, by decide, ha'.symm, hb'.symm⟩

/-- **The rule solves every admitted instance on the hexagon with 19 nodes**: every start that the model
admits, every black hole, every frame and every admissible schedule. -/
theorem hexagon_solved (w : World) (hw : w.Admitted) (ha : w.area = hexagon) :
    Solves .proximity repaired w := by
  refine solves_of_hits hw ?_
  have hmem := hw.start_mem
  have hhole := hw.hole_mem
  rw [ha] at hmem hhole ⊢
  obtain ⟨m, i, j, hmi, hmj, hij, a1, a2⟩ := centre hw.distinct hw.connected
  obtain ⟨d, hd⟩ := id a1
  obtain ⟨e, he⟩ := id a2
  have hde : d ≠ e := by
    intro h
    rw [h] at hd
    exact hij (hw.distinct (hd.trans he.symm))
  have hi := hmem i
  have hj := hmem j
  rw [hd] at hi
  rw [he] at hj
  rcases starts_ok (w.start m) (Area.mem_nodes.2 (hmem m)) d e hde hi hj with h | ⟨h1, h2, h3, h4⟩
  · exfalso
    rw [← hd, ← he] at h
    have a3 := h.adj
    refine hw.not_delta fun a b hab => ?_
    have cover := three m i j hmi hmj hij
    rcases cover a with ea | ea | ea <;> rcases cover b with eb | eb | eb <;> rw [ea, eb]
    · exact absurd (ea.trans eb.symm) hab
    · exact a1
    · exact a2
    · exact a1.symm
    · exact absurd (ea.trans eb.symm) hab
    · exact a3
    · exact a2.symm
    · exact a3.symm
    · exact absurd (ea.trans eb.symm) hab
  · obtain ⟨x, hx, hs⟩ := List.any_eq_true.1 h4
    refine confs_end hhole x hx _ (same_real hs ?_)
    rw [h1, h2, h3, ← hd, ← he]
    exact ⟨m, i, j, hmi, hmj, hij, rfl, rfl, rfl⟩

/-- An admitted world on the hexagon, so that `hexagon_solved` is not vacuous. -/
def hexWorld : World := ⟨hexagon, (4, 2), ![(1, 1), (2, 1), (2, 2)]⟩

theorem hexWorld_connected : ConnectedShape (Set.range hexWorld.start) := by
  have h (i : Fin 3) : hexWorld.start i ∈ Set.range hexWorld.start := ⟨i, rfl⟩
  have a0 : (induced (Set.range hexWorld.start)).Adj ⟨_, h 1⟩ ⟨_, h 0⟩ :=
    show lattice.Adj (hexWorld.start 1) (hexWorld.start 0) from ⟨3, by decide⟩
  have a2 : (induced (Set.range hexWorld.start)).Adj ⟨_, h 1⟩ ⟨_, h 2⟩ :=
    show lattice.Adj (hexWorld.start 1) (hexWorld.start 2) from ⟨1, by decide⟩
  refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨⟨_, h 1⟩, ?_⟩
  rintro ⟨_, ⟨i, rfl⟩⟩
  fin_cases i
  · exact a0.reachable
  · exact SimpleGraph.Reachable.refl _
  · exact a2.reachable

theorem hexWorld_admitted : hexWorld.Admitted := by
  refine ⟨hexagon_proper, by decide, by decide, by decide, by decide, hexWorld_connected, ?_⟩
  intro h
  obtain ⟨d, hd⟩ := h 0 2 (by decide)
  revert d
  decide

theorem hexWorld_solved : Solves .proximity repaired hexWorld :=
  hexagon_solved hexWorld hexWorld_admitted rfl

/-! ## Along a straight side, for every length -/

/-- Move a pawn by `t`. -/
def shift (t : Node) (p : Pawn) : Pawn := (p.1 + t, p.2)

/-- The 18 displacements of a view. -/
def ring18 : List Node := [(-2,0), (-2,1), (-2,2), (-1,-1), (-1,0), (-1,1), (-1,2), (0,-2), (0,-1),
  (0,1), (0,2), (1,-2), (1,-1), (1,0), (1,1), (2,-2), (2,-1), (2,0)]

theorem codeN_congr {g g' : Node → ℕ} (h : ∀ z ∈ ring18, g z = g' z) (k : ℕ) :
    codeN g k = codeN g' k := by
  have e0 := h (-2,0) (by decide)
  have e1 := h (-2,1) (by decide)
  have e2 := h (-2,2) (by decide)
  have e3 := h (-1,-1) (by decide)
  have e4 := h (-1,0) (by decide)
  have e5 := h (-1,1) (by decide)
  have e6 := h (-1,2) (by decide)
  have e7 := h (0,-2) (by decide)
  have e8 := h (0,-1) (by decide)
  have e9 := h (0,1) (by decide)
  have e10 := h (0,2) (by decide)
  have e11 := h (1,-2) (by decide)
  have e12 := h (1,-1) (by decide)
  have e13 := h (1,0) (by decide)
  have e14 := h (1,1) (by decide)
  have e15 := h (2,-2) (by decide)
  have e16 := h (2,-1) (by decide)
  have e17 := h (2,0) (by decide)
  rcases k with _ | _ | _ | _ | _ | k <;> simp only [codeN, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9,
    e10, e11, e12, e13, e14, e15, e16, e17]

/-- The rule sees the area only within distance 2, and does not depend on the position. -/
theorem res_shift {H H' : Node → Bool} {t : Node} {u a b : Pawn}
    (h : ∀ z ∈ ring18, H' (u.1 + z + t) = H (u.1 + z)) :
    res H' (shift t u) (shift t a) (shift t b) = (res H u a b).map (shift t) := by
  have hc : ∀ k, codeN (fun z => dig H' (shift t a) (shift t b) ((shift t u).1 + z)) k =
      codeN (fun z => dig H a b (u.1 + z)) k := by
    refine codeN_congr fun z hz => ?_
    show dig H' (shift t a) (shift t b) (u.1 + t + z) = dig H a b (u.1 + z)
    rw [add_right_comm]
    simp only [dig, shift, h z hz, add_left_inj]
  have ha : ∀ k n, app (shift t u) k n = shift t (app u k n) := by
    intro k n
    unfold app
    split_ifs <;> simp only [shift, add_right_comm]
  unfold res
  simp only [hc, List.map_filterMap, Option.map_map]
  congr 1
  funext k
  congr 1
  funext n
  exact ha k n

/-- The box of displacements of size four. -/
def Box (z : Node) : Prop := (-4 ≤ z.1 ∧ z.1 ≤ 4) ∧ -4 ≤ z.2 ∧ z.2 ≤ 4

/-- The distance to the left of the line through `0` in direction `r`. -/
def height (r : ZMod 6) (z : Node) : ℤ :=
  match r with
  | 0 => z.2 | 1 => -z.1 | 2 => -(z.1 + z.2) | 3 => -z.2 | 4 => z.1 | 5 => z.1 + z.2

/-- The lane `lo ≤ height ≤ hi` in direction `r`. -/
def lane (r : ZMod 6) (l : ℤ × ℤ) (z : Node) : Bool :=
  decide (l.1 ≤ height r z ∧ height r z ≤ l.2)

/-- The two-row gait in direction `r`: the rear and the front have colour `c`, the third particle is in
the row to the left and has the other colour. -/
def gait (r : ZMod 6) (c : Fin 2) : Pawn × Pawn × Pawn :=
  ((0, c), (dirVec (r + 1), 1 - c), (dirVec r, c))

/-- The lanes in which the gait walks, with the colour of its rear: no wall in range (`±9`), a wall just
right of the gait (`0`) or one row further (`-1`), a wall one row left of it (`2`), and for the colour B
also just left of it (`1`). -/
def lanes : List ((ℤ × ℤ) × Fin 2) := [((-9, 9), 0), ((-9, 9), 1), ((0, 9), 0), ((0, 9), 1),
  ((-1, 9), 0), ((-1, 9), 1), ((-9, 2), 0), ((-9, 2), 1), ((-1, 2), 0), ((-1, 2), 1), ((-9, 1), 0)]

/-- What one of the three steps of the gait must satisfy at the origin. -/
def gaitStep (H : Node → Bool) (p q r p' : Pawn) : Prop :=
  Good H p q r ∧ (∀ x ∈ res H p q r, x = p') ∧
    ∀ u ∈ [p, q, r, p'], (-2 ≤ u.1.1 ∧ u.1.1 ≤ 2) ∧ -2 ≤ u.1.2 ∧ u.1.2 ≤ 2

instance (H : Node → Bool) (p q r p' : Pawn) : Decidable (gaitStep H p q r p') := by
  unfold gaitStep; infer_instance

/-- The three steps: the third particle, the front, the rear. -/
theorem gait_steps : ∀ r : ZMod 6, ∀ l ∈ lanes,
    gaitStep (lane r l.1) (dirVec (r + 1), 1 - l.2) (0, l.2) (dirVec r, l.2)
      (dirVec (r + 1) + dirVec r, 1 - l.2) ∧
    gaitStep (lane r l.1) (dirVec r, l.2) (0, l.2) (dirVec (r + 1) + dirVec r, 1 - l.2)
      (dirVec r + dirVec r, l.2) ∧
    gaitStep (lane r l.1) (0, l.2) (dirVec (r + 1) + dirVec r, 1 - l.2) (dirVec r + dirVec r, l.2)
      (dirVec r, l.2) := by decide +kernel

theorem ring_small : ∀ z ∈ ring18, (-2 ≤ z.1 ∧ z.1 ≤ 2) ∧ -2 ≤ z.2 ∧ z.2 ≤ 2 := by decide

theorem N2.shift {u x : Node} (t : Node) (h : N2 u x) : N2 (u + t) (x + t) := by
  obtain ⟨h0, h⟩ := h
  refine ⟨fun h' => h0 (add_right_cancel h'), ?_⟩
  simpa only [Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub] using h

theorem N1.shift {u x : Node} (t : Node) (h : N1 u x) : N1 (u + t) (x + t) := by
  obtain ⟨h0, h⟩ := h
  refine ⟨fun h' => h0 (add_right_cancel h'), ?_⟩
  simpa only [Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub] using h

/-- A step of the gait at the origin gives the same step at `o` in every area that looks like the lane
near `o`. -/
theorem gait_link {A : Area} {h o : Node} {H : Node → Bool} (hH : ∀ z, Box z → hasB A (z + o) = H z)
    {p q r p' : Pawn} (hs : gaitStep H p q r p')
    (next : ∀ g, Real g (shift o p') (shift o q) (shift o r) → Hits A h g)
    {f : Fin 3 → Pawn} (hf : Real f (shift o p) (shift o q) (shift o r)) : Hits A h f := by
  obtain ⟨⟨⟨n1, n2, n3⟩, i1, i2, hne, hres⟩, hp', hbox⟩ := hs
  have near : ∀ u ∈ [p, q, r, p'], ∀ z ∈ ring18, hasB A (u.1 + z + o) = H (u.1 + z) := by
    intro u hu z hz
    have h1 := hbox u hu
    have h2 := ring_small z hz
    refine hH _ ⟨?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
  have rp : res (hasB A) (shift o p) (shift o q) (shift o r) = (res H p q r).map (shift o) :=
    res_shift (near p (by simp))
  have rq : res (hasB A) (shift o q) (shift o p) (shift o r) = (res H q p r).map (shift o) :=
    res_shift (near q (by simp))
  have rr : res (hasB A) (shift o r) (shift o p) (shift o q) = (res H r p q).map (shift o) :=
    res_shift (near r (by simp))
  refine link ⟨⟨n1.shift o, n2.shift o, n3.shift o⟩, ?_, ?_, ?_, ?_⟩ ?_ hf
  · intro x hx
    rw [rq] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [i1 y hy]
  · intro x hx
    rw [rr] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [i2 y hy]
  · rw [rp]; simpa using hne
  · intro x hx
    rw [rp] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, h2⟩ := hres y hy
    refine ⟨fun h' => h1 ?_, ?_⟩
    · have e1 := congrArg Prod.fst h'
      have e2 := congrArg Prod.snd h'
      exact Prod.ext (add_right_cancel e1) e2
    · rcases h2 with h2 | ⟨h2, h3, h4, h5⟩
      · exact Or.inl (congrArg (· + o) h2)
      · refine Or.inr ⟨?_, h3.shift o, h4.shift o, h5.imp (N1.shift o) (N1.shift o)⟩
        have hb := hbox p' (by simp)
        rw [← hp' y hy] at hb
        refine (hH y.1 ⟨?_, ?_⟩).trans h2 <;> omega
  · intro x hx _ g hg
    rw [rp] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [hp' y hy] at hg
    exact next g hg

/-- **Progress along a straight side, for every length `n` and all six directions.** If near the walk
the area is one of the lanes, then from the gait at `o` the rule reaches the gait `n` nodes further, in
every frame: whatever node the walk enters from there on, it enters from `o`. -/
theorem straight_side {A : Area} {h : Node} (r : ZMod 6) {l : (ℤ × ℤ) × Fin 2} (hl : l ∈ lanes) :
    ∀ (n : ℕ) (o : Node),
      (∀ s < n, ∀ z, Box z → hasB A (z + (o + s • dirVec r)) = lane r l.1 z) →
      (∀ g, Real g (shift (o + n • dirVec r) (gait r l.2).1) (shift (o + n • dirVec r) (gait r l.2).2.1)
        (shift (o + n • dirVec r) (gait r l.2).2.2) → Hits A h g) →
      ∀ f, Real f (shift o (gait r l.2).1) (shift o (gait r l.2).2.1) (shift o (gait r l.2).2.2) →
        Hits A h f := by
  intro n
  induction n with
  | zero =>
    intro o _ base f hf
    refine base f ?_
    simpa only [zero_smul, add_zero] using hf
  | succ n ih =>
    intro o side base f hf
    have key : ∀ g, Real g (shift (o + dirVec r) (gait r l.2).1) (shift (o + dirVec r) (gait r l.2).2.1)
        (shift (o + dirVec r) (gait r l.2).2.2) → Hits A h g := by
      have e : ∀ s : ℕ, o + dirVec r + s • dirVec r = o + (s + 1) • dirVec r := by
        intro s; rw [succ_nsmul]; abel
      refine ih (o + dirVec r) (fun s hs z hz => ?_) ?_
      · rw [e]; exact side (s + 1) (by omega) z hz
      · rw [e]; exact base
    have here : ∀ z, Box z → hasB A (z + o) = lane r l.1 z := by
      intro z hz
      have := side 0 (by omega) z hz
      rwa [zero_smul, add_zero] at this
    obtain ⟨s1, s2, s3⟩ := gait_steps r l hl
    have move : ∀ (x : Node) (c : Fin 2), shift o (x + dirVec r, c) = shift (o + dirVec r) (x, c) := by
      intro x c
      refine Prod.ext ?_ rfl
      show x + dirVec r + o = x + (o + dirVec r)
      abel
    refine gait_link here s1 (fun g1 h1 => ?_) hf.swap.rot.rot
    refine gait_link here s2 (fun g2 h2 => ?_) h1.swap.rot
    refine gait_link here s3 (fun g3 h3 => ?_) h2.rot
    refine key g3 ?_
    have e0 : shift o (dirVec r, l.2) = shift (o + dirVec r) (0, l.2) := by
      rw [← move, zero_add]
    rw [move, move, e0] at h3
    exact h3

end ProximityRepaired

end MobilityMatters.Survey.BlackHoleSearchAmoebots
