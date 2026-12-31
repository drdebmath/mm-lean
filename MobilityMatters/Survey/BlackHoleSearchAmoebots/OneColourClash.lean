module
public import MobilityMatters.Survey.BlackHoleSearchAmoebots.OneColourTwo
@[expose] public section
/-!
# One colour, no compass, clashes allowed: a rule that solves the hexagon with 19 nodes

Hub task #7510 (continues #7507). Model: `model_proximity` of `ParticleModel.lean`, unchanged, with its declared
restrictions (three particles, no Δ start), rotations fixed for the run. Source: [DiLuna2026Proximity], arXiv
2611.12170v1; pages are PDF pages. The model is on pp. 3-4, the initial configuration and the problem are Definitions 1 and 2
(p. 4): the area is a convex polygon with at least three particles on each side (p. 3), the particles have a common
chirality only (p. 3), the scheduler is fair and asynchronous (p. 4).

`Free rl`: the rule `rl` does not use the compass. `Start s`: three different nodes, connected, not a Δ; the start is
straight or bent. `hexagon`: the hexagon with three nodes on each side, 19 nodes. It is an admitted area (`Area.Proper`).

| Source | Lean name | Status |
|---|---|---|
| Corollary 2, second half (p. 6): 3 particles, 1 colour, proximity goal; row `obligation_lb_DiLuna2026Proximity_proximity_1` | `cor2_three_one` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| not in the source, (2) of the task: **a rule without compass solves all admitted instances on the hexagon with 19 nodes**, from bent and straight starts | `oneColourClash_hexagon` | PROVED for the rule `rule` (table `tab`, 41 entries) and the output `out`. Hypotheses: `w.Admitted`; `w.area = hexagon`. All rotations, all admissible runs, delayed moves included |
| not in the source, (1) of the task **without a condition on the size of the area: false** | `oneColourClash_bent` | COUNTEREXAMPLE PROVED: area `hexagon`, start `bentStart`; every admitted black hole is solved by the same rule |
| not in the source, (1) of the task for bent starts on every area that is not too small, clashes allowed | - | NOT FORMALISED; open. `oneColourTwo_fails` (#7507) gives a failure or a clash |
| not in the source: the same rule on a larger area | `oneColourClash_larger` | PROVED: it fails from the straight start on the rhombus `field` with 25 nodes on each side, for some admitted black hole and every output rule (from `oneColourTwo_straight`). Nothing is proved about its bent starts there |
| not in the source, (3) of the task: what remains of Corollary 2 | `oneColourClash_remains` | PROVED: `cor2_three_one` is equivalent to its restriction to the rules with `¬ Free rl`. No hypothesis. The restricted statement is open |

**No survey row is proved here.** Corollary 2 says that each rule fails on *some* admitted instance. The rule of this file fails
on a larger area, so it is no counterexample to Corollary 2. What it shows: a proof for bent starts needs a condition on the area that
excludes this hexagon, and here neither clashes, nor delayed moves, nor the straight start defeat every rule.

## The rule

A view is read as a number with 18 digits, one for each node within two hops, in the order of `ball`. `tab` lists 41 views,
each with a direction. The particle turns its view through all six frames. If exactly one direction results, it expands in
this direction; otherwise it stays. So the compass has no influence (`rule_free`). The output is all neighbours, and all nodes
within two hops next to a fellow that is seen, contracted or expanded. One of the final configurations has a survivor that
stays expanded toward the node of the other one, so the output has to count expanded fellows.

## The proof

* The checker has a place for each particle: dead, contracted, contracted with a decision to expand that is not executed yet,
  or expanded. `evp` is the next event of a particle that can change its place.
* The certificate has 360, 637, 727 and 713 states for the black holes `(0,0)`, `(1,0)`, `(2,0)`, `(1,1)`; all others are
  rotations of these (`reps`). The states are numbered so that each event that changes a place leads to a state with a smaller
  number, up to the order of the particles. If no event changes a place, the configuration is at the goal. `ok0`-`ok3` check
  this and `in0`-`in3` check that each start is there, by `decide +kernel`; the whole file compiles in about 35 seconds.
* `cell_eq`, `adec_sound`: the checker reads and decides what a particle of the run reads and decides, in the plane turned by
  `g`, for all rotations. `Lk.step`: one event of a run keeps the state, or is an event of the checker. `progress`: by fairness
  an event that changes a place does take place. `run_ok`: induction on the number of the state.

## What the searches say (guides, not proved in Lean)

`ownscratch/lane2/t7510`, about 26 CPU-minutes. Tables with one entry for each view up to rotation; every order of looks and
moves, so also delayed moves.

* **Interior of an area, no compass, bent start** (`g6.cpp`): some tables survive while the particles stay within 4, 5 or 9
  hops; they drift away. So delayed moves alone do not settle (1); an argument has to use the boundary.
* **With boundary** (`b.cpp`, `b3.cpp`, `b4.cpp`): on the hexagon with 19 nodes the table of this file. On the hexagon with 37
  nodes and on parallelograms with 7×3, 5×4, 12×3 and 7×4 nodes the search ended at its time limit, with neither a table nor a
  proof that there is none.
* `an.py`, a second program written from the definitions, found the same states for the table of this file, and no cycle.
* **Can a rule with compass be reduced to one without?** Only if the rotations are chosen anew at each look: then the adversary
  chooses among the directions that are equivalent at a symmetric view. For this game in the plane (`fr2.cpp`) tables also
  survive, from both starts. For rotations that are fixed for the run no reduction was found. The search over rules with
  compass in the plane (`w.cpp`, `w2.cpp`) ended at its time limit if a particle that sees nobody stays, and gave almost no
  failing runs if it walks.
-/
namespace MobilityMatters.Survey.BlackHoleSearchAmoebots
open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter
namespace OneColourClash
open Fresh OneColourFixedOpp OneColourProximity OneColourSide
open OneColourSchedules (R R_add R_sub R_dir R_mul R_zero R_inj R_hex only only_some only_shift Free perms)
open OneColourReached (ball nd start_shape perm_comp perm_inj perm_surj perm_id)
open OneColourBent (stp stp_eq eqn eqn_iff hx hx_iff sb sb_eq)
open OneColourTwo (fzn fzn_eq fzp fzp_eq)
open OneColourFixed (Hex)

/-! ## The rule -/

/-- **The area**: the hexagon with three nodes on each side, 19 nodes. -/
def hexagon : Area := ⟨-2, 2, -2, 2, -2, 2⟩

/-- What a particle reads at a node, as a digit: `0` empty, `1` contracted, `2` boundary, `3 + t` expanded in direction `t`
of the frame turned by `r`, `9` expanded toward a node out of sight. -/
def dgt (r : ZMod 6) : Cell 1 → ℕ
  | .empty => 0
  | .contracted _ => 1
  | .boundary => 2
  | .expanded _ none => 9
  | .expanded _ (some t) => 3 + (t - r).val
  | .self => 10

/-- The view in the frame turned by `r`, as a number with 18 digits to the base 16. -/
def num (v : View 1) (r : ZMod 6) : ℕ :=
  ball.foldl (fun n p => n * 16 + dgt r (v.far (r + p.1) (r + p.2))) 0

/-- **The table**, 41 entries: a view and the direction of the expansion. The digits are read as in `num`. -/
def tab : List (ℕ × ℕ) :=
  [(0x000000002220102200, 0), (0x000220002222102220, 0), (0x002200122220022200, 5), (0x002220002220122220, 1),
   (0x002220102220022220, 5), (0x022200022200222200, 0), (0x100000000000000000, 5), (0x100000000000100000, 5),
   (0x100000000222000221, 4), (0x100000002220102200, 3), (0x100000022200022000, 0), (0x100000022200022001, 0),
   (0x100000102220002200, 3), (0x100000220002200002, 4), (0x100000222000220000, 3), (0x100000222000220001, 1),
   (0x100022200222000222, 0), (0x100040022200022000, 2), (0x100220002222002221, 1), (0x100220102222002220, 0),
   (0x100222000222002222, 0), (0x100222600222002222, 1), (0x100300000222000220, 0), (0x101000002220002200, 1),
   (0x102200022220022200, 0), (0x102200122220022200, 5), (0x102220002220022221, 1), (0x102220012220022220, 0),
   (0x102220102220022220, 1), (0x102240022220022200, 5), (0x110000200022000022, 2), (0x110022200222000222, 2),
   (0x122000222200222001, 5), (0x122200022200222201, 0), (0x122200122200222200, 0), (0x600000000222000220, 5),
   (0x600000200022000022, 5), (0x600000220002200012, 4), (0x600000622200022000, 1), (0x622000222200222000, 4),
   (0x622200022200222200, 4)]

/-- The entry with this number. -/
def fnd (n : ℕ) : List (ℕ × ℕ) → Option ℕ
  | [] => none
  | x :: l => match Nat.beq x.1 n with
    | true => some x.2
    | false => fnd n l

/-- Some entry, read in some frame, says: expand in direction `a`. -/
def tells (F : ZMod 6 → ℕ) (a : ZMod 6) : Bool := dirs.any fun r => match fnd (F r) tab with
  | none => false
  | some d => decide (a = r + (d : ZMod 6))

/-- **The rule** (found by the search): the table is read in all six frames, so the compass is not used. A particle whose
view is not in the table stays. -/
def rule (v : View 1) : Option (Fin 1) × Silbot.Action :=
  (none, match only (tells (num v)) with
    | none => .stay
    | some a => .expand a)

/-- A fellow stands there, contracted or expanded. -/
def occ : Cell 1 → Bool
  | .contracted _ => true
  | .expanded _ _ => true
  | _ => false

/-- The path `a, b` ends at a node next to a fellow that is seen. -/
def Nxt (v : View 1) (p : ZMod 6 × ZMod 6) : Prop :=
  dirVec p.1 + dirVec p.2 ≠ 0 ∧ ∃ d e g : ZMod 6, occ (v.far d e) = true ∧
    dirVec p.1 + dirVec p.2 = dirVec d + dirVec e + dirVec g

instance (v : View 1) : DecidablePred (Nxt v) := fun _ => by unfold Nxt; infer_instance

/-- **The output**: all neighbours, and all nodes at distance two next to a fellow that is seen. -/
def out (v : View 1) : Finset (List (ZMod 6)) :=
  (Finset.univ.image fun a : ZMod 6 => [a]) ∪ ((Finset.univ.filter (Nxt v)).image fun p => [p.1, p.2])

/-! ## The checker

A state has a place for each particle: dead, or `at u s` with `s = 0` for a contracted particle, `s = 1 + d` for a contracted
particle that has decided to expand in direction `d` and has not done so yet, and `s = 7 + d` for a particle that is expanded
in direction `d`. -/

inductive Pa where
  | dead
  | at (u : Node) (s : ℕ)

abbrev Tr := Pa × Pa × Pa

/-- The 18 nodes within two hops, in the order of `ball`. -/
def pos : List Node := [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1), (2, 0), (0, 2), (-2, 2), (-2, 0), (0, -2),
  (2, -2), (1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2), (2, -1)]

def ad (p q : Node) : Node := (p.1 + q.1, p.2 + q.2)

/-- The digit for a fellow at `x` in the state `s`, read from `u`, in the frame `0`. -/
def dg1 (u x : Node) (s : ℕ) : ℕ := match Nat.ble 7 s with
  | false => 1
  | true => match hx 2 (sb (stp x (s - 7)) u) with
    | true => s - 4
    | false => 9

def here (x : Node) : Pa → Option ℕ
  | .dead => none
  | .at v s => match eqn v x with
    | true => some s
    | false => none

/-- The digit at `x`, read from `u`, in the frame `0`. -/
def raw (u : Node) (q r : Pa) (x : Node) : ℕ := match hx 2 x with
  | false => 2
  | true => match here x q with
    | some s => dg1 u x s
    | none => match here x r with
      | some s => dg1 u x s
      | none => 0

/-- The digits, packed. -/
def pck (f : Node → ℕ) : List Node → ℕ
  | [] => 0
  | p :: l => fzn (f p) fun a => fzn (pck f l) fun b => a + 16 * b

/-- A digit in the frame `r`. -/
def tD (r n : ℕ) : ℕ := match Nat.ble 3 n && Nat.ble n 8 with
  | true => 3 + (n + 3 - r) % 6
  | false => n

/-- The view in the frame `r`, from the packed digits. -/
def nn (G r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17].foldl
  (fun n j => n * 16 + tD r (G / 16 ^ (6 * (j / 6) + (j % 6 + r) % 6) % 16)) 0

def cnd (G : ℕ) : List ℕ → List ℕ
  | [] => []
  | r :: l => match fzn (nn G r) fun n => fnd n tab with
    | none => cnd G l
    | some d => (r + d) % 6 :: cnd G l

/-- The decision: `none` if two entries fit. -/
def adec (u : Node) (q r : Pa) : Option (Option ℕ) :=
  match fzn (pck (fun p => fzp (ad u p) fun x => raw u q r x) pos) fun G => cnd G [0, 1, 2, 3, 4, 5] with
  | [] => some none
  | [a] => some (some a)
  | _ => none

/-- A particle is expanded along the edge from `u` to `w`. -/
def edP (u w : Node) : Pa → Bool
  | .dead => false
  | .at v s => Nat.ble 7 s && ((eqn v u && eqn (stp v (s - 7)) w) || (eqn v w && eqn (stp v (s - 7)) u))

def ocP (w : Node) : Pa → Bool
  | .dead => false
  | .at v _ => eqn v w

/-- What becomes of the first particle, if it looks, or executes its decision, or contracts; the black hole is `b`. -/
def evp (b : Node) (p q r : Pa) : Option Pa := match p with
  | .dead => some .dead
  | .at u s => match s with
    | 0 => match adec u q r with
      | none => none
      | some none => some (.at u 0)
      | some (some d) => match hx 2 (stp u d) with
        | true => some (.at u (d + 1))
        | false => some (.at u 0)
    | s + 1 => match Nat.ble 6 s with
      | false => match edP u (stp u s) q || edP u (stp u s) r with
        | true => some (.at u 0)
        | false => some (.at u (7 + s))
      | true => fzp (stp u (s - 6)) fun w => match ocP w q || ocP w r with
        | true => some (.at u (s + 1))
        | false => match eqn w b with
          | true => some .dead
          | false => some (.at w 0)

def tg (t : Tr) : ℕ → Pa
  | 0 => t.1
  | 1 => t.2.1
  | _ => t.2.2

def evs (b : Node) (t : Tr) : ℕ → Option Pa
  | 0 => evp b t.1 t.2.1 t.2.2
  | 1 => evp b t.2.1 t.2.2 t.1
  | _ => evp b t.2.2 t.1 t.2.1

def ptt (t : Tr) (q : Pa) : ℕ → Tr
  | 0 => (q, t.2.1, t.2.2)
  | 1 => (t.1, q, t.2.2)
  | _ => (t.1, t.2.1, q)

def eqp : Pa → Pa → Bool
  | .dead, .dead => true
  | .at u s, .at v s' => Nat.beq s s' && eqn u v
  | _, _ => false

/-- The places are the same, up to the order `perms[π]` of the particles. -/
def sam (t u : Tr) : ℕ → Bool
  | 0 => eqp t.1 u.1 && eqp t.2.1 u.2.1 && eqp t.2.2 u.2.2
  | 1 => eqp t.1 u.1 && eqp t.2.1 u.2.2 && eqp t.2.2 u.2.1
  | 2 => eqp t.1 u.2.1 && eqp t.2.1 u.1 && eqp t.2.2 u.2.2
  | 3 => eqp t.1 u.2.1 && eqp t.2.1 u.2.2 && eqp t.2.2 u.1
  | 4 => eqp t.1 u.2.2 && eqp t.2.1 u.1 && eqp t.2.2 u.2.1
  | _ => eqp t.1 u.2.2 && eqp t.2.1 u.2.1 && eqp t.2.2 u.1

/-- Slot `j` of width `w`, 30 slots in each number. -/
def slo (M : List ℕ) (w j : ℕ) : ℕ := M.getD (j / 30) 0 / 2 ^ (w * (j % 30)) % 2 ^ w

def crd : ℕ → ℤ
  | 0 => -2 | 1 => -1 | 2 => 0 | 3 => 1 | _ => 2

def pa (n : ℕ) : Pa := match Nat.ble 325 n with
  | true => .dead
  | false => fzn (n / 65) fun x => fzn (n / 13 % 5) fun y => fzn (n % 13) fun s => .at (crd x, crd y) s

/-- State number `j`. -/
def row (M : List ℕ) (j : ℕ) : Tr := fzn (slo M 27 j) fun n => (pa (n % 512), pa (n / 512 % 512), pa (n / 262144))

def okP (b : Node) : Pa → Bool
  | .dead => true
  | .at u s => Nat.ble s 12 && hx 2 u && !(eqn u b)

def dst : Pa → Pa → Bool
  | .at u _, .at v _ => !(eqn u v)
  | _, _ => true

/-- The particles are on different nodes of the area, not on the black hole. -/
def okT (b : Node) (t : Tr) : Bool := okP b t.1 && okP b t.2.1 && okP b t.2.2 && dst t.1 t.2.1 && dst t.1 t.2.2 &&
  dst t.2.1 t.2.2

/-- The fellow is seen from `u` and stands next to `b`. -/
def nbP (b u : Node) : Pa → Bool
  | .dead => false
  | .at v _ => hx 1 (sb b v) && hx 2 (sb v u)

def gdP (b : Node) (p q r : Pa) : Bool := match p with
  | .dead => true
  | .at u _ => hx 2 (sb b u) && (hx 1 (sb b u) || nbP b u q || nbP b u r)

def alv : Pa → Bool
  | .dead => false
  | _ => true

/-- A final configuration at the goal. -/
def gdT (b : Node) (t : Tr) : Bool := gdP b t.1 t.2.1 t.2.2 && gdP b t.2.1 t.2.2 t.1 && gdP b t.2.2 t.1 t.2.1 &&
  (alv t.1 || alv t.2.1 || alv t.2.2)

/-- `1`: particle `m` changes nothing; `2`: its event leads to a state with a smaller number; `0`: neither. -/
def st1 (M J : List ℕ) (b : Node) (k : ℕ) (t : Tr) (m : ℕ) : ℕ := match evs b t m with
  | none => 0
  | some q => match eqp q (tg t m) with
    | true => 1
    | false => fzn (slo J 39 k / 2 ^ (13 * m) % 8192) fun c => match Nat.ble k (c / 8) with
      | true => 0
      | false => match sam (ptt t q m) (row M (c / 8)) (c % 8) with
        | true => 2
        | false => 0

def chk (M J : List ℕ) (b : Node) (k : ℕ) : Bool := match row M k with
  | t => okT b t && fzn (st1 M J b k t 0) fun x => fzn (st1 M J b k t 1) fun y => fzn (st1 M J b k t 2) fun z =>
    match Nat.beq (x * y * z) 0 with
    | true => false
    | false => match Nat.beq (x * y * z) 1 with
      | true => gdT b t
      | false => true

def upto (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && upto f n

/-- The start with the middle particle at `v` and the fellows in directions `d1`, `d2` belongs to a state. -/
def stO (M S : List ℕ) (n : ℕ) (b v : Node) (i d1 d2 : ℕ) : Bool :=
  !(hx 2 v && hx 2 (stp v d1) && hx 2 (stp v d2) && !(eqn v b) && !(eqn (stp v d1) b) && !(eqn (stp v d2) b)) ||
  Nat.beq d1 d2 || Nat.beq d2 ((d1 + 1) % 6) || Nat.beq d1 ((d2 + 1) % 6) ||
  fzn (slo S 13 (i * 36 + d1 * 6 + d2)) fun c => !(Nat.ble n (c / 8)) &&
    sam (.at (stp v d1) 0, .at v 0, .at (stp v d2) 0) (row M (c / 8)) (c % 8)

def stA (M S : List ℕ) (n : ℕ) (b : Node) : Bool := upto (fun i => upto (fun d1 => upto (fun d2 =>
  stO M S n b (crd (i / 5), crd (i % 5)) i d1 d2) 6) 6) 25

/-! ## The certificate -/

def m0 : List ℕ := [
  0x222dd6cba9cea96830d2eb43a9a11e62271d0b627ffc45bbff752a7fed061ffcea68ffa3c9dff2d89fff11707fdd4adffb4987ff3a9b7fe90277fcc227ffc45cdff752cffed861ffcea73ffa589dff3389fff1154ffdd468ffb7587ff3a96ffed0277fd1e27,
  0x2531a683d1bac28732d1ea9400ed165b2a9a066228d3a953116eb2de8753434186554016c4e8f270ce52dd6837584a9873411ea9340ed1e8b2d9a0b62288b75a0ea6eaa5a0c347aa4ea684796c9c682d89e22dd69ba9c2a96830d22ae3a9a11e5c271b8b627,
  0x234e65538db0cb7a2ccd4d54b15500732f24cce3394c45a0ea6eb0a1cc347aa4ea3b4596c9c681388a34e6583a5b0cb7a2cce0db4b155007332264ce3394c51a0ee6eb0a1cc547aa4f43b4596c9e681688a34ea73445b0cb7a2cceac34b15500731399c9c33,
  0x1a0902aaecea3b401b4b68f308cd164e0d8e84e228f445a0ea6eada08c347aa4ea344116c9c681386a531186ca1d4c28d39952dd6c32e1cc3453d1666868258aac13a8ed00732da3cce334593842401388a4711683a9babc8430d1ea93a8d50a5b271a04e1c,
  0x2471182479d4bc8a37552dd6831610c3413b952686823c9eb63a8d4f4682da3cb62d42938343413872531182479d4c28d37552dd6832e1cc3413d152686823caab63a8ed00682da3cb6334593834341388a531183c89d4c28d38152dd6932e1cc3423d15a68,
  0x1a08f42ad8ea6b3416c6a8f2d871284e0d17c682788c11c91e752c652dd54c39bad06e30d04c2549a1a08f45ad8ea713416c768f2d889344e0d19468278f446091e752da22dd54b75a0c38230d04ea549a1a08f272d8ea343a9a0b68f2d89d044e0d0d04e1a,
  0x2510474435b4828f3056a98450696c6f2018c682194411a10d47a0a3cdd60a28b61a5b2a480681a08623046ec79d4a98f37553046eb41a0c3412d952686823d04b63a9a0d05b1a23cb61a47938345b1a09e23046f479d4ab91b7553086eb41acc3412f15268,
  0x23cdd6e411a09a722d9528f4119562681a1c4b61a8f411bb046820a3cb654a3d041a5b1a0685b1a06a45046ec1da0828f2ed528f420696c681d16c681b94411bb0d6820a3cc154a3d141a5b1a0805b1a086510471435a8828f3055e92450696c69201746821,
  0x1b49a2da3d0450549c4c69834194f6681a16c501a8f46dbb04683323cd05ac11d08f7aad952dd5b1bdb4822da3d04565498c68983406902681a16c5c1a8f375a1046823dbab654a3d045b549a068682d86a3cdd6b411a0946f2d9528f4117d56681a1acb61a,
  0x23d117ac6e08c36eb416ae86823dd4b640b75526f6d23cb6cc41139526831a60d05b3a8d05c561386a3d116ec11a0c36f3416ae86b23dd4b654b75566f6d250b68f41139526b31a60d05f3a9a0685b1386a3d156ec11a0c6723416ae86e23ddeb654b75626f,
  0x1e8dd68469a08f6eaa500cb4796d5268199a0b6558f445d5118230dbad054b75a08f752d8eadd549a1a08f2db0d044e549a0b68f3416cea34139384e1a8f445df158230dbad057b89a08f752d8f6dd549a5a88f2db19044e549a0ba923416cea34141404e1a,
  0x222ea6ec45a0c3752a4eac347938ea681396c9c278aba9bb1168319dea93ab0d1e503d9a04e5b270a236ea6ec45a0cc7aaa4eac34795902681396c9c2e75375a1116823dbaa93ab0d1e5b549a04e682d939dcdd68451a08f6eaa4f4c54796d5268169a0b64f]

def j0 : List ℕ := [
  0x1d00e805e03801620e006c03601580a0068034019009906402401800c005c02e01100b00580200150078054028014007004c01a0130090030024011008802c020010005003c01200f007003801000d0038034018006006002c01600500500280080090018024010008001001c002007003000000c0050028014008004002000c006003001000800400100080040000000000,
  0x3b01780ec05cc3a01d00e405a03901c00b007003701b80ae06c02a01b00a086a03501a00d005202601980cc064032013809006203101800c004a82901780bc05c028217009c85a02d01600b004c82b012a0ac05402a01200a405202301400880500270138084040026013009403e02500f0090048023011807404401c011008404201b00d008004001f00c807c03001e00f0,
  0x5902c813409805802c015c0ae04b02501580ac05502a812409005402a014c08e05302301480a405102281440a0044028013c09e043027010809c04d026810508004c026012c09603f01f012809404902480f4078448024011c07604701d011808c04501c8114088038022010c08603702100d808404102080d408003402000fc06683f01f00c887c03d01880f406003c01e0,
  0x7703281dc0c807603b01d40c607503a01880e807303981840c0072039017c0e207103801c00bc05d03781bc0dc06e02e016c0da06d03601b00b406b035814c0a446a03501a40d205902c01a00d006703381440cc06602b81580ca06502801900c806303181540a806203101840c204f42701800c005302f817c0bc05e02901440ba05d02e01700a004f02d816c0b405a0270,
  0x8904a8254128094044021c126093049024810c0850488244108090048023c11e0830470238104081046823411808c04001fc11608b04502280fc08904481f40f8088044021c0f608704301e810c08504281e4108078042020c0ee08303b020810408103a820410007404001fc0fe07303901f80fc07d03e81ac0d407c03e01ec0d207b03d01a00f407903c819c0f006603c0,
  0xb3059829c1640b205302c41620a505802c01480a305782bc1440ae05702b415a0a185602b014009f05582ac13ccaa05502741520a904e02a01500a7053826c14c0a604d029414a0998520290130097051828c12cca205102541420a1050028012809304f827c13c09e049024413a09d048027013809b04d823c13409a047023413209904c026011808b04b825c12c0960450,
  0xd1068832c1a00ca068033c19e0c9464133819c0cd063833418c0cc06603089960cb05f83281940c9064830c1780c8064031c18e0c0063031817a8c506282e41880c405c02dc1860c305b03081840b506083041680c006002fc17e0b305f02f81640bd05e82c41780bc05802bc1760bb05702e81740b905c82b41700b805602ac16e0b705502d816c0a905a82d41500b405a0,
  0xef07783a51dc0ee074039c1da0ed07603b01cc0e507583ac1c84ea075038c1d20e907103a01d00e7070839c1cc0e007303941ca0df07203901bc0dd071838c1b80e207103841b60e107003681c00df06f83641bc0de06c03741ba0d706e03581b80db06d83541a80da06d03641a60d906903601b00d706b83441ac0d006b03541aa0cf06703501a80d3066834c1980d20690,
  0x10d080843421810c080042c1fe90b08504281fc0fd08484242100fc084041c1f690708304181f410508283ed2080fa08203e420610308104081f20f8080840420010007c03fc1ee0ff07b13f81fc0f707e83f41f80f627e03ec1f60f507d03e81e80f307c83e41f00f807903c41ee0f707803d81ec0f507a83bc1e80f407703b41e60f307903c81d80eb07883c41d40f00780,
  0x12b095847c23c52a09504742521290940470250127093846c24c11a093049423212508c049024812308b848c24412208b048424211548a048024011f089847c23c11e089044423a11d08e044023810f08d846c23410e08d046421a11908c0460218117085845c22c116085042422a11508a0420228113083844c22411208304142221110880410a20103087843c21c1020870,
  0x1416a485242801480a4051c28e13e09e851828c1450a284ec28814409d450c28613709b05082841410a084d42681400a004fc27e13309f04f826413109e84f426013c09e04ec27612f09704e827413909c84b425813809c04dc26e12b09504d826c13509a84a425013409a04cc26612709904c824c12509884c424813009804bc25e12309104b825c12d096848424012c0960,
  0x1610b3859c2cc1660b0057c2ca1650b205902bc15d0b1858c2c41620ae056c2c21610b005802b41590af857c2bc15e0ac055c2ba15d0ae05702ac1556ad856c2b415a0aa054c2b21590ac05602a41510ab855c2ac1560a8453c2aa1550a705502a81530a985342981520a905442a214b0a805402941490a7853c29014e0a7053429a1470a3053029814b0a5851429414a0a20]

def s0 : List ℕ := [
  0x0,
  0x0,
  0x4e1000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xba44b500000000000000000d9400000000000000000000000001388000000000000000000000000000000000000000000,
  0x9cd000000000000000000000000002ea00000000000000000960360000000000000000000000000000000000000000,
  0x27200000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x25c000000000000017606d4000000000000000000000000005dd00000000000000000000000000,
  0x980b1100000000000004e92a14f6a0000000000000000000000000000000000000004bd1b600000000000000000000000,
  0x4cd58e8000000000000277551a7bd00000000000002f293153a80000000000000b135400000bc00000000000f60000,
  0x5f526a80000000000000000000000000000000000000017ac9909d8000000000000058c2a200005e900000000007b8,
  0x1ba8000000000000000000000000017c06e000000000000004d0000000000000000000000000000000000000000,
  0x9e0000000000000000000000000000002794000000,
  0x164000000000000004d85481f0400000000027a0000000000000000000000017f49ba9ed00000000000000000000000000,
  0x164aa9500000000000000001f0c0005f8,
  0xf94000302800000000000000009cab2d00000000000000000000000000000000000000000000000000000000000000000,
  0x13eaa9d3e6000000000000000000000004f8000000000030013815300000000000000b28,
  0x4fe8000000000000000000000000000013f00000000000000000000000000000000000000000000000000000000,
  0x30413a000000000000000003780000000c1a00000000000000002768df4000000,
  0xfa00000000001400aa000000000000000000000c244f550280000000000002cd554a00000000000000000000000000000,
  0x9f0a09000000000061859d2ab400000000000000007dd00018740000000000000faa00030a000000000000000009e0b30,
  0x13f56780000000000000a0b5541f600000000000000000000,
  0xc4a50500000000000000000e0c00000031000000000000000000a003810000000000000,
  0x0,
  0x50800000000000000000000000000000142a00000000000000000000000000000,
  0x71000000018a4000000000000000050d1c68000000000000000000000000000000000000000000000000,
  0xa1900000000000000000000000000000000000000000000000000000000000000000000000000000000018aca10000,
  0xa1b00000000000000000000000000]

def m1 : List ℕ := [
  0x3ff27777fd6ca9ffba9391e752c7fea92e7fe4ef4ffad95fff772723cea5b7fd5262ffc9d53ff5b2d7fef44e479d4bcffba953ffffadbfea94e479d4c2ffba95bffffaf3fea94ec89d4c2ffba967ffffb0bfea951ca1d4c2ffba8d1ffffbabffff54ffdd4c2,
  0x3fea91fffd4827ffa785bff8cbabfea940ba96c81612a539ff5489ffea416ffd3c33ffc79d5ff55a05d4b654ba9529cffaa45bff520cffe9e2dffe42eaffac502ef5b2a5d4af4e479d4a9ffaa467ff5216fff27757fd6c817aad952ea5aa723cea55ffd525b,
  0x1387537ffd586fffaa469ff8f445529c3aba95275ffac8dfff548d7ff1e89aa53a7577aa4ebff3a9bffea91dffd3c39ffc7a32a9519d5eaa93affd4839ffa787fff90c67fea93aba96c755b2a539ff548e7fea41fffd3c27ffc9e33ff549edd4b63daf1529c,
  0x3fe9c342a4ea684e1a069ff388bbfe9e342b8ea684e1a06bff1a0bbfea4347fd3c6b5a1d4d09c340effe681a7fd5268ffa90d7ff4f1c63d1175270ea68ff9a469ff549a7fea935ffd4871ffa78691e88bbd387534ffcde34ffaa4dfff549c7fea41a47a22f5,
  0x3fe680d7fcd8637a2b4d1044e1a176751daa4ea34ff9a039ff3918de8b3344193868609d476a93a8d7fe68117fcc6277a2ccd50c4e1a152751dffcd0277a2cce1114e1a1527a1dffcd0287a2cceb144e1a152801dffcd02e7a1d4d11a4e1a152681dffcd62e,
  0x16c6f207fcb656ffa70671a4e16d6ca9207fcbe56ffa70b6b6549a16c75347fcca56ffa7cb6bc549a16c7535ffcac1affa94b6c2549a16c7538ffcb61aff9a0b6ea549a16c751a7fcba1aff9a0baee549a16c751affcc61aff9a0c6f4549a1b89c342d8ea3b,
  0x2229c13c31382d8327067044e16d6c681a7fd0a5bffa70731a4e0fe289c13c45382d8627067064e16d6c681d7fd165bffa707f1a4e09e289c16c45383386270b6b634103fe5b277fd38278d2705b144e0ce229c2dad8d240ff96ca1ff4e0b6349c19c51385b,
  0x2089c13b71382d6b27066d04e16d52681a7fd2482ffa70d71a4e1c6289c1a4453839862707f064e09e089c16b7138336b270b6ab340d3fe98417fd38718d27069144e0e6229c1fc313827832705b044e0cdb89c2dac4d034ffa08b7ff4e0d2349c1cc51383f,
  0x1a09c13aa4d6633a9a069ff6626a229c35c3138718327069044e0e5b89c1fb593827682705aa93898cf6681a7fd98828a270d7114e1c6189c1a4193839822707edc4e09dac9c16b4138335498c6881340d3fe8f41469386b8a270e3114e0d2189c1cc19383f,
  0x1ac9c35b413871549a067ff61a3db89c35b5938716827068a93416cea3413ffd8c8f82270d6dc4e1c5ac9c1a3413839549a0ba751a0a3fecc47c19386b82270e2dc4e0d1ac9c1cb41383f549a0c6751a0bbfecc4a431386b83270e3044e0d1b89c1cb59383f,
  0x3ff0468341387561a70d1ff6823d3868139d4d02765a7101ff82351a09c3d3153868ffb511e9e3409cf66813ffe08da6827100cb4e1a3feda47a90d027409a04fff8223ffeda4ab413868549a04fff8423ffeda4db59386868270d6a9340b7ff0e47ffdb4c3,
  0x1385b1127106804e224f4cb5d2718ac04e30d3875ffc6dacd05b271388234445a08f4e16c4e9c44a0196c04e315387561a70f5ff8db71a0ba4e27106688a3411e9c2e89d969c3ab15387a61a7101ff8dc11a0c04e27112688d3411e9c3189d969c3d3153880,
  0x222d04e341529c4e23cd09c2d869389a40271047a4e20ceac04e22596b14e3156c9c61ae939ff8ab40dc5b13c45a0c688b4142d055a71389434270b61c4e209009c419e938893ab2d6c9c62ae938c360273ff1b681d0b62788b4199116829da0b14e2713468,
  0x16c9c41ac5388961aad38c554a71007313ca634d0340cc449c47a0138943d27134756027104ba4e20d6c9c44b15569c61ac538cb54a71005b13ffe52d03416c449c4a201389a3d27104756027106ba4e22596ab4e315629c61ad939ff88b40d05b13c45a0c3,
  0x1629c4d2ad388254a7106803996c80271148e22d03409c38c04e23d749c4a2d9389a58a7104ab4e20d529c44a00e65e94c45a06813889388f3ab0138945d27134b64e209629c41aad388961aa53880399925314681a05a224e23cf49c4a1d5809c4d2e93882,
  0x1529c2a9a0b63b328d04f1e88c11529c479d4d05b1a09c352388c11569c47aa538943d1a0b634138725311822c5388f55a7128a94e26900682d8d04e2294c460eb64e23d629c4a2ad389a54a7104803696c74271147a22d03409c352988c35749c47ad93894,
  0xa0270d260d05b2b09c34983417cb6270d260d0652d8a0349834068b62e0d1a0b61a3596c34712d868b6340d2a5385b2d8d036a94e17cb63410aa538652e8d042a94e068c63410aa53820340d042a94e099529c271a0b6342d8d04ea94e13cd05b1a97c6827,
  0x10a5b2724cce334596c9c99338cd165b2799c9c334596caa8f270cd1e8b2da3cb64e4e23d048f2e139388f42a3cc44e4e23d169c47939389227271304e4e16c9c5b2709d3e5b2716c9c285296c9c5b270b8d05b271a0b64f3416caa8f3416c9c270d248d05b,
  0x1b49a2da3d04506d208b68f411591e822da3d045f47a08ca8f410691e840d23d141a49228349845069145b0d23cb61a47938348f2d871284e0d23cb6224d138348f2d89d044e0d23cb62d42938348f2d8cd164e0d23cc2334593836822d9391e6719a2c9c21,
  0x186962ac39968f6830cab0e6823da0c347c11a09c6830d230868271a0c34bc39a09c6830d38d461a71b4c34e30d388f61a3c9cc35023d868f2830d4c8f61a3cacc34796d8a8f2db2d1e5b6823cb6c341139a88f2db19044e6d23cb6cc41139b4942da3d044e,
  0x208d04a411a09a8234105076820a1ad041435a88286b69050d47a09a0c3413411e826b30d04d047a15b8c3413411e8b8230d04d04793a10c3413411e4f8730d04d0479561cc34234120558230d1f0e61a29a0962ac21868f6aa58ab0e61a3db6962ac398a8f,
  0x1118230e2b0461c6e08c38234187046831a08d066411a08f]

def j1 : List ℕ := [
  0x1d00e806003801c00b806c02c01b00d006802a01900c8050030018009805c02e01200b004402c01500a8040028014006804c01e013009004801c8110068044020010006003c01e00b007003801400d006802401000c006002c016007005002800c0090048014008008004001c00e00300300180040050028005000004002000c006003001000800400100080040000000000,
  0x3b01d80d007403401d00e406603201c00c407003701800dc06c03601780b806a03501a00d005a03301680b006402c01580c405403101800a406002801780bc05c02701700b405a025016009404802b01200ac05402301500a404402901080a0050027010009c04c02600f809404a01e0120078048023011807404402200e0070042021010006c84001f00f806803c01e00c8,
  0x5902c81560b005302c015c0ae05202b01580a2055028015409e05402a014c09c053029014809a051028812c0a004a028012409e04f027013808a84d0268114098048023812c08c04b02501148940450248124090042020811c08204002300fc08c04502280f808804401e80f0086043021010807604101d80e808003a01c80fc07083f01f00f806e03d01e80d806a03c01e0,
  0x7703981dc0e407603b01d40ea07103a01c00e807303781cc0da07203901c40e206c03801c00d686f03501bc0dc06903401980da06d03601b00cc86b03281ac0d406a03201a40c606203401880c206703381800cc06602f81940bc06503201900ba06303181700c405c02d81840b604c03001800b405f02f81640bc05702f01740b005d02e01700ae05b02b816c0b405a02b4,
  0x9504a823c12808e04a024c11a093046024812408b0488244120090045023c11e089047022111c08d046821c10c08c046021411608b045022810a0890448210110084044021c10e083041021810c0850408214108084040020c10607f03f020810408103e820410008003e01fc0f687f03d01f80fc07d03c81f40f807803e01d80f607b03b81e80f407903c81d90f007403c0,
  0xb305782cc1640ae05902c41620ad05682c01600af05782b015c0aa05702b41520ad05402b01580ab055829c1540a645502a414a0a905202a01500a7053828c14c0a205302941420a505002901480a3051827c14409e051028414209d04e028014009f04f826c13c09a04f027413a09904c027013809b04d825813409504d026412809904c024c13009204b825c12209604b0,
  0xc906883201900d0063831c19e0c6063033819c0cd06683141980c4066032c1960c306183281840c206483041820c8060030018e0bf05f831818c0c506282f81880bd462030c1860bc05e03081760bb06082e81740c005c82e417e0bf05f02e017c0bd05e82dc1780bc05b02d81760b505a82e81680b405c82e41700b305c02dc16e0b205b02d81620b105a82c01600b405a0,
  0xe4077838c1c60ee07103881da0e107083b01d80e007583ac1d40df07503a40dc0de06f03a01ba0dd07383701b80e606d836c1ca0da06d03901b20d907183601b00e206b835c1c20e106b03801c00df06aa37c1bc0de06a03501ba0d306983701a40d206d83441a20da06803401b20cf067836019c0ce06b835c19a0d606b03541980d506a03501960cb06983281940d20648,
  0x10d086840c218102086040421610b08504282000ff08483f81fc10807e83f420e0fc07e04181f60fb08283e81f410407c840c2060f808103dd2040f608084042000f508003d01fe0f307983f81e40f207e83c41e20fc07803c01f60ef07783e81dc0ee07c83b41f00f807603dc1d60f707583d81ec0f507503d41d20f407403a01e60e707383c81cc0e607883941ca0f00720,
  0x127095849825412a09284a42521240940488250121093848024012608f849424a11e092049023a123091847024411b091046824211908c848023011808f845c23c11e08b047423a11508e047022811b08d844c22411a0888444232110088046021e10f08b843822c116086845421811508a045021691308984282121120840420222107083844020c106087841420a10e0820,
  0x1490a485082901480a0850028e1470a304fc28c13e0a2851427a1440a204ec28613a0a105082781410a084ec2741400a004fc27213f09c04f827c13709e84f427813c09b04ec27613409a04e827413909c84d426613809c04cc26e13709b04c826c13509a84c426013409784cc26612e09904b426413109884b012e13009584ac25e12a09704b825212d09404b42581284960,
  0x1670b385742cc15c0ab05942b255c0ab856c2c815b0ad258c2b41620ac85842c21580b0055c2c015f0ab057c2aa15e0af05742a815d0ae0544a9c14f0a9a56c2a615a0a905482b21510ac05602a01570a7855c2ac14e0ab05342aa1550aa05302a81480a9852c2961520a505282a21470a805252a014f0a4253c29c1472a7051829a14d0a605142981410a5850c28614a0a00,
  0x1850c285dc3081760c2060c2ea1830c106082e81810b985a03001720b985fc2e21720b8b5f82dd1690b805f42e016f0be05bc2dc17b0bd05b42f416c0bc85e42f01780b585dc2ee16a0bb05a42ec1750b405d42e81740b385cc2cc15f0b905942cc1710b115942c01640b805902c616f0b185892dc16d0b685842ba16c0b605ac2d615e0b505a82bc1690b005a42d015f0b40,
  0x1980d1865c32e1a20cac65832a1a10ca068034019f0c9867c33c1922cf067432219d0ce067030619b0c7864033418e0c78639b3218d0c6866031818c0cb862631618a0cb06283121950c206503281870c9864c3241880c906443221870c806042ea18f0c0060431c17f0c005fdb1a17e0bf06302f71760be862c2fa17c0c505f02f61890c405e83101790c3861c30c1860bc0,
  0x1b80e086dc36e1c00db06fc37e1b50df06f83681b20de86f43661bc0de06ec3761b20d8b6e83741b00dc86bc35e1b80d706b836e1ad0d686d83581b50da86ae3681b40d506cc3521b30d906a03641b10d8869c34cdb00d2869435e1a40d206b83461a30d686883441ac0d0c6803561ab0d506a833e1a90cf06a435019d0d4069c34e19c0d3066833619a6d286643321a40cc0,
  0x1df0ef876c3bc1de0ed4765bba1dd0ec07703b81d70ed87583aa1da0ed07643b21d40e987603b01d20eb87443a21d60e8073c3aa1d50ea075039c1d30e987343981d20e9072c3a21ca0e807403921cf0e4073c38e1ce0e7073439a1c40e187303981c20e587043821ca0e007243921bf0e406f83901bd0e3871c3781c60e3071438a1bb0e207103661ba0e1870c3721c20dc0,
  0x1fb0fe87f43f81fc0fd07e43f61fb0fd07e83f01f90fb87e43f01f80fb07dc3ea1f70fa17d83ec1f50fa17d43e61f40fa07c83e61f30f897c83e41f10f887bc3e01f00f707bc3de1ed0f707b83d81eb0f687b43d81ec0f507a43d61eb0f507a83d01e70f487a43d01e80f3079c3ce1e44f307983ca1e50f287883c81e40f087803c61e30f107883be1e10f087783ba1e00f00,
  0x21910d886c43021a10d086443221710b186043021710b885442821610b085442a21390a0850424a13109284c424210109084442220f108083842020f107883441c20c307083441a20c106082c41820b105082c414209105081c412209104082040c205103881c40c206102080c40a2051020810407203101880840420210088044022008ff08004001fd0ff87fc3f81fe0ff0,
  0x23911b88e447023811b08d446e23711b08d846a23511a88d046823411988cc46623211908c446423111808c445e23011808b845e22f11698b845c22c11688b445822c11508a445622b11508a845022711488a4450228113089444e2271130898448223112889444822411108844462231110880444221110887c44021d110087c43e21c10d887843c21a10e887443821c10ca,
  0x25712a995c4ac25412b09544aa25312999504a825312989444a025212909444a224f12709404a024f127893449a64e127093049a24d125893049824a725892c49424812509244922471240918490247123891448c244523091448a2441218910488242121890c48224212108fc48224111f090048023d11f88fc47823e11f08f447623d11d08f047823b11c88ec47423a11c0,
  0x27513a89d04e827413989c84e627313889c84e427113809c44e026f13809bc4dc26f13609b84dc26b13689b44d826c13509a44d626b13509a84d026713489a44d026813309944ce26713309984c826313289944c8264131098c4c626113109804c426113089784c025d13009704be25f12f09784b425b12e89744b425c12e09644b625b12d09604b425712c89644b025612c0,
  0x13d89f04f827a13d89ec4f267a13d09e44f227813c09e04ee27713b89d84ec27613a8]

def s1 : List ℕ := [
  0x0,
  0x0,
  0x7fd000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1e34ecd000000000000000038b400000000000000000000000001ff8000000000000000000000000000000000000000000,
  0x91d0000000000000000000000000078e00000000000000001d90e28000000000000000000000000000000000000000,
  0x24600000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x894000000000000045621e40000000000000000000000000115d00000000000000000000000000,
  0x22610410000000000ae88014075f4a000000000000104d60aabb4000000000000000112d87a00000000000000000000000,
  0x664ed55128000000000000249533a75d00000000000008b2c4d6008000000000000104380c41222c00000000001f40c10,
  0x55d27e8000000000000000145a3ad19a00000000000003c8dda092051400000000005102660750f210000000000758,
  0x24280000000000000000000000000156090000000000000004f8000000000000000000000000000000000000000,
  0x1200000000000000000000000000000004814000000,
  0x249000000000020c133091046a400000000048224a508d83280000000000004d9666b20d00000000000000000000000000,
  0x1340c1900000000000006113b75f0a00000000000000000000000000000000000249b22592a000000000000046ae111360,
  0x21d2b2800000000000005d4a0a2a500000000000003b2a6958480000000000000c1b76c0000ec00000000001f00000,
  0xaac43017000000000000002b014000002a900000000002a0,
  0x1128000000000000000000000000000004400000000000000000000000000000000000000000000000000000000,
  0x9b44ce000000000000000012f800000026da000000000000000099ecbf4000000,
  0x27600000000000000af094849a400000000030a0000000000000000000000030d55eac2d00000000000000000000000000,
  0x276b295000000000000000049ac000c30,
  0x0,
  0x26a0ad00000000000000000000000000098000000000000000001500000000000000000,
  0x0,
  0x9f00000000000000000000000000000027ca00000000000000000000000000000,
  0x1c6000000000000000000000000000ee571a8000000000000000000000000000000000000000000000000,
  0x3390000000000000000000000000000000000000000000000000000000000000000000000000000000000001dc0000,
  0x33b00000000000000000000000000]

def m2 : List ℕ := [
  0x3feb140b796ca9ffad902e45b2a7feb654c4608ddffad95f118237bfeb65ac4608e4ffb756dff88c13fedd5e7fe2306ffb7585ff88c33feea6effe290cffbbdbbff8d433fef56effe18ddffbd5bdff88b77fef5727fe22e0ffffdebff88b9bffff6effe22a9,
  0x1baa93affd5269ff9a468dd549ebfea937ffcde346eaa501ff561bffea91a3a96c756eaa4d1ff591bffea91aba96c7b6eaa4d3ff3a9bffea91dba96c816eaa4dfff549d5d4b654b75566fffaa4f6ef5b2a5bab137ffd52817aad952dd5b1bffeab40b756ca9,
  0x138681affcd055ffa951fff3189ffe68112d0ea684e1a077ff479a3fe6813a70ea68ffa44d1ff340a1387534ffd2e68ff9a05c9c3a9bffe9c347fcd62e54a70eaea549d7fe9e347fce22e54a74eaef549d7fea4347fc682e54a8ceaf5549d7fea9347fcd034,
  0x3fe68107fd4a26ffa7c9cf4599d7fe682effcd05fffa94caa9400effe630d7fcd026ffa949dff4f93de875347fcd063ff9a0cbff5286952681dffcd04effa949fff4f957fe6c31ffcd01a549d4d09c340d3fe6827ffd4a55ffa7d1fff3918ffe680e2b8ea68,
  0x3fe5b2b7fd3e5f7a2a4d0e44e16d6c751dffcbe56ffa7ccaf4569a3fe9c2daecea3b549d469ff3295bfe9f0d3d16668ffa7cb6c13a8ed52751affcac1affa7c40f4599abfea52daa4ea3bff96c35ff52883fe9f133d16670ff9a0b7ff5297d527a1dffcba1a,
  0x3fecc417fd4c8f5b1a081ff47a0bfe8f2dad8d240ffa4905ff4916d6c6f207fd3082ffa60b6b654903fe822dffd30605b2a4d0b63a9a3fe852dffd30665e2a4d0b63a9affe8b2dffd304e612a4d0b63a9c7fe5b273a952685b1d469ff2d941dca9342d8ea35,
  0x15271319ecd034ffc391fff4e099c89c27379384f6ea70aaa9318d102681a7fd868fffa709ce44e13dbc9c2ab75388f549a069ff6323ffe9c27b9138556f2711eab340d3fecc47ffd3855722711eb1340d3fecc4a7fd388f5b1a069ff6626bfea047ad8d03a,
  0x1bc9c32b75381a549a0b6751a09fff046a7fd385f72270cade4e069ba9c102a4d05d3a8d051ff8236bfe9c32b91381a6f27040dd4e0995268319d4682effc111fff4e069c89c1037938266ea709ca93598cea681a7fe108fffa7040e44e099bc9c27375384f,
  0x2289c19ffe22d088a70b6dd4e09d3868139d4d0278d27067ff8ab42289c2db75382d4f1a04e7b3409fff1b68469385b6ea7066a43409d026813ffe36d66ea70b6a93409fff1b6e379385b6ea70bea9340b7ff1b82379385f6ea70caa9340cfff0468391385f,
  0x3fee8681d0b6276e270b6dd4e1c5385b1146938398a2707f114e09e189c16c193833ffba1a3044e16dba9c1a270b6278d2707f144e09e229c16c313833ffba1af064e16dba9c1ca70ba278d2704f144e0b6229c19ffe22e886270b6dd4e0fd386313c69382d,
  0x2289c38c4538348627073064e0fe089c13b71382d6b27067ff6eb40d05b13b41385b6ea70d09c2d86a349c38c51383488a70730c4e0fe0c9c13c11382d6e27067ff71340dc5b13b59385b6ea70d69c2d872349c1a451383988a707f0c4e09e0c9c16c113833,
  0x1b89c1cb59383f682704e8039991bcd05a9a05a228a270d1114e1ae189c38c1938348227072dc4e0fdac9c13b41382d401cc4ee4682d4d0331146938688a270d7114e1c6189c1a4193839822707edc4e09dac9c16b4138334016c4fff682d4d05b11469386b,
  0x2089c34371386b6b270e2d04e0d1006d2d8e84e226eb4152681386a0c9c34411386b6e270e2d64e0d1a09c1ca00e65b2009c44dd682bcd0270e431386883270d7044e1c5b89c1a3593839682707e8039979bad05a9a04e2288a70d10c4e1ae0c9c38c113834,
  0xd05b1a16c682765a7100d04e1e98a9c34455d4dd7537544682d8d4be3413b41388065a70d11b75375d4dd541a0b63b328d04eea6eb41a09c341d4d05b1a09c34ee6eb41ac9c34341386b3d1a0b63413871e8dd6837138686b270d6d04e1c500682d8d04e22,
  0x1388340271127a65ae938c560271869c3a9746821682d9389c411a1d4a94e271128065b0138c54e1d5869c3d18c6821682e9389c419a1d4af4e32d387562a70f4c34e200d03410b41809c4e224d0ea5aa71969c3d315388068270eac34e1a222ea6eba9ba9c,
  0x18ab14e30d6c9c75375525b1a0696ca94e341529c4e23cd09c4d20138823d27106756027112cb58a718ab64e30d749c75385525b1a06d78a94e341569c4e250d09c4120138833d271127565ad938c55d27186c04e3a9cea92d8d042c254a71a0b14e2713468,
  0xd05b0d469d4e64e23cf49c4a1d5809c4d2e938825b27106b14e22586ab4e315529c7a375846b2d86a34ea54a711e804e250f49c4d1d5809c412e938835b27112c555a7186b14e32d529c6eb0952712d869389440271347a4e208eac04e20d749c44b2d569c,
  0xb6270d3a9bab68d39952ba4e23d6c9c4a2c5389a55a7104a94e20d30683296c501a75375791a732a9809c47ae938945b27134b14e209569c41aa538894c1a0345b17069d4dd61469ccb04e23ceac04e251749c4d2d9388258a7106ab4e22586a94e3b9bac2,
  0x1529c13294b64e2d9385ca94e138d05b272a5384f3416c9ea94e154d05b2ac45baa954a711e8f3416c9c270d451baa955a711ea94e25124682d9404e1a8d37552b14e23d569c4a2a5389a4c1a0b6561386a34e054ad9388f58a7128ab4e269529c41260d05f,
  0x1045b2723cce334593842852d939266719a2cb64e4c99c668b2d93cce4e19a2cb65547938668f4596d1e5b272711e82479709c9c47a151e62272711e8b54a70b69c47939529c2fa71244e54a70ca9c4c139529c0d270b64e2d9384ea94e0813e5b2716c9c28,
  0x1988227369285b47a089cda4d16d1e8228369045b47a08ac8f4116d1e822fa3d046547a08348f420691e8a0d249141a4c228348a2d8691e5b0d23c9c1a4796c3894270691e5b112689c1a4796c4e82270691e5b16a149c1a4796c668b270691e6119a2c9c1b,
  0x21cc347b6d2c55873151ec34b1561ccb47b418655873411ed061a3e08d04e34186918434138d061a5e1cd04e341869c6a30d38da61a71869c47b0d1e4e61a811ec34794186a647b0d1e5661a3cb6c54796d968f2db411e5b61a089cd44796d8c82273691e5b,
  0x208d066411d08f823411f046825208d04d411a08283b41050d6820a1ad441435b48286a3d04d061a09a08f4135986826823d0adc61a09a08f45c1186826823c9d0861a09a08f27c3986826823cab0e61a11a0902ac11868f8730d14d04b15610c347b552c55,
  0x1bad865b8db0cb74b6197116c32e22dd65c45bad088b75a7116eb6622dd4e445c49c88ba139116830e22d04e445a0c688b4143116833222d053c45a08f8a3411f1a6823e230461b75a08f8ac1186e26823e370461ba1a08f8234186e86b23e08d0633a1b88f,
  0x1046eb4210dd68439bad06eb4186dd68315bad065b75a4cb]

def j2 : List ℕ := [
  0x1d00d807403401c00e006c03601900c806803401900c805c03001800b005c02e01500b005802801500a804d028014009404c0260110090048020011008803c020010007003c01e00d407003001c00d005803401800a006002c01200b0050021014009004801c010006004001c00e0050030018008005002800d008004001000c006001001000800000100080040000000000,
  0x3b01d80e007403a01b80e406c03901c00e006a03701a00dc06c03301b00d406a03101a00c006803301980bc06403201700c406202d01800b006002f01780ac05c02e01500b405a02901600b005082b01580a005402a01380a404c02901400a004a024013809c04c023013009404a0220108090048023010008c04401f0110078042021010008003c01f00e807c03801e00f0,
  0x5902c814c0b0058029215c0a485702b01440ac05502a81440a005402a014c0a6050429013c0a405102881380a0050026813c09804f027013809604d0268128098049026012c09004b025012808f0490228124090044024011c086047021011808c0450208114088040022010c07e04301f010808404101e810408004001e20fc07643f01d80f807c03d01e80e807803901e0,
  0x7703b81b80ec06e03681d40da06c03a01ad0e807303981a80e407203481c40d2068038019c0e006f03101bc0dc06e03301b40cc06d03601940c806103581ac0d406303501a40d206203401880d006703381850cc06602f81940be05e03201780ba06302e018c0c406202d81680c206103001800b205f02f81600bc05802b81740ae05d02e01590b805b02d81540a805a02d0,
  0x95048025412807a047824c11c093046824812408c048824412008a048023c0e2089047022011c08d043823410c08c046022c1160850450211114089034020c110088041021c102087040021810c085042820010807f042020c0fc07d04102080f808103d820410007904001fc0f007f03f01dc0ec07d03b01d40f807c03a01ec0f607303d01c80e207903801e40f006f03c0,
  0xb305802cc1640af45902c415c0b105802b41600af05602bc15c0ab05702b41540ad05602a41580ab05402ac1540a745502a41520a605402a014a0a7051829c14c0a6051028414a0a505202901400a304f828c1440a204f02741420a1050028013809f04da27c13c09b04f026813a09d04e027013209b04d826012e09a04d026413209604c026012a09304b825c12c0960488,
  0xd106523441920d0068033c1900cf067033818e0c7066831818c0cc062832c1960c4065030c1940c306483241900c2064031c18e0c106083181800c006282fc17e0c406202f81860c306102f41840c106082f01780c005d82ec17e0bf05d02f817c0bd05e82e41780bc05c02e01760bb05b82e81740b905c82d81700b505c02dc16e0b405b02d81660b505902d41680b40588,
  0xe907783a01dc0ee07383b41da0e607603b01ca0eb07583901d4094071838c1d20e207103a01c20e707383801cc0e606f83941ca0de07203901ba0e307183701b80e206d836c1c20da07003801b20df06c037c1bc0de06ba3741ac0dd06e03701aa0d506d83501a80da06983641b20d206c03441b00d006b835c1ac0cf06b03541aa0ce067035019a0cd06983301a40d20658,
  0x1070868414218106086041421610b0850428208103084842420410808403fc20e100083040420c100082841420810407f83f820610307e840820410108083f01f610008003fc1fe0fb07d03f81fc0fa07e83f41f80fc07c83e01f60f707d03e81ec0f907c83d41240f807a03d01ee0f307b03d81e40f5078a3d41e00f407783cc1e60ee07903c81da0f107883ac1d40f00748,
  0x12b095848423c12a095048025212909404a023e127093847822e12608e847424a11c08e049023611b091846823412208c048424211908c048024011f08f845c23c11608f044023a11508a847022811408d844c22611a0888464232112488846023011708b844022c10f08b042822a10e087045021a10d089842c224112086042c222111088044021410f084843c20810e0838,
  0x13d0a484f027814809d84ec28e13a09d05182721390a284e027014409b84dc2861340a104d82841350a085042681400a004fc27e13309f04f826412809e84c426213c09804c027612f09784e825c12e09c84b425a13809604b026e12909b04ac26c12a09a84d425213409a04cc26612809904c824e11f098849824c130092849425e12409204b8246123096848824412c0900,
  0x15d0b385702b81660ad85942ca15a0b205902b21580b1858c2c41570b105582c21610aa85802a81540af854c2a615e0a905482ba1510a885702a01500ad853c2b415a0a7056429a1590a605602b01570a5855c27e1560ab05282aa1490a485502901480a9851c28e1520a305182a21450a285402881440a7850c29c14e0a0050429a14d0a6053028494b0a5850426614a09e8,
  0x17d0c286142f81840bd85ec30617a0c106082f21810bc06042ee1800c005fc2fe1760bf05f82ea1740be85f42e617c0b905c82f61710b885e82e01790bc85bc2f01780b705b02ee1770bb05d82da1750ba85b02d61740ba05a82e61690b485c82d01680b8859c2ce1700b305bc2de1650b705b82c81630b685b42d81620b605842d616b0b005a82be15f0b485782bc1680ae8,
  0x1a30d186703361a20d106683421990d006803341990cf867c33019e0cf067433a1970ce067032c1950cd866c33419a0c9864c3321990ca36603301970cb865032c1960c94645b2a1950c8065032818f0c9863831a1920c9064432218c0c5864032018a0c7862431218e0c4061c31a18d0c6063030c17f6c5862c30a18a0c506103121830c406203041870c0861c3001860c30,
  0x1c10dc06c83801b52dc06cc36e1bf0db86d937c1b60de86d43681bc0de06ec3661bb0dd06c83741b90d886e43701ae2d586b03609b70d806d835e1af0da86b835a1b40da06cc3581b30d906ac3641b10d506c434e1b00d486a435e1a80d406b834c1ad0d6868d3581a74d606ac34c5ab0d506903541a00d486843421a80cf869c34e1a00cf869834c19e0d286943481a40ce8,
  0x1d40e9877c3a61d20ef07743a21dd0ee07703a01cf0ed876c3b41ce0ed076439a1d90ec07303841d70e587303ac1ca0e58729baa1c78e187243a81c90e4074c3901c70e9074438c1d10e8074038a1c40e7873c39c1c30e707343841cd0e607043741cb0e007043941bd2e006ec37e1c90df86f83901be0dea71c38c1b94e306f038a1c50dc87103881c30dd870c3841ba0e10,
  0x1f20fe87f43f81fc0f887ec3f61f00fd07b83de1ee6fc87b43da1f80f607b03ee1eb0f587d83d31ea0f487d43d01f40fa079dbe61f30f307c83e41dd2f887c43e01f00ec87bc3c81e50f7078c3c81e36f687883c41ec0f087843d61de8f0077c3d41df0ef07a43b41e80f4079c3ba5e70ee17983cc1e50ec07343c81d70ec078c3ac1d70eb37883aa1d50f0874a39c1d40f00,
  0x21b109086c43421a1088864432210107886043020e10b883441a216106083042a20b10a085041421310988244242081090844422207108084040c205707883c40820e101880c41a2021010830402201105880041420a0ffc7f4c1220910407f4c101fe103881c40c2060fe281440a1fb0fd38103f21f910187e03f02020fb87dc4021f60fb08003eb1f40ff87fc3e61fe0ff0,
  0x23911c88d846a23811c08dc46e23591b08d846823511a88cc46823411908cc46623111908c845e23111888ba45823011808ac45e22a11488b845c22811688b444e22c116089845622511288a844822311488a4444228114089c442227110089844c21f112887844822410e888c44621c10d888844422110c8884430220110085c43e21610b087842a21d10e885043821c1098,
  0x25412b895c4a625612b09544aa25252909504a8251129894c4a4252128093cca2251128094049c24d127893c49c24e126493449a24b526092d49824b124892c49424a124092448e249124092048c247122191c48c246122091448a24312209084882431218904484240121090448223f12008f848023f11f88f047623e11f08f447a23a11e08f047223811d88ec47423a11b8,
  0x27313a89d44e827213a09cc4e627113909c04e427113889bc4dc27013809bc4de26e13709b84da26d13689b04d826c13589ac4d426b13509a44d426813489a44ce2681340998cce26713289984cc265132898c4c4264132098c4c626113009884c4261130897c4bc260130097c4be25d12e09784bc25d12e896c4b425c12e096c4b225b12d09684b025912b09644b025812a8,
  0x2931488a4c5202921490a4451e2911480a38d2028f1468a3c51c28e1460a30d1a28d1460a305142891458a2c51428a1440a1c5122891440a2050c2863438a1c50a2861430a1050a285141ba105082831408a0c5042821400a044fe2811400a004fc27f13ea9fc4fc27e13e89f04fa27d13d89f04f827a13d89ec4f027a13d09dc4f227913b09e04f027513b89dc4ec27413b0,
  0x2b11588abc5602af1580abc55e2ae1570ab855a2ad1568ab05562ac1560aa85562ab1550aa45542a91540aa45502a71540a9454e2a71520a9854c2a51528a8c5442a41520a8c5462a11500a885442a11508a7c53c2a01500a7c53e29d14e0a7853c29d14e8a6c53829c14d0a6c53229b14d0a6852e29914b0a6452a29814c0a5c52e29314a0a5852c29314a8a5452429414a0,
  0x2ce1678b3c59a2ce1670b3059a2cd1660b2c5982cb1658b285942ca1648b245922c81640b2058e2c71630b1c58c2c51630b145862c51620b105842c31618b045842c21600b045822bf1600b0057c2bf15f8af857a2be15f0af057a2bd15d0af05782b915d8aec5702ba15d0adc5722b915b0ae05702b535b8adc56c2b415b0ad456a2b315a0ac85682b31598ac45642b03590,
  0x16a8b585ac2d416a8b545a6ed416a0b4c5a62d21690b485a22d11680b445a02cf1680]

def s2 : List ℕ := [
  0x0,
  0x0,
  0x8b5000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1a24c8d00000000000000002fd4000000000000000000000000022d8000000000000000000000000000000000000000000,
  0x7650000000000000000000000000068a00000000000000001910bf0000000000000000000000000000000000000000,
  0x1d800000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x97800000000000004c825740000000000000000000000000132500000000000000000000000000,
  0x25f11e900000000008f08b946b5fda00000000000011f54faa3d400000000000000012f595e00000000000000000000000,
  0x504c9542280000000000001db4faa61d0000000000000996cbf62e800000000000011eb8d447c26500000000001fd09f0,
  0x5252668000000000000000109a3051420000000000000346d92076842400000000004201f40600d190000000000618,
  0x22e8000000000000000000000000014808b000000000000004c8000000000000000000000000000000000000000,
  0x13c8000000000000000000000000000004f34000000,
  0x282000000000024414f89f44dc40000000004f42835255912800000000000054b69fb3d500000000000000000000000000,
  0x1930ec900000000009f876945f645a00000000000006253eea7f4000000000000282b3eda0e00000000000004dce4a1528,
  0x1e4edd296800000000000037349aa2350000000000000502b275da80000000000000ecb8bc188140000000000024507d8,
  0x31a1dd07a000000000000008eddb0dc80c4000000000029413403b02390000000000230,
  0xca8000000000000000000000000000003200000000000000000000000000000000000000000000000000000000,
  0xa98540000000000000000014c00000002a6a0000000000000000a82d314000000,
  0x2af00000000002ba15f0a2c50c40000000005862d6569daea80000000000005896beb61d00000000000000000000000000,
  0x2300bf900000000000006953295a4a000000000000000000000000000000000002afb45db5a000000000000050ced31620,
  0xb1ec615a580000000000000bfb6500002c700000000001a40000,
  0x434c000000000000000000000000000010d10000000000000,
  0x0,
  0xaec000000000000000000000000000002bba00000000000000000000000000000,
  0x30400000000000000000000000000000000000000000000000000000000000000000000000,
  0x30c000000]

def m3 : List ℕ := [
  0x234e054ad9529cffaa4f71a732a578a94e7fd52818d39954c254a73feab40c69ccb0ffaa539ff58a07ff1a737fd529dffad903ff8d2a7fea951ffd6ca9ffb7553ff5b2bffedd57ffd6cb5ffb756bff6eadbfedf5affdbabcffb956bff6eb0bffff5affffedd,
  0x3fe6b1747982af5b2a4d1ff4f1a3fe711747982b55e2a4d1ff521a3fe3417479bac1612a4d1ff340d3fea934479baa9ff9a469ff549a646dd54ffcde34ffaa4df296eaa7fea91a7fd586f88b7553ff548d7feb237c51baa9ffaa477ff3a9be34dd54ffd5275,
  0x3fe6c31ffcd01a5b1a068dd5b2a7fe6827ffd4a55ffa7d1fff3918ffe680e2d8d03a6f2d953ff34157fea547ffcc627ff9a044b634101c8b654ffd1e68ff9a04eb6349023cb654ffd2268ff9a050b6379023cbb54ffd2e68ff9a05cb6549023cc154ffd3868,
  0x102681a375526fff96c35ff52883fe9f137fcd05bffa94bedd559bd52681a7fcba1aff9a041ff5289bfe9f277fcd05dff9a0bfff52995bab137aacd034ff98c35ff3409bfea5277fd3e4fff9a0c7ff34197fea50d3756c6f589a069ff3413bfea527ffd3e55,
  0x1baa93aaa4d05b3a8d04fff2d942429c2db75527a549a0ba751a0a3fe5b2b7fd3e5f93a70b6dd54a015268319d4682eff97cadff4f997fe9c2daa4d6633a9a068dd549a3fe652b7fd3e1affa7cb6a93898cf6681a3755269ff95835ff4f883fea52daa4c634,
  0x138681aa70ba27ffa991eb43a9a138681da70c627ffa3cb69c3a9a13868139d4d027ffa48b69c3a9a53c68139ecd027ffa60b69c3a9bd486813a04d027ffa60c0a94e1d5526813ffd306654a74eaa9340b7fe98272a5467572270b6a9340cffe5b27479385b,
  0x2429c27c7938554016c4e682d889c89c47aa4ea3bffa709d274e13e429c2a9a0b6278f2711ea93d0ed385b0d7fd384f93a70aa6e2d89e429c47aa5003b4e16c39ff4e154e85b13c9d388f549a0769c2d88bfe9c47aa4ea684e1a0689c2d89ffea047ab8ea68,
  0x23c9c13391384e6f2709edd4e15500732f2d8ea3b3409c45ff4e06a4e9c1048538268f2709ce44e13dbc9c2aa00e6645d9d4766816889ba9c47aa4ea34ffa7041274e09a429c27479384f72270aa803989d82751d9a066226f2711ea93a8d7fe9c1349d384e,
  0x1c89c0d37938206ea704cb63a9c500682d8d04e2293a70bf214e1963c9c0d39138206f2704cdd4e139006d2d8e84e225b1d468681386bfe9c2fc9d386590a70351e4e081c89c13379384e6ea709e803996c8027112d8ea353409c39ff4e1964e9c0d4853820,
  0xc63410c69385b6ea7066681a085ba9c2d9a0b6342d8d04ede4e16dba9c2f9a0b6352f8d04ede4e17dba9c329a0b63b328d04ee44e17dbc9c32b75381a5b1d4d0753416c68270d479385f72270cade4e069ba9c102d8ea6b3d1a0b63413872429c2fc793865,
  0xe25b0d46938398a2707f114e09e189c16c19383382270b6dd4e0d0b6340d469383f8a2704f114e0b6189c19c19385b6ea70725b1a06e349c13c51382d88a70670c4e16dba9c1f96c68218d2705b144e0ce229c2db7538272e8d0431a4e0ce289c2db75382d,
  0xb62e0d469386b8a270e3114e0d2189c1cc19383f822704edc4e0b5ac9c19b41385b6ea70d0682d86a349c38c51383488a70730c4e0fe0c9c13c11382d6e27066d64e16dba9c359acb61a8d27069144e0e6229c1fc313827832705b044e0cdb89c2db753871,
  0xac270d445386886270d7064e1c6089c1a37138396b2707ed04e09d30682f96c4e1a8a270d1114e1ae189c38c1938348227072dc4e0fdac9c13b41382d4c1a0ca5b1406a349c34451386b88a70e30c4e0d20c9c1cc11383f6e2704ed64e0b5a09c19a60d01a,
  0xb64e1734138683416c9cd64e1a1a09c359a0b64f6e270d0d64e1ada09c389a0b65582270d0dc4e1adac9c38b413834479a0b64e1386a0c9c34411386b6e270e2d64e0d1a09c1ca48d05b2809c350c4e1a20c9c35c1138716e27068d64e0e5a09c1fa60d05b,
  0x1a0b64e27104684e23c9c9c44a0196c04e315387561a70f4d05d271388334271244e65a70eac54e1e9869c40341809c4e224d09c4c139969c3d315388068270eac34e1a1385b2716c9c2765a7100d04e1e98a9c3427cb64e2d93850d04e201969c34294b64e,
  0x11e5b27341529c4e23cd09c47a09389a40271047a4e20ceac04e22596b14e3156c9c61ae9388f2e139a0ab4e27128684e23d0a9c4120138833d271127565ad938c55d27186c04e23cc44e682c5389c4d1a1388f45a7106804e224f4cb5d2718ac04e30d3875,
  0x1165b27a711e7a4e250eac04e269749c412d9388358a7112c355a718aa94e19c9c334596caa9c47a0138943d27134756027104ba4e20d6c9c44b15569c61ac538cb54a711e4e19a3d165b4e251009c4d1e938823ab0138835d27112cb55a718ab14e30d6c9c,
  0x1629c4a2ad389a54a71048f308cd164e0da08b64e5d2711eb64e251629c4d2ad388254a71068f338cd164e10a14b64e602711eba4e2516c9c4d2c5388255a7106a94e225266719a2cb64e4e23ceac04e251749c4d2d9388258a7106ab4e22586a94e264ce33,
  0x11e8a0d2a538654922834a94e069308a0d2a538204516c34a94e099529c2723cb61a4793834a94e13d1e5b0e2509c1a54a70aa8f2d889344e0d2a5388f4796c4e8227069569c47aa538944796c5a8527069629c47aad389454a71348f2d8cd164e0d2d9388f,
  0x1a8c34e369869c61a711ec34793986a047b0d1e5061a991ec347959868f2db151e5b65a3cb6d04796d8682273511e5b632089cda4796d988227369285b47a089cda4d16d1e8228369045b47a08ac8f4116d1e822fa3d046547a0834a94e16d1e840d2a5385f,
  0x1a08f42b7186826823d170461a09a08f2742186826823c9f0e61a09a08f2ac39868468240ab0461a3e1cc3453412c558430d1ed54b1561cc347b6d2c55873151ec34b1561ccb47b418655873411ed061a3e08d04e34186918434138d061a5e1cd04e341869c,
  0x222d050c45a0cc88b414f116823e28d047c69a08f88c1186dd6823e2b0461b89a08f8dc1186e86823e08d061ba1ac8f823418ce86e23e08d066411d08f823411f046825208d04d411a08283b41050d6820a1ad441435b48286a3d04d061a09a08f413598682,
  0x2471182375a0c594c4608dd6832e531183b75a4cb8f445a12988c35bad865c8e22d071b61972988b41d2d865ca628d088b6197298d34222dd65ca5bad088b75a11e6ea7222dd69c8dba9c88b75b3296ea7222dd4e445c49c88ba139116830e22d04e445a0c6,
  0xdd682a5bad057b75a0b56f3416ae4682d63cd05ac79bad08f375ad1e6eb723d046ec8a08dd94411bb288238a5104744a208d088c11bb046eb4223046f421bad088c11c90e6eb423d1182375a0c3]

def j3 : List ℕ := [
  0x1d00d007403201c00e006c03601800d006802e01600c806403001500c005c02e014009805802c0150090054028014008c04c026010009003c0240110088038020010006803c01e00c007002c01c00d006802d01800c005002c0160090050028010009004801c010008003201c00a00700300180080050018014008004001000c002003001000800080100080000000000000,
  0x3b01b80ec07403a01b00d407203901c00d007003701980dc06c03601920c406a03501a00bc06803301980c106403201700bc06203101800b406002f01780b005602e01700b405402d01600b005202801580ac05402701500a404c02901280a0050027013809004c023013008804a0250120090042023010008c03e022011008404201e010008003c81f00e807c03c01e00d8,
  0x5902901640b0058028815c0ae05002781580ac05502a81380a804e026814c09a05302901310a4051028812c0a0050025012409e04f027013809084d0242134098047026012c09604702501180940450248124090044024011c08e043023010808c0450208114088040022010c08603f02100f808404101e810408003c02000fc07603f01f00f807203d01e80e807803801e0,
  0x6f03b81dc0ec07003b01d40dc07503a01b40d807303601ac0e407203501c40d2068038019c0e006603781bc0dc06503701b40da06403601900c606b03181880d406a03081a40d206003401800be06702f019c0ba06603301940b006503201900b806302e018c0c405b02d01840b206103001800b005f02c017c0bc05e02b015c0ba05d02e01700aa05b02a81500b40540298,
  0x9504a8240128094047824c12608e049024811a08b0488244120090045023c11e089047023811008d0438234118071043021411608b04502281040890420224110088041a21c10208704301a010008503f821410807e04201f410608304102080f808103da20410005f03d01fc0f207f03f01e10fc07703e81f40f807c03b01ec0ea07b03d01d00e607903901e40f006f03c0,
  0xb305982bc1640ae05902c415a8b105602c01600af05782b115c0ab05702b41520ad05602b01500a705582ac14c0aa05502a414a0a905402a01480a3053829c1440a6053029414a0a1052029014109f051828c13e0a2051028414209e050027414009f04f827013c09e04d827413409d04e027013009b04b826c13409524d025813209904c026012809704b824812209604b0,
  0xca06883241920d0063832019e0cf06703381900c706683341980c6066032c1960c406203281860c306483041840c8064030418e0c7063030018c0c506282fc1880c405f02f81860bc05e83081840bc06083041800bb06002fc17e0ba05f02f81720b605e82f41720bc05e02ec1760b845d02e816c0b905a82e41680b805c02dc16e0b305b02c816c0b505882d41600b405a0,
  0xe607783941ca0ee07203901da0e307603b01be0eb07583881c20ea07503a41c00e907403a01ba0dd07383701b80e606d836c1ca0da06d03901b20d907183541c40e206c035c1c20e107003581c00d506f837c1bc0de06a03741ba0d306983701a40d206d83441a20da06803401b20cd06c033c1b00cc06b835c1ac0ce06b03341aa0d506a03501980d3069832c1960d20650,
  0x105086841020810c081842c21610208504281fe109080842420010808403f420e0fc07e04181f60fb08283e81f410407c83e42060f808104081ee10107b04041ea10008003fc1fe0f407f03f81e60fd04603c81e40fc07883c41f60f007803e81de0ef07c83b81dc0f807683dc1ee0ec07b03d81d60e907a83d41e80f407503cc1e60e907903c81d00e8078839c1ce0f00730,
  0x12809584ac24e12a09504a425212709404a024c924093848c24c126091048424a12504c8490240120091847c24412208f047424212108e048023611f08f846823c11e08c445da3a11d08b047022a11508d845023411a0898464232112088846023011708b844021e116087043822a10d0868450218113089842c22411208504242221110880440210107087841820c10e0828,
  0x1412a485242761480a0050028e13f09f851827c13e0a284f427a14409e04f02861430a105082761410a084e826a14009c84e427e13809c04f826e13709e84d826c13c09e04ec27613509d04e826813009c84cc26613809904c826e13109884d826c13509a84c025e13409a04b026612e09704c825a12d09884c426013009604ac25e12f09484b825412a09684b425812c0948,
  0x1670ae159c2a61660ad856c2ca15a0ad05902b21590b185602b01620ab855c2c21560ab05802aa1550af85502a815e0af05742ba1530a905702b814a0ad85442a215a0a805402b214f0a7856029c14e0ab853429a1560a605302aa14b0a585502a81530a985282921520a905082a21480a4054028e1470a7851828c14e0a2851429a1440a205302861430a5852c29414a0a10,
  0x17c0c286142f61840c205e83061790bc86082f01780c085dc2ee1800bb05d82fe1750bf05f82e817d0be85cc2f81720be05c42f617b0b805e82de16f0bc85b82dc1780b685b42ee16c0b605d82d616b0ba85a82e81740b485cc2e61680b9059c2e415d0b885c42cc1700b285942de1640b205b82c61630b685882c416c0b085842d61600b005a82be1690b485782b85680b40,
  0x1a30d186863401a20cf868434219e0ce868033819c0cf866c33c19e0cd066433a19d0cc067032e19b0cd865833419a0cac64c3321990c906603221910cb864032c1960c7863832a1950c6865032818c0c9864c3161920c506283221890c4864031018f0c7861c30c18e0c7061431a18d0c206303181830c5860830418a0c086043121800c006202fe1870c385f830c1860be8,
  0x1c10dd07043801b90e006fc3701bf0df06d4b661b40dba6f436e1bc0db06d83761b50dd06d03741b90d986e43701b20dc06bc36e1b10d886d83601b00da86b83681af4da06cc35c5b30d906b43641aa0d886ac3561b00d486bc35e1aa0d486b835c1a80d686b43581ac0d386983561a50d506a834c1a50d486a43481a80d4069c34e1a30d306983441a20d286943421a40d20,
  0x1df0ea077c3bc1d30ef07743a41dd0ee07703a21db0e807203b41cf0e8076439c1cf0e737603971c90e6875c39a1cc0eb07303961d50ea07283a81d30e4874c3a41c80e907443a21c70e807183801cf0e2871839c1c22e287043881cd0e2070c3981c30e1272c3941bf2e507243821c90e407003901c70e386fc38c1be0dc87143765be0dd06f43881bd0de270c3781c20dd8,
  0x1fd0fe87cc3f81fc0f907ec3e01f10f837e83de1ef0fc87b83dc1f80f687b43ee1eb8f607ac3ec1ea0fa87d43d21f40fa07cc3e61e88f907c83ba1f10f3079c3e01e50f30795bde1e40f207b83c61e30f687823c41e10f607843c01eb0ef07a83d41e90f4877d3d01df4f4079c3b61d20f307683b61e50ec87683b2de40ec07603c61d58e9875c3c41d70eb07843ac1d50f00,
  0x21410d884c42621a109086443221110c084043021710b883c41c21610b083442a215106085041620b10988284142121048844422208103884042020f107881940c20e1070815c1a20d1020830406203105880840420a100880441220010408203ff1fe103881c40c2060fe881440a1fc0fdb8103f41fa10187e43f22020fc07e04021f70fb88003ed1f50ff87fc3e85fe0ff0,
  0x23711c88e447023811b08d446e23711b08d846823331a88d446823411908c046623311908c846223111888b846023011688b045e22f11708b845622d11688a845222c11608ac45622811508a844e22611488a444a228112089c44e223111089844c221112888044022410f888c44621e10e888844421c110888443622010d087c43e21910f086043c21d10e885c42a21c10e0,
  0x25612b895c4aae5612b09544a625512a09504a4253128894c4a4252128094449ea51128094049e24e127893c49a24e127093049a24d1250930498249125892c49024a125091c4922491240918490245123891c48c244123091448a243122090848824312189044802421210904482240120090047e23f11f88f847c23e11e88f447623d11e08f047423b11c88ec47423a11c0,
  0x27513a89cc4e427413a09cc4e627113809c84e427113889bc4dc27013809bc4de26d13709b84d826d13589b44d826c13489ac4d026b13389a84d426913489944cc26813409944ce26713209984cc26513189944c4264132098c4c22631310980cc426112f89844c026012f0978cbe25f12f09784b825b12e89744b825c12d09644b625b12d09684b025832c89644ae25812c0,
  0x2931498a445242921480a445222901478a4052028e1478a3c51828e1470a2c51a28d1450a305182891458a2c51028a1450a1cd122891440a185102871438a1450c2841430a1450a2831420a08d082831418a045042811410a045022801400a004fe27f13f89f84fa27e13f09f04fa27d13e09ec4f827b13d09ec4f427913d09dc4f227913b09e04f027713b89d44e827613b0,
  0x2af1588ac45602b01570abc55e2ad1570ab055c2ad1568aa85582a91560aa05562ab1550aa854c2a71548aa454c2a81540a9454e2a71530a9054c2a31528a945482a21520a8c5422a31510a805442a11508a7c53e2a01500a7c53e29d14e0a7853c29d14e8a6c53429c14e0a6c53629914c8a6853429914c0a6453029714c0a5c52a29714b0a5852829514a8a4c5282941490,
  0x1640b2058e2c71638b1858a2c61630b1058a2c51618b105882c31618b095842c21608b045822c01600b0057eabe15f8afc57a2be15f0af457a2bc15e0af05762bb15d8ae85706ba15d0ae45722b715b0ae05702b715b8ad45682b615b0ad456a2b39593ad05682b11598acc5642b21580]

def s3 : List ℕ := [
  0x0,
  0x0,
  0x651000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x12548bd00000000000000001fd400000000000000000000000001948000000000000000000000000000000000000000000,
  0x49d00000000000000000000000000496000000000000000011707f0000000000000000000000000000000000000000,
  0x12600000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x898000000000000045e21640000000000000000000000000117d00000000000000000000000000,
  0x2270d6100000000005b065534355ca0000000000000d6d31696d4000000000000000113585a00000000000000000000000,
  0xac48c52aa800000000000012949fa37d00000000000008c2c4f59580000000000000d6368435a230000000000015c0628,
  0x8cd3fe80000000000000000aba5bd2b2000000000000024cd1804a02ac00000000002a813e0b709310000000000378,
  0x37a800000000000000000000000002320de000000000000007f8000000000000000000000000000000000000000,
  0x1258000000000000000000000000000004974000000,
  0x25400000000001bf138893c48040000000004982554ee56fe80000000000004ef671b26500000000000000000000000000,
  0x1a20ee90000000000ae877945163ca00000000000006fd49eabb4000000000000254b27d9560000000000000480ddc13b8,
  0x5640e50e680000000000000000000000000000000000057ab455de80000000000000eeb8a01be15e000000000023c0938,
  0x82a4ad15a0000000000000140c1c000020800000000000e400009505010000000000000,
  0x0,
  0x9e04e400000000000000001350000000278a00000000000000009cacd54000000,
  0x281000000000028c14809744b0400000000052a2b85595a32800000000000052d690b4ad00000000000000000000000000,
  0x251641000000000017000000000000000000000001615a7a85d4000000000000281b2edae200000000000004b0eb214b0,
  0xa6684b40000000000000001643000584299000000000000014f0,
  0x0,
  0x0,
  0xa340000000000000000000000000000028da00000000000000000000000000000,
  0x2ab00000005724000000000000000159daae8000000000000000000000000000000000000000000000000,
  0x572eb30000]

/-- Every state is right. -/
theorem ok0 : upto (chk m0 j0 (0, 0)) 360 = true := by decide +kernel
theorem ok1 : upto (chk m1 j1 (1, 0)) 637 = true := by decide +kernel
theorem ok2 : upto (chk m2 j2 (2, 0)) 727 = true := by decide +kernel
theorem ok3 : upto (chk m3 j3 (1, 1)) 713 = true := by decide +kernel
/-- Every start belongs to a state. -/
theorem in0 : stA m0 s0 360 (0, 0) = true := by decide +kernel
theorem in1 : stA m1 s1 637 (1, 0) = true := by decide +kernel
theorem in2 : stA m2 s2 727 (2, 0) = true := by decide +kernel
theorem in3 : stA m3 s3 713 (1, 1) = true := by decide +kernel

/-! ## The rule does not use the compass -/

theorem dirTo_iff {k : ZMod 6} {x y : Node} {d : ZMod 6} : dirTo ⟨k, false⟩ x y = some d ↔ y = x + dirVec (k + d) := by
  unfold dirTo
  constructor
  · intro h
    have := List.find?_some h
    exact of_decide_eq_true this
  · intro h
    cases hf : dirs.find? fun d => decide (y = x + dirVec ((⟨k, false⟩ : LocalOrientation).toGlobal d)) with
    | none => exact absurd (decide_eq_true h) (List.find?_eq_none.1 hf d (OneColourSmallStep.all_dirs d))
    | some e =>
      have h0 := List.find?_some hf
      have h' : y = x + dirVec (k + e) := of_decide_eq_true h0
      rw [add_left_cancel (OneColourSchedules.dir_inj _ _ (add_left_cancel (h'.symm.trans h)))]

section Free
variable {H : Node → Prop} [DecidablePred H]

theorem dgt_frame (f : Conf) (u x : Node) (k r : ZMod 6) :
    dgt r (rcell H f u ⟨k, false⟩ x) = dgt 0 (rcell H f u ⟨k + r, false⟩ x) := by
  unfold rcell pcell
  by_cases h1 : H x
  swap
  · rw [ite_eq_left h1, ite_eq_left h1]; rfl
  rw [ite_eq_right (not_not.2 h1), ite_eq_right (not_not.2 h1)]
  by_cases h2 : x = u
  · rw [ite_eq_left h2, ite_eq_left h2]; rfl
  rw [ite_eq_right h2, ite_eq_right h2]
  cases (full f).at x with
  | none => rfl
  | some j =>
    dsimp only
    cases ((full f).shape j).tail with
    | none => rfl
    | some y =>
      dsimp only
      split_ifs
      · cases h : dirTo ⟨k + r, false⟩ x y with
        | some t =>
          have : dirTo ⟨k, false⟩ x y = some (r + t) := by rw [dirTo_iff] at h ⊢; rw [h, add_assoc]
          rw [this]
          simp only [dgt, add_sub_cancel_left, sub_zero]
        | none =>
          have : dirTo ⟨k, false⟩ x y = none := by
            cases h' : dirTo ⟨k, false⟩ x y with
            | none => rfl
            | some t =>
              have h3 : dirTo ⟨k + r, false⟩ x y = some (t - r) := by
                rw [dirTo_iff] at h' ⊢; rw [h']; congr 2; abel
              rw [h] at h3; cases h3
          rw [this]; rfl
      · rfl

/-- The number of the view from `u` in the frame `s` of the plane. -/
def fnum (H : Node → Prop) [DecidablePred H] (f : Conf) (u : Node) (s : ZMod 6) : ℕ :=
  ball.foldl (fun n p => n * 16 + dgt 0 (rcell H f u ⟨s, false⟩ (u + R s (nd p)))) 0

theorem num_frame (f : Conf) (i : Fin 3) (k r : ZMod 6) :
    num (rview H f i ⟨k, false⟩) r = fnum H f ((full f).shape i).head (k + r) := by
  unfold num fnum
  congr 1
  funext n p
  congr 1
  show dgt r (rcell H f _ ⟨k, false⟩ (_ + dirVec (k + (r + p.1)) + dirVec (k + (r + p.2)))) = _
  rw [dgt_frame]
  unfold nd
  rw [R_add, R_dir, R_dir, ← add_assoc k, ← add_assoc k, add_assoc]

theorem tells_iff {F : ZMod 6 → ℕ} {a : ZMod 6} :
    tells F a = true ↔ ∃ (r : ZMod 6) (d : ℕ), fnd (F r) tab = some d ∧ a = r + (d : ZMod 6) := by
  unfold tells
  rw [List.any_eq_true]
  constructor
  · rintro ⟨r, -, h⟩
    cases hf : fnd (F r) tab with
    | none => rw [hf] at h; cases h
    | some d => rw [hf] at h; exact ⟨r, d, hf, of_decide_eq_true h⟩
  · rintro ⟨r, d, h, e⟩
    exact ⟨r, OneColourSmallStep.all_dirs r, by rw [h]; exact decide_eq_true e⟩

theorem tells_shift {F F' : ZMod 6 → ℕ} {k : ZMod 6} (h : ∀ r, F r = F' (k + r)) (a : ZMod 6) :
    tells F a = tells F' (k + a) := by
  rw [Bool.eq_iff_iff, tells_iff, tells_iff]
  constructor
  · rintro ⟨r, d, h1, rfl⟩
    exact ⟨k + r, d, by rw [← h]; exact h1, by rw [add_assoc]⟩
  · rintro ⟨r, d, h1, h2⟩
    refine ⟨r - k, d, by rw [h, add_sub_cancel]; exact h1, ?_⟩
    rw [eq_sub_of_add_eq' h2]; abel

theorem rdec_eq (K : Fin 3 → ZMod 6) (f : Conf) (i : Fin 3) (S : Silbot.Shape) : rdec rule K H f i S =
    if S.tail = none then (match only (tells (fnum H f ((full f).shape i).head)) with
      | none => .stay
      | some a => clip H (.toward (S.head + dirVec a))) else .stay := by
  unfold rdec
  rw [← only_shift fun a => tells_shift (fun r => num_frame (H := H) f i (K i) r) a]
  unfold rule
  cases only (tells (num (rview H f i ⟨K i, false⟩))) <;> rfl

end Free

theorem rule_free : Free rule := fun H _ f i S K K' => by rw [rdec_eq, rdec_eq]

/-! ## The checker reads what the particles read -/

theorem has_hex (x : Node) : hexagon.Has x ↔ Hex 2 x := Iff.rfl

theorem hex_R {n : ℤ} {g : ZMod 6} {x : Node} : Hex n (R g x) ↔ Hex n x :=
  ⟨fun h => by have := R_hex h (-g); rwa [R_mul, neg_add_cancel, R_zero] at this, fun h => R_hex h g⟩

theorem box_two : ∀ a ∈ Finset.Icc (-2 : ℤ) 2, ∀ b ∈ Finset.Icc (-2 : ℤ) 2, Hex 2 ((a, b) : Node) → ((a, b) : Node) ≠ 0 →
    ∃ d e : ZMod 6, ((a, b) : Node) = dirVec d + dirVec e := by decide +kernel

theorem box_one : ∀ a ∈ Finset.Icc (-1 : ℤ) 1, ∀ b ∈ Finset.Icc (-1 : ℤ) 1, Hex 1 ((a, b) : Node) → ((a, b) : Node) ≠ 0 →
    ∃ d : ZMod 6, ((a, b) : Node) = dirVec d := by decide +kernel

theorem two_dirs {z : Node} (h : Hex 2 z) (h0 : z ≠ 0) : ∃ d e : ZMod 6, z = dirVec d + dirVec e :=
  box_two z.1 (Finset.mem_Icc.2 h.1) z.2 (Finset.mem_Icc.2 h.2.1) h h0

theorem one_dir {z : Node} (h : Hex 1 z) (h0 : z ≠ 0) : ∃ d : ZMod 6, z = dirVec d :=
  box_one z.1 (Finset.mem_Icc.2 h.1) z.2 (Finset.mem_Icc.2 h.2.1) h h0

theorem near_iff {u x : Node} : (x = u ∨ InN2 u x) ↔ Hex 2 (x - u) := by
  constructor
  · rintro (rfl | h)
    · rw [sub_self]; decide
    · exact OneColourBent.hex_of_inN2 h
  · intro h
    by_cases h0 : x = u
    · exact Or.inl h0
    obtain ⟨d, e, hd⟩ := two_dirs h (sub_ne_zero.2 h0)
    exact Or.inr ⟨h0, d, Or.inr ⟨e, by rw [add_assoc, ← hd, add_sub_cancel]⟩⟩

theorem R_stp (g : ZMod 6) (u : Node) {d : ℕ} (hd : d < 6) : R g (stp u d) = R g u + dirVec (g + (d : ZMod 6)) := by
  rw [stp_eq u d hd, R_add, R_dir]

/-- The shape of a particle of the checker, in the plane turned by `g`. -/
def shp (g : ZMod 6) : Pa → Option Silbot.Shape
  | .dead => none
  | .at u s => some ⟨R g u, match Nat.ble 7 s with
    | true => some (R g (stp u (s - 7)))
    | false => none⟩

/-- The places of the checker. -/
def tf (t : Tr) : Fin 3 → Pa := ![t.1, t.2.1, t.2.2]

/-- The particles are on different nodes of the area, not on `b`. -/
structure Okay (b : Node) (a : Fin 3 → Pa) : Prop where
  pl : ∀ m u s, a m = .at u s → s ≤ 12 ∧ Hex 2 u ∧ u ≠ b
  dj : ∀ m m' u s s', a m = .at u s → a m' = .at u s' → m = m'

theorem ff {p q : Node} (h : eqn p q = false) : p ≠ q := fun e => by rw [eqn_iff.2 e] at h; cases h
theorem fh {n : ℤ} {p : Node} (h : hx n p = false) : ¬ Hex n p := fun e => by rw [hx_iff.2 e] at h; cases h

theorem three (m m' : Fin 3) : m' = m ∨ m' = m + 1 ∨ m' = m + 2 := by revert m m'; decide

section Cells
variable {b : Node} {a : Fin 3 → Pa} {g : ZMod 6} {σ : Fin 3 → Fin 3} {f : Conf}
  (ha : Okay b a) (hσ : σ ∈ perms) (hf : ∀ i, f i = shp g (a (σ i)))
include ha hσ hf

theorem f_inj : Inj f := fun x y S T hx hy e => by
  rw [hf] at hx hy
  cases h1 : a (σ x) with
  | dead => rw [h1] at hx; cases hx
  | «at» u s =>
    cases h2 : a (σ y) with
    | dead => rw [h2] at hy; cases hy
    | «at» v s' =>
      rw [h1] at hx; rw [h2] at hy
      cases hx; cases hy
      have : u = v := (R_inj g).1 e
      subst this
      exact perm_inj σ hσ x y (ha.dj _ _ _ _ _ h1 h2)

omit ha hσ hf in
theorem shape_f {f : Conf} {i : Fin 3} {S : Silbot.Shape} (h : f i = some S) : (full f).shape i = S := by simp [full, h]

theorem fellow {u y : Node} {s r : ℕ} {m : Fin 3} (hr : r < 6) (h : a m = .at y s) (hy : y ≠ u) :
    dgt 0 (rcell hexagon.Has f (R g u) ⟨g + (r : ZMod 6), false⟩ (R g y)) = tD r (dg1 u y s) := by
  obtain ⟨j, rfl⟩ := perm_surj σ hσ m
  obtain ⟨h12, h2, -⟩ := ha.pl _ _ _ h
  have hj := hf j
  rw [h] at hj
  have hat : (full f).at (R g y) = some j := at_some (f_inj ha hσ hf) hj
  unfold rcell pcell
  rw [ite_eq_right (not_not.2 ((has_hex _).2 (hex_R.2 h2))), ite_eq_right fun e => hy ((R_inj g).1 e), hat]
  dsimp only
  rw [shape_f hj]
  dsimp only
  unfold dg1
  cases h7 : Nat.ble 7 s with
  | false => rfl
  | true =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_ble_eq_true h7)
    have hd : d < 6 := by omega
    rw [Nat.add_sub_cancel_left]
    dsimp only
    have hn : (R g (stp y d) = R g u ∨ InN2 (R g u) (R g (stp y d))) ↔ Hex 2 (stp y d - u) := by
      rw [near_iff, ← R_sub, hex_R]
    cases h3 : hx 2 (sb (stp y d) u) with
    | false => rw [ite_eq_right fun e => fh h3 (hn.1 e)]; rfl
    | true =>
      rw [ite_eq_left (hn.2 (hx_iff.1 h3))]
      have : dirTo ⟨g + (r : ZMod 6), false⟩ (R g y) (R g (stp y d)) = some ((d : ZMod 6) - (r : ZMod 6)) := by
        rw [dirTo_iff, R_stp g y hd]; congr 2; abel
      rw [this]
      have key : ∀ d < 6, ∀ r < 6, 3 + (((d : ℕ) : ZMod 6) - ((r : ℕ) : ZMod 6) - 0).val = tD r (7 + d - 4) := by
        decide +kernel
      exact key d hd r hr

theorem cell_eq {u y : Node} {s r : ℕ} {m : Fin 3} (hr : r < 6) (h : a m = .at u s) (hy : y ≠ u) :
    dgt 0 (rcell hexagon.Has f (R g u) ⟨g + (r : ZMod 6), false⟩ (R g y)) = tD r (raw u (a (m + 1)) (a (m + 2)) y) := by
  unfold raw
  cases h2 : hx 2 y with
  | false =>
    unfold rcell
    rw [ite_eq_left fun e => fh h2 (hex_R.1 ((has_hex _).1 e))]; rfl
  | true =>
    have he : ∀ {q : Pa} {s : ℕ}, here y q = some s → q = .at y s := fun {q s} h => by
      cases q with
      | dead => cases h
      | «at» v s' =>
        unfold here at h
        dsimp only at h
        cases h3 : eqn v y with
        | false => rw [h3] at h; cases h
        | true => rw [h3] at h; cases h; rw [eqn_iff.1 h3]
    have hn : ∀ {s : ℕ}, here y (.at y s) = some s := fun {s} => by
      unfold here; dsimp only; rw [eqn_iff.2 rfl]
    dsimp only
    cases h3 : here y (a (m + 1)) with
    | some s' => exact fellow ha hσ hf hr (he h3) hy
    | none =>
      dsimp only
      cases h4 : here y (a (m + 2)) with
      | some s' => exact fellow ha hσ hf hr (he h4) hy
      | none =>
        have hat : (full f).at (R g y) = none := at_none fun j S hj e => by
          rw [hf] at hj
          cases h5 : a (σ j) with
          | dead => rw [h5] at hj; cases hj
          | «at» v s' =>
            rw [h5] at hj; cases hj
            obtain rfl : v = y := (R_inj g).1 e
            rcases three m (σ j) with h6 | h6 | h6 <;> rw [h6] at h5
            · rw [h] at h5; cases h5; exact hy rfl
            · rw [h5, hn] at h3; cases h3
            · rw [h5, hn] at h4; cases h4
        unfold rcell pcell
        rw [ite_eq_right (not_not.2 ((has_hex _).2 (hex_R.2 (hx_iff.1 h2)))), ite_eq_right fun e => hy ((R_inj g).1 e), hat]
        rfl

omit hσ hf in
theorem raw_lt (u y : Node) (m : Fin 3) : raw u (a (m + 1)) (a (m + 2)) y < 16 := by
  have hd : ∀ s ≤ 12, dg1 u y s < 16 := fun s hs => by
    unfold dg1
    split
    · omega
    · split <;> omega
  have hh : ∀ m s, here y (a m) = some s → s ≤ 12 := fun m s h => by
    cases h1 : a m with
    | dead => rw [h1] at h; cases h
    | «at» v s' =>
      rw [h1] at h
      unfold here at h
      dsimp only at h
      split at h
      · cases h; exact (ha.pl _ _ _ h1).1
      · cases h
  unfold raw
  split
  · omega
  · split
    · rename_i s h; exact hd s (hh _ s h)
    · split
      · rename_i s h; exact hd s (hh _ s h)
      · omega

omit ha hσ hf in
theorem pck_get (F : Node → ℕ) (hF : ∀ x, F x < 16) : ∀ (l : List Node) (j : ℕ), j < l.length →
    pck F l / 16 ^ j % 16 = F (l.getD j 0)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | p :: l, 0, _ => by
    rw [pck, fzn_eq, fzn_eq, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hF p)]; rfl
  | p :: l, j + 1, h => by
    rw [pck, fzn_eq, fzn_eq, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by norm_num),
      Nat.div_eq_of_lt (hF p), zero_add, pck_get F hF l j (Nat.lt_of_succ_lt_succ h)]; rfl

/-- The packed digits that the particle at `u` reads. -/
abbrev Gp (u : Node) (q r : Pa) : ℕ := pck (fun p => raw u q r (ad u p)) pos

theorem nn_eq {u : Node} {s r : ℕ} {m : Fin 3} (hr : r < 6) (h : a m = .at u s) :
    fnum hexagon.Has f (R g u) (g + (r : ZMod 6)) = nn (Gp u (a (m + 1)) (a (m + 2))) r := by
  have e1 : ∀ F : ℕ → ZMod 6 × ZMod 6 → ℕ, ball.foldl F 0 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17].foldl (fun n j => F n (ball.getD j (0, 0))) 0 :=
    fun _ => rfl
  have key : ∀ r < 6, ∀ j < 18, 6 * (j / 6) + (j % 6 + r) % 6 < 18 ∧
      R ((r : ℕ) : ZMod 6) (nd (ball.getD j (0, 0))) = pos.getD (6 * (j / 6) + (j % 6 + r) % 6) 0 ∧
      pos.getD (6 * (j / 6) + (j % 6 + r) % 6) 0 ≠ 0 := by decide +kernel
  unfold fnum nn
  rw [e1]
  refine List.foldl_ext _ _ _ fun n j hj => ?_
  have hj' : j < 18 := by
    have : ∀ j ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], j < 18 := by decide
    exact this j hj
  obtain ⟨k1, k2, k3⟩ := key r hr j hj'
  rw [pck_get _ (fun x => raw_lt ha u _ m) _ _ k1]
  generalize pos.getD (6 * (j / 6) + (j % 6 + r) % 6) 0 = z at *
  have e2 : R g u + R (g + (r : ZMod 6)) (nd (ball.getD j (0, 0))) = R g (ad u z) := by
    rw [← R_mul, k2, ← R_add]; rfl
  rw [e2, cell_eq ha hσ hf hr (y := ad u z) h fun e => k3 (add_eq_left.1 (show u + z = u from e))]

omit ha hσ hf in
theorem cnd_mem {G x : ℕ} : ∀ {l : List ℕ}, x ∈ cnd G l ↔ ∃ r ∈ l, ∃ d, fnd (nn G r) tab = some d ∧ x = (r + d) % 6
  | [] => by simp [cnd]
  | r :: l => by
    rw [cnd, fzn_eq]
    cases h : fnd (nn G r) tab with
    | none => simp [cnd_mem (l := l), h]
    | some d => simp [cnd_mem (l := l), h]

theorem tells_mem {u : Node} {s : ℕ} {m : Fin 3} (h : a m = .at u s) (c : ZMod 6) :
    tells (fnum hexagon.Has f (R g u)) c = true ↔
      ∃ x ∈ cnd (Gp u (a (m + 1)) (a (m + 2))) [0, 1, 2, 3, 4, 5], c = g + (x : ZMod 6) := by
  have cast : ∀ r d : ℕ, (((r + d) % 6 : ℕ) : ZMod 6) = r + d := fun r d => by rw [ZMod.natCast_mod, Nat.cast_add]
  have m6 : ∀ r, r ∈ [0, 1, 2, 3, 4, 5] ↔ r < 6 := fun r => by simp; omega
  rw [tells_iff]
  constructor
  · rintro ⟨t, d, h1, rfl⟩
    have hv : (((t - g).val : ℕ) : ZMod 6) = t - g := ZMod.natCast_zmod_val _
    have hl : (t - g).val < 6 := ZMod.val_lt _
    refine ⟨((t - g).val + d) % 6, cnd_mem.2 ⟨(t - g).val, (m6 _).2 hl, d, ?_, rfl⟩, ?_⟩
    · rw [← nn_eq ha hσ hf hl h, hv, add_sub_cancel]; exact h1
    · rw [cast, hv]; abel
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨r, hr, d, h1, rfl⟩ := cnd_mem.1 hx
    exact ⟨g + r, d, by rw [nn_eq ha hσ hf ((m6 _).1 hr) h]; exact h1, by rw [cast, add_assoc]⟩

theorem adec_sound {u : Node} {s : ℕ} {m : Fin 3} (h : a m = .at u s) {o : Option ℕ}
    (hd : adec u (a (m + 1)) (a (m + 2)) = some o) :
    only (tells (fnum hexagon.Has f (R g u))) = o.map (fun d : ℕ => g + (d : ZMod 6)) ∧ ∀ d, o = some d → d < 6 := by
  have key := tells_mem ha hσ hf h
  have hG : pck (fun p => fzp (ad u p) fun x => raw u (a (m + 1)) (a (m + 2)) x) pos = Gp u (a (m + 1)) (a (m + 2)) := by
    simp only [fzp_eq]
  unfold adec at hd
  rw [hG, fzn_eq] at hd
  split at hd
  · rename_i hc
    cases hd
    refine ⟨?_, fun d hd => by cases hd⟩
    cases ho : only (tells (fnum hexagon.Has f (R g u))) with
    | none => rfl
    | some c =>
      obtain ⟨x, hx, -⟩ := (key c).1 (only_some.1 ho).1
      rw [hc] at hx; cases hx
  · rename_i x hc
    cases hd
    refine ⟨only_some.2 ⟨(key _).2 ⟨x, by rw [hc]; exact List.mem_singleton.2 rfl, rfl⟩, fun c hb => ?_⟩, fun d hd => ?_⟩
    · obtain ⟨y, hy, e⟩ := (key c).1 hb
      rw [hc] at hy
      rw [e, List.mem_singleton.1 hy]
    · cases hd
      have : x ∈ cnd (Gp u (a (m + 1)) (a (m + 2))) [0, 1, 2, 3, 4, 5] := by rw [hc]; exact List.mem_singleton.2 rfl
      obtain ⟨r, -, d, -, rfl⟩ := cnd_mem.1 this
      exact Nat.mod_lt _ (by norm_num)
  · cases hd

end Cells

/-! ## The events of a run -/

/-- The living particles: particle `i` has the place `σ i` of the checker, and the plane is turned by `g`. -/
def cf (g : ZMod 6) (σ : Fin 3 → Fin 3) (a : Fin 3 → Pa) : Conf := fun i => shp g (a (σ i))

/-- The decision that belongs to the place. -/
def PD (g : ZMod 6) (u : Node) (s : ℕ) (o : Option Silbot.Decision) : Prop :=
  if 1 ≤ s ∧ s ≤ 6 then o = some (.toward (R g (stp u (s - 1)))) else o = none ∨ o = some .stay

/-- The decisions that are not executed yet. -/
def pn (s : State 1) (i : Fin 3) : Option Silbot.Decision := (s.pending i).map (·.2)

/-- The state of the run belongs to the places `a`. -/
structure Lk (g : ZMod 6) (σ : Fin 3 → Fin 3) (a : Fin 3 → Pa) (s : State 1) : Prop where
  rel : Rel s (cf g σ a) (pn s)
  pd : ∀ i u q, a (σ i) = .at u q → PD g u q (pn s i)

theorem cf_ne {g : ZMod 6} {σ : Fin 3 → Fin 3} {a : Fin 3 → Pa} {i : Fin 3} {u : Node} {q : ℕ} (h : a (σ i) = .at u q) :
    cf g σ a i ≠ none := by unfold cf; rw [h]; exact Option.some_ne_none _

theorem Lk.mk' {g : ZMod 6} {σ : Fin 3 → Fin 3} {a : Fin 3 → Pa} {s : State 1} {p : Fin 3 → Option Silbot.Decision}
    (h : Rel s (cf g σ a) p) (hp : ∀ i u q, a (σ i) = .at u q → PD g u q (p i)) : Lk g σ a s :=
  ⟨⟨h.1, h.2.1, fun _ _ => rfl⟩, fun i u q hi => by
    have : pn s i = p i := h.2.2 i (cf_ne hi)
    rw [this]; exact hp i u q hi⟩

theorem cf_update {g : ZMod 6} {σ : Fin 3 → Fin 3} (hσ : σ ∈ perms) (a : Fin 3 → Pa) (i : Fin 3) (q : Pa) :
    cf g σ (Function.update a (σ i) q) = Function.update (cf g σ a) i (shp g q) := by
  funext j
  unfold cf
  by_cases h : j = i
  · subst h; rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne fun e => h (perm_inj σ hσ _ _ e)]

/-- The other two particles. -/
theorem others {σ : Fin 3 → Fin 3} (hσ : σ ∈ perms) (i : Fin 3) (P : Pa → Prop) (a : Fin 3 → Pa) :
    (∃ j, j ≠ i ∧ P (a (σ j))) ↔ (P (a (σ i + 1)) ∨ P (a (σ i + 2))) := by
  constructor
  · rintro ⟨j, hj, h⟩
    rcases three (σ i) (σ j) with e | e | e
    · exact absurd (perm_inj σ hσ _ _ e) hj
    · exact Or.inl (e ▸ h)
    · exact Or.inr (e ▸ h)
  · have n1 : ∀ m : Fin 3, m + 1 ≠ m ∧ m + 2 ≠ m := by decide
    rintro (h | h)
    · obtain ⟨j, hj⟩ := perm_surj σ hσ (σ i + 1)
      exact ⟨j, by rintro rfl; exact (n1 _).1 hj.symm, by rw [hj]; exact h⟩
    · obtain ⟨j, hj⟩ := perm_surj σ hσ (σ i + 2)
      exact ⟨j, by rintro rfl; exact (n1 _).2 hj.symm, by rw [hj]; exact h⟩

theorem ocP_iff {w : Node} {p : Pa} : ocP w p = true ↔ ∃ s, p = .at w s := by
  cases p with
  | dead => simp [ocP]
  | «at» v s =>
    unfold ocP
    rw [eqn_iff]
    constructor
    · rintro rfl; exact ⟨s, rfl⟩
    · rintro ⟨s', h⟩; cases h; rfl

theorem edP_iff {g : ZMod 6} {u w : Node} {p : Pa} : edP u w p = true ↔
    (shp g p = some ⟨R g u, some (R g w)⟩ ∨ shp g p = some ⟨R g w, some (R g u)⟩) := by
  cases p with
  | dead => simp [edP, shp]
  | «at» v s =>
    unfold edP shp
    dsimp only
    cases h : Nat.ble 7 s with
    | false => simp
    | true =>
      simp only [Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, eqn_iff, Option.some.injEq, Matter.Amp.mk.injEq, R_inj]

theorem ble_f {q : ℕ} (h : q ≤ 6) : Nat.ble 7 q = false := by
  rw [← Bool.not_eq_true]; exact fun h' => by have := Nat.le_of_ble_eq_true h'; omega

theorem if_sh {S T : Silbot.Shape} {x : Node} (e : S = T) :
    (if S.head = x then none else some S) = if T.head = x then none else some T := by rw [e]

theorem push_eq {b : Node} {f : Conf} {i : Fin 3} {S T : Silbot.Shape} {d : Silbot.Decision} (h : f i = some S) (e : mv f S d = T) :
    push b f i d = Function.update f i (if T.head = b then none else some T) := by
  subst e; unfold push; rw [h]

section Events
variable {b : Node} {a : Fin 3 → Pa} {g : ZMod 6} {σ : Fin 3 → Fin 3} {w : World} {K : Fin 3 → ZMod 6} {s : State 1}

theorem occ_iff (hσ : σ ∈ perms) {i : Fin 3} {u x : Node} {q : ℕ} (hi : a (σ i) = .at u q) (hx : x ≠ u) :
    Occ (cf g σ a) (R g x) ↔ (ocP x (a (σ i + 1)) || ocP x (a (σ i + 2))) = true := by
  rw [Bool.or_eq_true, ← others hσ i (fun p => ocP x p = true) a]
  have hh : ∀ j, ((cf g σ a j).map (·.head) = some (R g x)) ↔ ocP x (a (σ j)) = true := fun j => by
    unfold cf
    rw [ocP_iff]
    cases a (σ j) with
    | dead => simp [shp]
    | «at» v s => simp [shp, R_inj]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_, (hh j).1 hj⟩
    rintro rfl
    obtain ⟨s, hs⟩ := ocP_iff.1 ((hh j).1 hj)
    rw [hi] at hs; cases hs; exact hx rfl
  · rintro ⟨j, -, hj⟩; exact ⟨j, (hh j).2 hj⟩

theorem edg_iff (hσ : σ ∈ perms) {i : Fin 3} {u x : Node} {q : ℕ} (hi : a (σ i) = .at u q) (hq : q ≤ 6) :
    Edg (cf g σ a) (R g u) (R g x) ↔ (edP u x (a (σ i + 1)) || edP u x (a (σ i + 2))) = true := by
  rw [Bool.or_eq_true, ← others hσ i (fun p => edP u x p = true) a]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_, (edP_iff (g := g)).2 hj⟩
    rintro rfl
    have : edP u x (a (σ j)) = true := (edP_iff (g := g)).2 hj
    rw [hi] at this
    unfold edP at this
    dsimp only at this
    rw [ble_f hq] at this
    cases this
  · rintro ⟨j, -, hj⟩; exact ⟨j, (edP_iff (g := g)).1 hj⟩

theorem shp_low {u : Node} {q : ℕ} (h : q ≤ 6) : shp g (.at u q) = some ⟨R g u, none⟩ := by
  unfold shp; dsimp only; rw [ble_f h]

theorem shp_high {u : Node} {d : ℕ} : shp g (.at u (7 + d)) = some ⟨R g u, some (R g (stp u d))⟩ := by
  unfold shp
  dsimp only
  rw [show Nat.ble 7 (7 + d) = true from Nat.ble_eq_true_of_le (by omega), Nat.add_sub_cancel_left]

/-- A contracted particle without a decision looks. -/
theorem Lk.look (h : Lk g σ a s) (ha : Okay b a) (hσ : σ ∈ perms) (hA : w.area = hexagon) {i : Fin 3} {u : Node}
    (hi : a (σ i) = .at u 0) (hp : pn s i = none) {q : Pa} (hq : evp b (a (σ i)) (a (σ i + 1)) (a (σ i + 2)) = some q) :
    Lk g σ (Function.update a (σ i) q) (s.step (alg rule out) w (ori K) (.look i)) := by
  have hr := (st_look (rule := rule) (out := out) (w := w) (K := K) h.rel i fun _ => hp).2
  have hf : cf g σ a i = some ⟨R g u, none⟩ := by unfold cf; rw [hi]; exact shp_low (by omega)
  have hw : wf rule w.area K (cf g σ a) i = match only (tells (fnum hexagon.Has (cf g σ a) (R g u))) with
      | none => .stay
      | some c => clip hexagon.Has (.toward (R g u + dirVec c)) := by
    rw [wf_region (H := hexagon.Has) hf (fun x _ => by rw [hA]), rdec_eq, ite_eq_left rfl, shape_f hf]
  rw [hw] at hr
  rw [hi] at hq
  unfold evp at hq
  dsimp only at hq
  have rest : ∀ d, Rel (s.step (alg rule out) w (ori K) (.look i)) (cf g σ a) (Function.update (pn s) i (some d)) →
      ∀ q', q' ≤ 6 → PD g u q' (some d) →
      Lk g σ (Function.update a (σ i) (.at u q')) (s.step (alg rule out) w (ori K) (.look i)) := fun d hr q' hq' hd => by
    refine Lk.mk' (p := Function.update (pn s) i (some d)) ?_ fun j v t hj => ?_
    · rw [cf_update hσ, shp_low hq', ← hf, Function.update_eq_self]; exact hr
    · by_cases hji : j = i
      · subst hji; rw [Function.update_self] at hj ⊢; cases hj; exact hd
      · rw [Function.update_of_ne hji]
        rw [Function.update_of_ne fun e => hji (perm_inj σ hσ _ _ e)] at hj
        exact h.pd j v t hj
  cases hd : adec u (a (σ i + 1)) (a (σ i + 2)) with
  | none => rw [hd] at hq; cases hq
  | some o =>
    obtain ⟨h1, h2⟩ := adec_sound ha hσ (fun _ => rfl) hi hd
    change only (tells (fnum hexagon.Has (cf g σ a) (R g u))) = _ at h1
    rw [h1] at hr
    rw [hd] at hq
    cases o with
    | none => cases hq; exact rest _ hr 0 (by omega) (Or.inr rfl)
    | some d =>
      have hd6 := h2 d rfl
      dsimp only [Option.map_some] at hr hq
      rw [← R_stp g u hd6] at hr
      have hH : hexagon.Has (R g (stp u d)) ↔ Hex 2 (stp u d) := (has_hex _).trans hex_R
      unfold clip at hr
      dsimp only at hr
      cases hx1 : hx 2 (stp u d) with
      | true =>
        rw [hx1] at hq; cases hq
        rw [ite_eq_left (hH.2 (hx_iff.1 hx1))] at hr
        refine rest _ hr (d + 1) (by omega) ?_
        unfold PD
        rw [ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel]
      | false =>
        rw [hx1] at hq; cases hq
        rw [ite_eq_right fun e => fh hx1 (hH.1 e)] at hr
        exact rest _ hr 0 (by omega) (Or.inr rfl)

/-- A particle executes a decision to expand, or contracts. -/
theorem Lk.move (h : Lk g σ a s) (ha : Okay b a) (hσ : σ ∈ perms) (hb : w.hole = R g b) {i : Fin 3} {u : Node} {t : ℕ}
    (hi : a (σ i) = .at u (t + 1)) (hp : pn s i ≠ none) {q : Pa}
    (hq : evp b (a (σ i)) (a (σ i + 1)) (a (σ i + 2)) = some q) :
    Lk g σ (Function.update a (σ i) q) (s.step (alg rule out) w (ori K) (.move i)) := by
  obtain ⟨h12, hu, hub⟩ := ha.pl _ _ _ hi
  have hpd := h.pd i _ _ hi
  have fin : ∀ d, pn s i = some d → (∀ v t, q = .at v t → ¬ (1 ≤ t ∧ t ≤ 6)) →
      push w.hole (cf g σ a) i d = Function.update (cf g σ a) i (shp g q) →
      Lk g σ (Function.update a (σ i) q) (s.step (alg rule out) w (ori K) (.move i)) := fun d hd hv hpu => by
    have hr := (st_move (rule := rule) (out := out) (w := w) (K := K) h.rel i fun _ => hd).2
    rw [hpu, ← cf_update hσ] at hr
    refine Lk.mk' hr fun j v t hj => ?_
    by_cases hji : j = i
    · subst hji; rw [Function.update_self] at hj ⊢
      unfold PD; rw [ite_eq_right (hv v t hj)]; exact Or.inl rfl
    · rw [Function.update_of_ne hji]
      rw [Function.update_of_ne fun e => hji (perm_inj σ hσ _ _ e)] at hj
      exact h.pd j v t hj
  have hne : R g u ≠ w.hole := by rw [hb]; exact fun e => hub ((R_inj g).1 e)
  rw [hi] at hq
  unfold evp at hq
  dsimp only at hq
  cases h6 : Nat.ble 6 t with
  | false =>
    have ht : t < 6 := by
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h6; cases h6
    rw [h6] at hq
    unfold PD at hpd
    rw [ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel] at hpd
    have hf : cf g σ a i = some ⟨R g u, none⟩ := by unfold cf; rw [hi]; exact shp_low (by omega)
    have he := edg_iff (g := g) hσ (x := stp u t) hi (by omega)
    refine fin _ hpd ?_ ?_
    · intro v t' e
      cases h7 : edP u (stp u t) (a (σ i + 1)) || edP u (stp u t) (a (σ i + 2)) <;> rw [h7] at hq <;> cases hq <;> cases e <;> omega
    · cases h7 : edP u (stp u t) (a (σ i + 1)) || edP u (stp u t) (a (σ i + 2)) with
      | true =>
        rw [h7] at hq; cases hq
        rw [push_eq hf (T := ⟨R g u, none⟩) (by unfold mv; exact ite_eq_right fun e => e.2 (he.2 h7)), ite_eq_right hne, shp_low (by omega)]
      | false =>
        rw [h7] at hq; cases hq
        rw [push_eq hf (T := ⟨R g u, some (R g (stp u t))⟩) (by
          unfold mv; exact ite_eq_left ⟨⟨_, R_stp g u ht⟩, fun e => by rw [he.1 e] at h7; cases h7⟩),
          ite_eq_right hne, shp_high]
  | true =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_ble_eq_true h6)
    have hd : d < 6 := by omega
    rw [h6] at hq
    dsimp only at hq
    rw [fzp_eq, Nat.add_sub_cancel_left] at hq
    unfold PD at hpd
    rw [ite_eq_right (by omega)] at hpd
    have hpd := hpd.resolve_left hp
    have hf : cf g σ a i = some ⟨R g u, some (R g (stp u d))⟩ := by
      unfold cf; rw [hi, show 6 + d + 1 = 7 + d by omega]; exact shp_high
    have hsu : stp u d ≠ u := by
      rw [stp_eq u d hd]
      have : ∀ d : ZMod 6, dirVec d ≠ 0 := by decide
      exact fun e => this _ (add_eq_left.1 e)
    have ho := occ_iff (g := g) hσ hi hsu
    refine fin _ hpd ?_ ?_
    · intro v t' e
      cases h7 : ocP (stp u d) (a (σ i + 1)) || ocP (stp u d) (a (σ i + 2)) <;> rw [h7] at hq
      · dsimp only at hq
        cases h8 : eqn (stp u d) b <;> rw [h8] at hq <;> cases hq <;> cases e
        omega
      · cases hq; cases e; omega
    · cases h7 : ocP (stp u d) (a (σ i + 1)) || ocP (stp u d) (a (σ i + 2)) with
      | true =>
        rw [h7] at hq; cases hq
        rw [push_eq hf (T := ⟨R g u, some (R g (stp u d))⟩) (by
          unfold mv; exact ite_eq_left (ho.2 h7)), ite_eq_right hne,
          show 6 + d + 1 = 7 + d by omega, shp_high]
      | false =>
        rw [h7] at hq
        rw [push_eq hf (T := ⟨R g (stp u d), none⟩) (by
          unfold mv; exact ite_eq_right fun e => by rw [ho.1 e] at h7; cases h7)]
        dsimp only at hq ⊢
        cases h8 : eqn (stp u d) b with
        | true => rw [h8] at hq; cases hq; rw [ite_eq_left (by rw [hb, eqn_iff.1 h8])]; rfl
        | false =>
          rw [h8] at hq; cases hq
          rw [ite_eq_right (by rw [hb]; exact fun e => ff h8 ((R_inj g).1 e)), shp_low (by omega)]

/-- **One event**: nothing changes, or the place of one particle becomes what the checker says. -/
theorem Lk.step (h : Lk g σ a s) (ha : Okay b a) (hσ : σ ∈ perms) (hA : w.area = hexagon) (hb : w.hole = R g b)
    (hev : ∀ m, ∃ q, evp b (a m) (a (m + 1)) (a (m + 2)) = some q) (e : Silbot.Event (Fin 3)) :
    Lk g σ a (s.step (alg rule out) w (ori K) e) ∨ ∃ m q, evp b (a m) (a (m + 1)) (a (m + 2)) = some q ∧
      Lk g σ (Function.update a m q) (s.step (alg rule out) w (ori K) e) := by
  cases e with
  | idle => exact Or.inl h
  | look i =>
    obtain ⟨q, hq⟩ := hev (σ i)
    cases hi : a (σ i) with
    | dead =>
      left
      rw [step_look_idle]
      · exact h
      · rintro ⟨h1, -⟩
        rw [h.rel.1 i] at h1
        unfold cf at h1; rw [hi] at h1; cases h1
    | «at» u t =>
      by_cases hp : pn s i = none
      · cases t with
        | zero => exact Or.inr ⟨_, q, hq, h.look ha hσ hA hi hp hq⟩
        | succ t =>
          left
          have hr := (st_look (rule := rule) (out := out) (w := w) (K := K) h.rel i fun _ => hp).2
          have hpd := h.pd i _ _ hi
          unfold PD at hpd
          by_cases h6 : 1 ≤ t + 1 ∧ t + 1 ≤ 6
          · rw [ite_eq_left h6, hp] at hpd; cases hpd
          have hw : wf rule w.area K (cf g σ a) i = .stay := by
            unfold wf
            have : cf g σ a i = some ⟨R g u, some (R g (stp u (t - 6)))⟩ := by
              unfold cf
              rw [hi, show t + 1 = 7 + (t - 6) by omega]; exact shp_high
            rw [this]
            exact ite_eq_right (Option.some_ne_none _)
          rw [hw] at hr
          refine Lk.mk' hr fun j v t' hj => ?_
          by_cases hji : j = i
          · subst hji; rw [Function.update_self]; rw [hi] at hj; cases hj
            unfold PD; rw [ite_eq_right h6]; exact Or.inr rfl
          · rw [Function.update_of_ne hji]; exact h.pd j v t' hj
      · left
        rw [step_look_idle]
        · exact h
        · rintro ⟨-, h1⟩; exact hp (by unfold pn; rw [h1]; rfl)
  | move i =>
    obtain ⟨q, hq⟩ := hev (σ i)
    cases hi : a (σ i) with
    | dead =>
      left
      rw [step_move_idle]
      · exact h
      · left; rw [h.rel.1 i]; unfold cf; rw [hi]; rfl
    | «at» u t =>
      by_cases hp : pn s i = none
      · left
        rw [step_move_idle]
        · exact h
        · right; exact Option.map_eq_none_iff.1 hp
      · cases t with
        | succ t => exact Or.inr ⟨_, q, hq, h.move ha hσ hb hi hp hq⟩
        | zero =>
          left
          have hpd := h.pd i _ _ hi
          unfold PD at hpd
          rw [ite_eq_right (by omega)] at hpd
          have hr := (st_move (rule := rule) (out := out) (w := w) (K := K) h.rel i fun _ => hpd.resolve_left hp).2
          have hf : cf g σ a i = some ⟨R g u, none⟩ := by unfold cf; rw [hi]; exact shp_low (by omega)
          have hpu : push w.hole (cf g σ a) i .stay = cf g σ a := by
            rw [push_eq hf (T := ⟨R g u, none⟩) rfl, ite_eq_right (by rw [hb]; exact fun e => (ha.pl _ _ _ hi).2.2 ((R_inj g).1 e)), ← hf, Function.update_eq_self]
          rw [hpu] at hr
          refine Lk.mk' hr fun j v t' hj => ?_
          by_cases hji : j = i
          · subst hji; rw [Function.update_self]; rw [hi] at hj; cases hj; exact Or.inl rfl
          · rw [Function.update_of_ne hji]; exact h.pd j v t' hj

end Events

/-! ## What the certificate says -/

theorem upto_iff {f : ℕ → Bool} : ∀ {n : ℕ}, upto f n = true → ∀ i < n, f i = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    unfold upto at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
    · exact upto_iff h.2 i h'
    · exact h.1

theorem eqp_iff {p q : Pa} : eqp p q = true ↔ p = q := by
  cases p <;> cases q <;> simp [eqp, eqn_iff, and_comm]

theorem sam_perm {t u : Tr} {c : ℕ} (h : sam t u c = true) : ∃ π ∈ perms, ∀ i, tf t i = tf u (π i) := by
  have go : ∀ x y z : Fin 3, ![x, y, z] ∈ perms → t.1 = tf u x → t.2.1 = tf u y → t.2.2 = tf u z →
      ∃ π ∈ perms, ∀ i, tf t i = tf u (π i) := fun x y z hp h0 h1 h2 => ⟨_, hp, fun i => by fin_cases i <;> assumption⟩
  unfold sam at h
  split at h <;> simp only [Bool.and_eq_true, eqp_iff] at h <;> obtain ⟨⟨h0, h1⟩, h2⟩ := h
  · exact go 0 1 2 (by decide) h0 h1 h2
  · exact go 0 2 1 (by decide) h0 h1 h2
  · exact go 1 0 2 (by decide) h0 h1 h2
  · exact go 1 2 0 (by decide) h0 h1 h2
  · exact go 2 0 1 (by decide) h0 h1 h2
  · exact go 2 1 0 (by decide) h0 h1 h2

theorem okP_sound {b : Node} {p : Pa} (h : okP b p = true) : ∀ u s, p = .at u s → s ≤ 12 ∧ Hex 2 u ∧ u ≠ b := by
  rintro u s rfl
  unfold okP at h
  simp only [Bool.and_eq_true, hx_iff, Bool.not_eq_true'] at h
  exact ⟨Nat.le_of_ble_eq_true h.1.1, h.1.2, ff h.2⟩

theorem dst_sound {p q : Pa} (h : dst p q = true) : ∀ u s s', p = .at u s → q = .at u s' → False := by
  rintro u s s' rfl rfl
  unfold dst at h
  rw [Bool.not_eq_true'] at h
  exact ff h rfl

theorem okT_sound {b : Node} {t : Tr} (h : okT b t = true) : Okay b (tf t) := by
  unfold okT at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨fun m => ?_, fun m m' u s s' e e' => ?_⟩
  · fin_cases m
    · exact okP_sound h0
    · exact okP_sound h1
    · exact okP_sound h2
  · fin_cases m <;> fin_cases m' <;> first
      | rfl
      | exact (dst_sound h3 _ _ _ e e').elim
      | exact (dst_sound h3 _ _ _ e' e).elim
      | exact (dst_sound h4 _ _ _ e e').elim
      | exact (dst_sound h4 _ _ _ e' e).elim
      | exact (dst_sound h5 _ _ _ e e').elim
      | exact (dst_sound h5 _ _ _ e' e).elim

/-- What the check of one state says. -/
structure Good (M : List ℕ) (b : Node) (k : ℕ) : Prop where
  okay : Okay b (tf (row M k))
  next : ∀ m, ∃ q, evp b (tf (row M k) m) (tf (row M k) (m + 1)) (tf (row M k) (m + 2)) = some q ∧
    (q = tf (row M k) m ∨ ∃ k' < k, ∃ π ∈ perms, ∀ i, Function.update (tf (row M k)) m q i = tf (row M k') (π i))
  goal : (∀ m, evp b (tf (row M k) m) (tf (row M k) (m + 1)) (tf (row M k) (m + 2)) = some (tf (row M k) m)) →
    gdT b (row M k) = true

theorem st1_sound {M J : List ℕ} {b : Node} {k m : ℕ} {t : Tr} (h : st1 M J b k t m ≠ 0) :
    ∃ q, evs b t m = some q ∧ (q = tg t m ∨ ∃ k' < k, ∃ c, sam (ptt t q m) (row M k') c = true) := by
  unfold st1 at h
  cases h1 : evs b t m with
  | none => rw [h1] at h; exact absurd rfl h
  | some q =>
    rw [h1] at h
    dsimp only at h
    refine ⟨q, rfl, ?_⟩
    cases h2 : eqp q (tg t m) with
    | true => exact Or.inl (eqp_iff.1 h2)
    | false =>
      rw [h2] at h
      dsimp only at h
      rw [fzn_eq] at h
      generalize slo J 39 k / 2 ^ (13 * m) % 8192 = c at h
      cases h3 : Nat.ble k (c / 8) with
      | true => rw [h3] at h; exact absurd rfl h
      | false =>
        rw [h3] at h
        dsimp only at h
        cases h4 : sam (ptt t q m) (row M (c / 8)) (c % 8) with
        | false => rw [h4] at h; exact absurd rfl h
        | true =>
          refine Or.inr ⟨c / 8, ?_, _, h4⟩
          by_contra hc
          rw [Nat.ble_eq_true_of_le (Nat.le_of_not_lt hc)] at h3; cases h3

theorem st1_one {M J : List ℕ} {b : Node} {k m : ℕ} {t : Tr} (h : evs b t m = some (tg t m)) : st1 M J b k t m = 1 := by
  unfold st1
  rw [h]
  dsimp only
  rw [eqp_iff.2 rfl]

theorem ptt_tf (t : Tr) (q : Pa) (m : Fin 3) : tf (ptt t q m) = Function.update (tf t) m q := by
  funext i
  fin_cases m <;> fin_cases i <;> rfl

theorem chk_sound {M J : List ℕ} {b : Node} {k : ℕ} (h : chk M J b k = true) : Good M b k := by
  unfold chk at h
  dsimp only at h
  rw [Bool.and_eq_true, fzn_eq, fzn_eq, fzn_eq] at h
  obtain ⟨h1, h2⟩ := h
  generalize hx : st1 M J b k (row M k) 0 = x at h2
  generalize hy : st1 M J b k (row M k) 1 = y at h2
  generalize hz : st1 M J b k (row M k) 2 = z at h2
  have h0 : x * y * z ≠ 0 := fun e => by rw [e] at h2; cases h2
  have hx0 : x ≠ 0 := fun e => h0 (by rw [e, zero_mul, zero_mul])
  have hy0 : y ≠ 0 := fun e => h0 (by rw [e, mul_zero, zero_mul])
  have hz0 : z ≠ 0 := fun e => h0 (by rw [e, mul_zero])
  have evq : ∀ m : Fin 3, evs b (row M k) m = evp b (tf (row M k) m) (tf (row M k) (m + 1)) (tf (row M k) (m + 2)) :=
    fun m => by fin_cases m <;> rfl
  have tgq : ∀ m : Fin 3, tg (row M k) m = tf (row M k) m := fun m => by fin_cases m <;> rfl
  refine ⟨okT_sound h1, fun m => ?_, fun hg => ?_⟩
  · have hm : st1 M J b k (row M k) m ≠ 0 := by
      fin_cases m
      · exact hx ▸ hx0
      · exact hy ▸ hy0
      · exact hz ▸ hz0
    obtain ⟨q, e1, e2⟩ := st1_sound hm
    refine ⟨q, (evq m).symm.trans e1, ?_⟩
    rcases e2 with e2 | ⟨k', hk, c, e2⟩
    · exact Or.inl (e2.trans (tgq m))
    · obtain ⟨π, hp, e3⟩ := sam_perm e2
      exact Or.inr ⟨k', hk, π, hp, fun i => by rw [← ptt_tf]; exact e3 i⟩
  · have one : ∀ m : Fin 3, st1 M J b k (row M k) m = 1 := fun m => st1_one (by rw [evq, tgq]; exact hg m)
    have e0 := one 0
    have e1 := one 1
    have e2 := one 2
    change st1 M J b k (row M k) 0 = 1 at e0
    change st1 M J b k (row M k) 1 = 1 at e1
    change st1 M J b k (row M k) 2 = 1 at e2
    rw [← hx, ← hy, ← hz, e0, e1, e2] at h2
    exact h2

/-! ## The output -/

theorem occ_cell {A : Area} {f : Conf} (hi : Inj f) {u x : Node} {o : LocalOrientation} :
    occ (cell A (full f) u o x) = true ↔ A.Has x ∧ x ≠ u ∧ ∃ j S, f j = some S ∧ S.head = x := by
  unfold cell
  by_cases h1 : A.Has x
  swap
  · rw [ite_eq_left h1]; exact ⟨fun h => (by cases h), fun h => absurd h.1 h1⟩
  rw [ite_eq_right (not_not.2 h1)]
  by_cases h2 : x = u
  · rw [ite_eq_left h2]; exact ⟨fun h => (by cases h), fun h => absurd h2 h.2.1⟩
  rw [ite_eq_right h2]
  by_cases h3 : ∃ j S, f j = some S ∧ S.head = x
  · obtain ⟨j, S, hj, rfl⟩ := h3
    rw [at_some hi hj]
    dsimp only
    refine ⟨fun _ => ⟨h1, h2, j, S, hj, rfl⟩, fun _ => ?_⟩
    cases ((full f).shape j).tail <;> rfl
  · rw [at_none fun j S hj e => h3 ⟨j, S, hj, e⟩]
    exact ⟨fun h => (by cases h), fun h => absurd h.2.2 h3⟩

section Goal
variable {b : Node} {a : Fin 3 → Pa} {g : ZMod 6} {σ : Fin 3 → Fin 3} {w : World} {s : State 1}

/-- **At rest each survivor meets the goal.** -/
theorem goal_ok (h : Lk g σ a s) (ha : Okay b a) (hσ : σ ∈ perms) (hA : w.area = hexagon) (hb : w.hole = R g b) {i : Fin 3}
    (hi : s.cfg.alive i = true) (hg : gdP b (a (σ i)) (a (σ i + 1)) (a (σ i + 2)) = true) (r : ZMod 6) :
    GoalAt (alg rule out) w s.cfg i ⟨r, false⟩ .proximity := by
  obtain ⟨h1, h2, -⟩ := h.rel
  have hinj : Inj (cf g σ a) := f_inj ha hσ fun _ => rfl
  cases hi' : a (σ i) with
  | dead => rw [h1 i] at hi; unfold cf at hi; rw [hi'] at hi; cases hi
  | «at» u t =>
  obtain ⟨S, hS, hSu⟩ : ∃ S, cf g σ a i = some S ∧ S.head = R g u := by unfold cf; rw [hi']; exact ⟨_, rfl, rfl⟩
  have hne : cf g σ a i ≠ none := by rw [hS]; exact Option.some_ne_none _
  have hhead : (s.cfg.shape i).head = R g u := by rw [h2 i S hS, hSu]
  have fell : ∀ x, (∃ j S, cf g σ a j = some S ∧ S.head = x) → ∃ j, s.cfg.alive j = true ∧ (s.cfg.shape j).head = x := by
    rintro x ⟨j, T, hj, rfl⟩
    exact ⟨j, by rw [h1 j, hj]; rfl, by rw [h2 j T hj]⟩
  have hV : ∀ d e, occ ((look w.area s.cfg i ⟨r, false⟩).far d e) = true ↔
      w.area.Has (R g u + dirVec (r + d) + dirVec (r + e)) ∧ R g u + dirVec (r + d) + dirVec (r + e) ≠ R g u ∧
      ∃ j S, cf g σ a j = some S ∧ S.head = R g u + dirVec (r + d) + dirVec (r + e) := fun d e => by
    rw [look_full' h1 h2 hne]
    show occ (cell w.area (full (cf g σ a)) ((full (cf g σ a)).shape i).head ⟨r, false⟩
      (((full (cf g σ a)).shape i).head + dirVec (r + d) + dirVec (r + e))) = true ↔ _
    rw [shape_f hS, hSu]
    exact occ_cell hinj
  have dne : ∀ d : ZMod 6, dirVec d ≠ 0 := by decide
  have dd : ∀ k c d : ZMod 6, dirVec (k + c) + dirVec (k + d) = R k (dirVec c + dirVec d) := fun k c d => by
    rw [R_add, R_dir, R_dir]
  have R0 : ∀ (k : ZMod 6) {z : Node}, z ≠ 0 → R k z ≠ 0 := fun k z hz e => hz ((R_inj k).1 (by rw [e, OneColourSchedules.R_nil]))
  show w.hole ∈ (out (look w.area s.cfg i ⟨r, false⟩)).image (walk ⟨r, false⟩ (s.cfg.shape i).head) ∧
    ∀ x ∈ (out (look w.area s.cfg i ⟨r, false⟩)).image (walk ⟨r, false⟩ (s.cfg.shape i).head),
      InN2 (s.cfg.shape i).head x ∧ ∃ j, s.cfg.alive j = true ∧ lattice.Adj (s.cfg.shape j).head x
  have walk1 : ∀ v : Node, ∀ c, walk ⟨r, false⟩ v [c] = v + dirVec (r + c) := fun _ _ => rfl
  have walk2 : ∀ v : Node, ∀ c d, walk ⟨r, false⟩ v [c, d] = v + dirVec (r + c) + dirVec (r + d) := fun _ _ _ => rfl
  have back : ∀ c : ZMod 6, r + (-r + g + c) = g + c := fun c => by abel
  rw [hhead]
  constructor
  · rw [Finset.mem_image, hb]
    rw [hi'] at hg
    have hub := (ha.pl _ _ _ hi').2.2
    unfold gdP at hg
    simp only [Bool.and_eq_true, Bool.or_eq_true, hx_iff, sb_eq] at hg
    obtain ⟨g2, g1⟩ := hg
    have hz : b - u ≠ 0 := sub_ne_zero.2 (Ne.symm hub)
    have near : ∀ v t' m, a m = .at v t' → m ≠ σ i → Hex 1 (b - v) → Hex 2 (v - u) →
        ∃ l ∈ out (look w.area s.cfg i ⟨r, false⟩), walk ⟨r, false⟩ (R g u) l = R g b := by
      intro v t' m hm hmi e1 e2
      obtain ⟨c, d, hcd⟩ := two_dirs g2 hz
      have hvu : v ≠ u := by rintro rfl; exact hmi (ha.dj _ _ _ _ _ hm hi')
      obtain ⟨c', d', hcd'⟩ := two_dirs e2 (sub_ne_zero.2 hvu)
      obtain ⟨-, hv2, hvb⟩ := ha.pl _ _ _ hm
      obtain ⟨e, he⟩ := one_dir e1 (sub_ne_zero.2 (Ne.symm hvb))
      have hx : R g u + dirVec (r + (-r + g + c')) + dirVec (r + (-r + g + d')) = R g v := by
        rw [back, back, add_assoc, dd, ← hcd', ← R_add, add_sub_cancel]
      refine ⟨[-r + g + c, -r + g + d], ?_, ?_⟩
      · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(-r + g + c, -r + g + d), ?_, rfl⟩)
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, -r + g + c', -r + g + d', -r + g + e, ?_, ?_⟩
        · show dirVec (-r + g + c) + dirVec (-r + g + d) ≠ 0
          rw [dd, ← hcd]; exact R0 _ hz
        · obtain ⟨j, rfl⟩ := perm_surj σ hσ m
          rw [hV, hx]
          refine ⟨?_, fun e => hvu ((R_inj g).1 e), j, ?_⟩
          · rw [hA]; exact (has_hex _).2 (hex_R.2 hv2)
          · unfold cf; rw [hm]; exact ⟨_, rfl, rfl⟩
        · show dirVec (-r + g + c) + dirVec (-r + g + d) = _
          rw [dd, dd, ← R_dir, ← R_add, ← hcd, ← hcd', ← he]
          congr 1; abel
      · rw [walk2, back, back, add_assoc, dd, ← hcd, ← R_add, add_sub_cancel]
    have nb : ∀ m, m ≠ σ i → nbP b u (a m) = true →
        ∃ l ∈ out (look w.area s.cfg i ⟨r, false⟩), walk ⟨r, false⟩ (R g u) l = R g b := fun m hm hn => by
      cases hv : a m with
      | dead => rw [hv] at hn; cases hn
      | «at» v t' =>
        rw [hv] at hn
        unfold nbP at hn
        simp only [Bool.and_eq_true, hx_iff, sb_eq] at hn
        exact near v t' m hv hm hn.1 hn.2
    have n1 : ∀ m : Fin 3, m + 1 ≠ m ∧ m + 2 ≠ m := by decide
    rcases g1 with (g1 | g1) | g1
    · obtain ⟨c, hc⟩ := one_dir g1 hz
      refine ⟨[-r + g + c], Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
      rw [walk1, back, ← R_dir, ← hc, ← R_add, add_sub_cancel]
    · exact nb _ (n1 _).1 g1
    · exact nb _ (n1 _).2 g1
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    rcases Finset.mem_union.1 hl with hl | hl
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hl
      rw [walk1]
      exact ⟨⟨fun e => dne _ (add_eq_left.1 e), r + c, Or.inl rfl⟩, i, hi, r + c, by rw [hhead]⟩
    · obtain ⟨⟨c, d⟩, hp, rfl⟩ := Finset.mem_image.1 hl
      obtain ⟨-, h0, c', d', e, ho, he⟩ := Finset.mem_filter.1 hp
      change dirVec c + dirVec d ≠ 0 at h0
      change dirVec c + dirVec d = _ at he
      rw [walk2]
      refine ⟨⟨fun e => R0 r h0 (add_eq_left.1 (by rw [← dd, ← add_assoc]; exact e)), r + c, Or.inr ⟨r + d, rfl⟩⟩, ?_⟩
      obtain ⟨j, hj, hjx⟩ := fell _ ((hV _ _).1 ho).2.2
      refine ⟨j, hj, r + e, ?_⟩
      rw [hjx, add_assoc, dd, he, R_add, R_add, R_dir, R_dir, R_dir]
      simp only [add_assoc]

end Goal

/-! ## The runs -/

section Pending
variable {w : World} {o : Fin 3 → LocalOrientation} {s : State 1} {i : Fin 3}

theorem pend_look (h : s.cfg.alive i = true) : (s.step (alg rule out) w o (.look i)).pending i ≠ none := by
  by_cases hp : s.pending i = none
  · rw [step_look (alg rule out) w o h hp]
    show Function.update s.pending i _ i ≠ none
    rw [Function.update_self]; exact Option.some_ne_none _
  · rw [step_look_idle (alg rule out) w o fun e => hp e.2]; exact hp

theorem pend_move (h : s.cfg.alive i = true) : (s.step (alg rule out) w o (.move i)).pending i = none := by
  cases hp : s.pending i with
  | none => rw [step_move_idle (alg rule out) w o (Or.inr hp)]; exact hp
  | some d =>
    rw [step_move (alg rule out) w o h hp]
    show Function.update s.pending i none i = none
    exact Function.update_self _ _ _

theorem keep_none {e : Silbot.Event (Fin 3)} (he : e ≠ .look i) (hp : s.pending i = none) :
    (s.step (alg rule out) w o e).pending i = none := by
  cases e with
  | idle => exact hp
  | look j =>
    have hj : i ≠ j := by rintro rfl; exact he rfl
    by_cases h : s.cfg.alive j = true ∧ s.pending j = none
    · rw [step_look (alg rule out) w o h.1 h.2]
      show Function.update s.pending j _ i = none
      rw [Function.update_of_ne hj]; exact hp
    · rw [step_look_idle (alg rule out) w o h]; exact hp
  | move j =>
    by_cases hj : i = j
    · subst hj; rw [step_move_idle (alg rule out) w o (Or.inr hp)]; exact hp
    by_cases h : s.cfg.alive j = true
    · cases hq : s.pending j with
      | none => rw [step_move_idle (alg rule out) w o (Or.inr hq)]; exact hp
      | some d =>
        rw [step_move (alg rule out) w o h hq]
        show Function.update s.pending j none i = none
        rw [Function.update_of_ne hj]; exact hp
    · rw [step_move_idle (alg rule out) w o (Or.inl (by simpa using h))]; exact hp

theorem keep_some {e : Silbot.Event (Fin 3)} (he : e ≠ .move i) (hp : s.pending i ≠ none) :
    (s.step (alg rule out) w o e).pending i ≠ none := by
  cases e with
  | idle => exact hp
  | look j =>
    by_cases h : s.cfg.alive j = true ∧ s.pending j = none
    · have hj : i ≠ j := by rintro rfl; exact hp h.2
      rw [step_look (alg rule out) w o h.1 h.2]
      show Function.update s.pending j _ i ≠ none
      rw [Function.update_of_ne hj]; exact hp
    · rw [step_look_idle (alg rule out) w o h]; exact hp
  | move j =>
    have hj : i ≠ j := by rintro rfl; exact he rfl
    by_cases h : s.cfg.alive j = true
    · cases hq : s.pending j with
      | none => rw [step_move_idle (alg rule out) w o (Or.inr hq)]; exact hp
      | some d =>
        rw [step_move (alg rule out) w o h hq]
        show Function.update s.pending j none i ≠ none
        rw [Function.update_of_ne hj]; exact hp
    · rw [step_move_idle (alg rule out) w o (Or.inl (by simpa using h))]; exact hp

/-- If the living particles are the same after an event, the configuration is the same. -/
theorem cfg_same {f : Conf} {p p' : Fin 3 → Option Silbot.Decision} {e : Silbot.Event (Fin 3)} (h : Rel s f p)
    (h' : Rel (s.step (alg rule out) w o e) f p') : (s.step (alg rule out) w o e).cfg = s.cfg := by
  have hal : (s.step (alg rule out) w o e).cfg.alive = s.cfg.alive := funext fun j => by rw [h.1 j, h'.1 j]
  have hco : (s.step (alg rule out) w o e).cfg.colour = s.cfg.colour :=
    funext fun j => Subsingleton.elim (α := Fin 1) _ _
  have hsh : (s.step (alg rule out) w o e).cfg.shape = s.cfg.shape := funext fun j => by
    cases hj : f j with
    | some S => rw [h.2.1 j S hj, h'.2.1 j S hj]
    | none =>
      have hd : s.cfg.alive j = false := by rw [h.1 j, hj]; rfl
      cases e with
      | idle => rfl
      | look k =>
        by_cases hk : s.cfg.alive k = true ∧ s.pending k = none
        · rw [step_look (alg rule out) w o hk.1 hk.2]
        · rw [step_look_idle (alg rule out) w o hk]
      | move k =>
        by_cases hk : s.cfg.alive k = true
        · have hjk : j ≠ k := by rintro rfl; rw [hd] at hk; cases hk
          cases hq : s.pending k with
          | none => rw [step_move_idle (alg rule out) w o (Or.inr hq)]
          | some d =>
            rw [step_move (alg rule out) w o hk hq]
            show Function.update s.cfg.shape k _ j = _
            rw [Function.update_of_ne hjk]
        · rw [step_move_idle (alg rule out) w o (Or.inl (by simpa using hk))]
  generalize (s.step (alg rule out) w o e).cfg = c at *
  generalize s.cfg = c' at *
  cases c; cases c'
  dsimp only at hal hco hsh
  rw [hal, hco, hsh]

end Pending

section Runs
variable {b : Node} {a : Fin 3 → Pa} {g : ZMod 6} {σ : Fin 3 → Fin 3} {w : World} {r : Silbot.Run (Fin 3)} {K : Fin 3 → ZMod 6}

theorem states_succ (hK : r.orient = ori K) (t : ℕ) : states (alg rule out) w r (t + 1) =
    (states (alg rule out) w r t).step (alg rule out) w (ori K) (r.ev t) := by rw [← hK]; rfl

/-- **Fairness**: if the places stay the same for ever, the event of each particle that the checker looks at takes place. -/
theorem progress (hK : r.orient = ori K) (hfair : Silbot.Fair r) (ha : Okay b a) (hσ : σ ∈ perms) (hA : w.area = hexagon)
    (hb : w.hole = R g b) {t : ℕ} (H : ∀ u ≥ t, Lk g σ a (states (alg rule out) w r u)) {m : Fin 3} {q : Pa}
    (hq : evp b (a m) (a (m + 1)) (a (m + 2)) = some q) :
    q = a m ∨ ∃ u ≥ t, Lk g σ (Function.update a m q) (states (alg rule out) w r (u + 1)) := by
  classical
  obtain ⟨i, rfl⟩ := perm_surj σ hσ m
  cases hi : a (σ i) with
  | dead => left; rw [hi] at hq; cases hq; rfl
  | «at» u s =>
    right
    have al : ∀ v ≥ t, (states (alg rule out) w r v).cfg.alive i = true := fun v hv => by
      rw [(H v hv).rel.1 i]; unfold cf; rw [hi]; rfl
    cases s with
    | zero =>
      obtain ⟨t1, h1, e1⟩ := (hfair i t).2
      have ex := (hfair i (t1 + 1)).1
      let t2 := Nat.find ex
      obtain ⟨h2, e2⟩ : t2 ≥ t1 + 1 ∧ r.ev t2 = .look i := Nat.find_spec ex
      have stay : ∀ n ≥ t1 + 1, n ≤ t2 → (states (alg rule out) w r n).pending i = none := fun n hn => by
        induction n, hn using Nat.le_induction with
        | base => intro _; rw [states_succ hK, e1]; exact pend_move (al t1 h1)
        | succ n hn ih =>
          intro hle
          rw [states_succ hK]
          exact keep_none (fun e => Nat.find_min ex (Nat.lt_of_succ_le hle) ⟨hn, e⟩) (ih (by omega))
      refine ⟨t2, by omega, ?_⟩
      rw [states_succ hK, e2]
      exact (H t2 (by omega)).look ha hσ hA hi (by unfold pn; rw [stay t2 h2 le_rfl]; rfl) hq
    | succ s =>
      obtain ⟨t1, h1, e1⟩ := (hfair i t).1
      have ex := (hfair i (t1 + 1)).2
      let t2 := Nat.find ex
      obtain ⟨h2, e2⟩ : t2 ≥ t1 + 1 ∧ r.ev t2 = .move i := Nat.find_spec ex
      have stay : ∀ n ≥ t1 + 1, n ≤ t2 → (states (alg rule out) w r n).pending i ≠ none := fun n hn => by
        induction n, hn using Nat.le_induction with
        | base => intro _; rw [states_succ hK, e1]; exact pend_look (al t1 h1)
        | succ n hn ih =>
          intro hle
          rw [states_succ hK]
          exact keep_some (fun e => Nat.find_min ex (Nat.lt_of_succ_le hle) ⟨hn, e⟩) (ih (by omega))
      refine ⟨t2, by omega, ?_⟩
      rw [states_succ hK, e2]
      exact (H t2 (by omega)).move ha hσ hb hi (fun e => stay t2 h2 le_rfl (Option.map_eq_none_iff.1 e)) hq

/-- **From every state of the certificate every run reaches a final configuration at the goal.** -/
theorem run_ok {M : List ℕ} {n : ℕ} (hM : ∀ k < n, Good M b k) (hK : r.orient = ori K) (hfair : Silbot.Fair r)
    (hA : w.area = hexagon) (hb : w.hole = R g b) : ∀ k < n, ∀ σ ∈ perms, ∀ t,
      Lk g σ (tf (row M k)) (states (alg rule out) w r t) → ∃ t', SolvedFrom .proximity (alg rule out) w r t' := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro hk σ hσ t hL
  obtain ⟨okay, next, goal⟩ := hM k hk
  by_cases hc : ∃ u, ∃ k' < k, ∃ σ' ∈ perms, Lk g σ' (tf (row M k')) (states (alg rule out) w r u)
  · obtain ⟨u, k', hk', σ', hσ', h⟩ := hc
    exact IH k' hk' (by omega) σ' hσ' u h
  -- the places stay the same
  have down : ∀ u m q, evp b (tf (row M k) m) (tf (row M k) (m + 1)) (tf (row M k) (m + 2)) = some q →
      Lk g σ (Function.update (tf (row M k)) m q) (states (alg rule out) w r u) → q = tf (row M k) m := by
    intro u m q hq h
    obtain ⟨q', hq', h'⟩ := next m
    rw [hq] at hq'; cases hq'
    refine h'.resolve_right ?_
    rintro ⟨k', hk', π, hπ, he⟩
    refine hc ⟨u, k', hk', fun i => π (σ i), perm_comp σ hσ π hπ, ?_⟩
    have e1 : cf g (fun i => π (σ i)) (tf (row M k')) = cf g σ (Function.update (tf (row M k)) m q) :=
      funext fun i => by unfold cf; rw [he]
    exact ⟨by rw [e1]; exact h.rel, fun i u' s' hi => h.pd i u' s' (by rw [he]; exact hi)⟩
  have H : ∀ u ≥ t, Lk g σ (tf (row M k)) (states (alg rule out) w r u) := fun u hu => by
    induction u, hu using Nat.le_induction with
    | base => exact hL
    | succ u hu ih =>
      rcases ih.step (K := K) okay hσ hA hb (fun m => (next m).imp fun _ h => h.1) (r.ev u) with h | ⟨m, q, hq, h⟩
      · rw [states_succ hK]; exact h
      · rw [← states_succ hK] at h
        have := down _ m q hq h
        rw [this, Function.update_eq_self] at h; exact h
  have fin := goal fun m => by
    obtain ⟨q, hq, -⟩ := next m
    have : q = tf (row M k) m := by
      rcases progress hK hfair okay hσ hA hb H hq with h | ⟨u, -, h⟩
      · exact h
      · exact down _ m q hq h
    rw [hq, this]
  unfold gdT at fin
  simp only [Bool.and_eq_true, Bool.or_eq_true] at fin
  obtain ⟨⟨⟨g0, g1⟩, g2⟩, g3⟩ := fin
  have hgd : ∀ m, gdP b (tf (row M k) m) (tf (row M k) (m + 1)) (tf (row M k) (m + 2)) = true := fun m => by
    fin_cases m
    · exact g0
    · exact g1
    · exact g2
  refine ⟨t, ?_, fun u hu => ?_, fun i hi => ?_⟩
  · obtain ⟨m, hm⟩ : ∃ m, alv (tf (row M k) m) = true := by
      rcases g3 with (g3 | g3) | g3
      · exact ⟨0, g3⟩
      · exact ⟨1, g3⟩
      · exact ⟨2, g3⟩
    obtain ⟨i, rfl⟩ := perm_surj σ hσ m
    refine ⟨i, ?_⟩
    rw [hL.rel.1 i]
    unfold cf
    cases h : tf (row M k) (σ i) with
    | dead => rw [h] at hm; cases hm
    | «at» v s => rfl
  · induction u, hu using Nat.le_induction with
    | base => rfl
    | succ u hu ih =>
      rw [← ih, states_succ hK]
      refine cfg_same (H u hu).rel (p' := pn (states (alg rule out) w r (u + 1))) ?_
      rw [← states_succ hK]; exact (H (u + 1) (by omega)).rel
  · rw [hK]; exact goal_ok hL okay hσ hA hb hi (hgd _) _

end Runs

/-! ## The starts -/

theorem crd_all : ∀ x ∈ Finset.Icc (-2 : ℤ) 2, ∃ i < 5, crd i = x := by decide

theorem reps : ∀ x ∈ Finset.Icc (-2 : ℤ) 2, ∀ y ∈ Finset.Icc (-2 : ℤ) 2, Hex 2 ((x, y) : Node) → ∃ g : ZMod 6,
    ((x, y) : Node) = R g (0, 0) ∨ ((x, y) : Node) = R g (1, 0) ∨ ((x, y) : Node) = R g (2, 0) ∨
    ((x, y) : Node) = R g (1, 1) := by decide +kernel

/-- Every start belongs to a state of the certificate. -/
theorem start_ok {M S : List ℕ} {n : ℕ} {b : Node} {g : ZMod 6} {w : World} (hS : stA M S n b = true) (hw : w.Admitted)
    (hA : w.area = hexagon) (hb : w.hole = R g b) :
    ∃ k < n, ∃ σ ∈ perms, Lk g σ (tf (row M k)) (initial (alg rule out) w) := by
  obtain ⟨v, d1, d2, p, hp, n1, n2, n3, hs⟩ := start_shape (⟨hw.distinct, hw.connected, hw.not_delta⟩ : Start w.start)
  have mem : ∀ i, Hex 2 (w.start i) ∧ w.start i ≠ R g b := fun i =>
    ⟨(has_hex _).1 (hA ▸ hw.start_mem i), hb ▸ hw.start_safe i⟩
  have back : ∀ x, R g (R (-g) x) = x := fun x => by rw [R_mul, add_neg_cancel, R_zero]
  have hst : ∀ d : ZMod 6, stp (R (-g) v) (d - g).val = R (-g) (v + dirVec d) := fun d => by
    rw [stp_eq _ _ (ZMod.val_lt _), ZMod.natCast_zmod_val, R_add, R_dir]; congr 2; abel
  have nz : ∀ x : Node, Hex 2 x → x ≠ R g b → hx 2 (R (-g) x) = true ∧ eqn (R (-g) x) b = false := fun x h1 h2 =>
    ⟨hx_iff.2 (R_hex h1 _), by rw [← Bool.not_eq_true, eqn_iff]; exact fun e => h2 (by rw [← e, back])⟩
  obtain ⟨i0, p0⟩ := perm_surj p hp 0
  obtain ⟨i1, p1⟩ := perm_surj p hp 1
  obtain ⟨i2, p2⟩ := perm_surj p hp 2
  have s0 : w.start i0 = v + dirVec d1 := by rw [hs, p0]; rfl
  have s1 : w.start i1 = v := by rw [hs, p1]; exact add_zero v
  have s2 : w.start i2 = v + dirVec d2 := by rw [hs, p2]; rfl
  have m0 := mem i0
  have m1 := mem i1
  have m2 := mem i2
  rw [s0] at m0; rw [s1] at m1; rw [s2] at m2
  have z0 := nz _ m0.1 m0.2
  have z1 := nz _ m1.1 m1.2
  have z2 := nz _ m2.1 m2.2
  have hv := R_hex m1.1 (-g)
  obtain ⟨x, hx5, ex⟩ := crd_all (R (-g) v).1 (Finset.mem_Icc.2 hv.1)
  obtain ⟨y, hy5, ey⟩ := crd_all (R (-g) v).2 (Finset.mem_Icc.2 hv.2.1)
  have hc := upto_iff (upto_iff (upto_iff hS (x * 5 + y) (by omega)) (d1 - g).val (ZMod.val_lt _)) (d2 - g).val (ZMod.val_lt _)
  rw [show (x * 5 + y) / 5 = x by omega, show (x * 5 + y) % 5 = y by omega, ex, ey] at hc
  have ne : ∀ {m n : ℕ}, m ≠ n → Nat.beq m n = false := fun {m n} h => by
    rw [← Bool.not_eq_true]; exact fun e => h (Nat.eq_of_beq_eq_true e)
  have cs : ∀ d d' : ZMod 6, d' ≠ d + 1 → (d' - g).val ≠ ((d - g).val + 1) % 6 := fun d d' h e => h (by
    have := congrArg (Nat.cast : ℕ → ZMod 6) e
    rw [ZMod.natCast_zmod_val, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one] at this
    rw [sub_eq_iff_eq_add.1 this]; abel)
  unfold stO at hc
  rw [show ((R (-g) v).1, (R (-g) v).2) = R (-g) v from rfl, hst, hst, z0.1, z0.2, z1.1, z1.2, z2.1, z2.2,
    ne (fun e => n1 (sub_left_injective (ZMod.val_injective 6 e)).symm), ne (cs d1 d2 n2), ne (cs d2 d1 n3), fzn_eq] at hc
  simp only [Bool.not_false, Bool.and_true, Bool.not_true, Bool.or_false, Bool.false_or, Bool.and_eq_true,
    Bool.not_eq_true'] at hc
  generalize slo S 13 _ = c at hc
  obtain ⟨π, hπ, he⟩ := sam_perm hc.2
  refine ⟨c / 8, ?_, fun i => π (p i), perm_comp p hp π hπ, ?_⟩
  · by_contra h
    rw [Nat.ble_eq_true_of_le (Nat.le_of_not_lt h)] at hc; cases hc.1
  have at0 : ∀ i, tf (row M (c / 8)) (π (p i)) = .at (R (-g) (w.start i)) 0 := fun i => by
    rw [← he, hs]
    rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) (p i) with h | h | h <;> rw [h]
    · rfl
    · show Pa.at _ 0 = Pa.at (R (-g) (v + 0)) 0
      rw [add_zero]
    · rfl
  have e0 : cf g (fun i => π (p i)) (tf (row M (c / 8))) = strt w := funext fun i => by
    unfold cf
    rw [at0, shp_low (by omega), back]; rfl
  refine Lk.mk' (p := fun _ => none) ?_ fun i u q hi => ?_
  · rw [e0]; exact ⟨fun _ => rfl, fun _ _ h => Option.some.inj h, fun _ _ => rfl⟩
  · rw [at0] at hi; cases hi
    exact Or.inl rfl

/-- The rule solves every admitted instance on the hexagon with 19 nodes. -/
theorem solves {w : World} (hw : w.Admitted) (hA : w.area = hexagon) : Solves .proximity (alg rule out) w := by
  rintro r ⟨ho, -, hfair⟩
  have hK := OneColourPhased.orient_eq ho
  have hh : Hex 2 w.hole := (has_hex _).1 (hA ▸ hw.hole_mem)
  obtain ⟨g, hg⟩ := reps w.hole.1 (Finset.mem_Icc.2 hh.1) w.hole.2 (Finset.mem_Icc.2 hh.2.1) hh
  have go : ∀ {M J S : List ℕ} {n : ℕ} {b : Node}, upto (chk M J b) n = true → stA M S n b = true → w.hole = R g b →
      ∃ t, SolvedFrom .proximity (alg rule out) w r t := fun h1 h2 hb => by
    obtain ⟨k, hk, σ, hσ, h⟩ := start_ok h2 hw hA hb
    exact run_ok (fun k hk => chk_sound (upto_iff h1 k hk)) hK hfair hA hb k hk σ hσ 0 h
  rcases hg with hg | hg | hg | hg
  · exact go ok0 in0 hg
  · exact go ok1 in1 hg
  · exact go ok2 in2 hg
  · exact go ok3 in3 hg

theorem hexagon_proper : hexagon.Proper := by decide +kernel

/-- A bent start in the hexagon. -/
def bentStart : Fin 3 → Node := ![(1, 0), (0, 0), (-1, 1)]

theorem bentStart_start : Start bentStart :=
  OneColourPhased.start_mid (by unfold bentStart; decide) (by decide) (by decide) (by decide)

theorem field_ball {y : Node} (h : Hex 9 y) {i : Fin 3} {s : Fin 3 → Node} (hs : Hex 1 (s i)) : field.Has (s i + y) := by
  simp only [Area.Has, field, Hex, Prod.fst_add, Prod.snd_add] at *
  omega

end OneColourClash

open Fresh OneColourProximity OneColourClash OneColourSchedules

/-- **Item (2) of the task, and item (1) is false without a condition on the size of the area**: a rule with one colour that
does not use the compass solves the proximity goal on the hexagon with 19 nodes, from every admitted start, bent or straight,
for every black hole, all rotations and every admissible run, with delayed moves. Clashes are allowed. -/
theorem oneColourClash_hexagon : Free rule ∧ (alg rule out).colours = 1 ∧ hexagon.Proper ∧ hexagon.nodes.card = 19 ∧
    ∀ w : World, w.Admitted → w.area = hexagon → Solves .proximity (alg rule out) w :=
  ⟨rule_free, rfl, hexagon_proper, by decide +kernel, fun _ hw hA => solves hw hA⟩

/-- **The counterexample to item (1) for one bent start**: on the hexagon with 19 nodes no black hole defeats the rule from
the start `bentStart`, and there are admitted black holes. -/
theorem oneColourClash_bent : Start bentStart ∧ (∃ b, (⟨hexagon, b, bentStart⟩ : World).Admitted) ∧
    ∀ b, (⟨hexagon, b, bentStart⟩ : World).Admitted → Solves .proximity (alg rule out) ⟨hexagon, b, bentStart⟩ :=
  ⟨bentStart_start, ⟨(2, 0), hexagon_proper, by decide, by decide, by decide, bentStart_start.distinct,
    bentStart_start.connected, bentStart_start.not_delta⟩, fun _ hw => solves hw rfl⟩

/-- **The same rule fails on larger areas**, from the straight start, with every output rule. -/
theorem oneColourClash_larger (o : View 1 → Finset (List (ZMod 6))) :
    ∃ b, (⟨field, b, rowStart⟩ : World).Admitted ∧ ¬ Solves .proximity (alg rule o) ⟨field, b, rowStart⟩ := by
  obtain ⟨b, -, h⟩ := oneColourTwo_straight rule rule_free o field field_proper start_row (i := 1) (d := 0) (by decide)
    (by decide) 1 fun y hy => field_ball hy (by decide)
  exact ⟨b, h⟩

/-- **Item (3) of the task, what remains for Corollary 2**: the statement for the rules that use the compass. The rules
without compass fail from the straight start (`oneColourTwo_straight`). -/
theorem oneColourClash_remains : cor2_three_one ↔ ∀ (rl : View 1 → Option (Fin 1) × Silbot.Action)
    (o : View 1 → Finset (List (ZMod 6))), ¬ Free rl → ∃ w : World, w.Admitted ∧ ¬ Solves .proximity (alg rl o) w := by
  constructor
  · intro h rl o _
    exact h (alg rl o) rfl
  · rintro h ⟨n, rl, o⟩ hP
    obtain rfl : n = 0 := Nat.succ_injective hP
    by_cases hf : Free rl
    · obtain ⟨b, -, h1⟩ := oneColourTwo_straight rl hf o field field_proper start_row (i := 1) (d := 0) (by decide)
        (by decide) 1 fun y hy => field_ball hy (by decide)
      exact ⟨_, h1⟩
    · exact h rl o hf

end MobilityMatters.Survey.BlackHoleSearchAmoebots
