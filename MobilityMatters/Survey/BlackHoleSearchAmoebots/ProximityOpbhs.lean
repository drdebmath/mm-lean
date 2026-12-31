module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.ParticleModel

@[expose] public section

/-!
# Algorithm OPBHS as printed: it loops on an admitted instance ([DiLuna2026Proximity], Theorem 5)

Hub task #6802 (Step-1 contract and coordinator ruling of 23 Dec 2026). Model: `model_proximity` of
`ParticleModel.lean`, unchanged, with its declared restrictions. Source: arXiv 2611.12170v1; pages are
PDF pages, and the tables were read in the author TeX as well.

Theorem 5 (p. 21): "OPBHS solves the PBHS problem for each solvable configuration C with 3 particles
that share a common chirality, and 2 colors, in at most Θ(n) epochs". The number `18n` is not in the
statement. It is a count at the end of the proof (p. 22): 6 epochs per node, 3 visits.

| Source | Lean name | Status |
|---|---|---|
| Tables II-VI, the algorithm OPBHS | `Opbhs.table`, `opbhs` | DEFINED, for every completion of the entries the tables leave open |
| Theorem 5, for the printed tables | `opbhs_not_solves`, `theorem5_printed_false` | NEGATION PROVED, for every completion |
| the bound `18N` (proof of Theorem 5, p. 22), for the printed tables | `opbhs_no_bound` | NEGATION PROVED: no number of epochs is a bound on `loopWorld` |
| row `obligation_DiLuna2026Proximity_proximity_0` | `rowProximity0` | STATED ONLY, not refuted |
| the row with the bound `18N` | `bound18N` | STATED ONLY, not refuted |
| an admitted instance | `loopWorld_admitted`; also `near_admitted` | PROVED |
| a solver of one instance | `fitted_solves` (`ParticleModel.lean`; fitted to the world `near`) | PROVED there |
| a failing algorithm | `opbhs_not_solves` | PROVED |

**Why the row is only stated.** It asks for some algorithm with at most two colours that solves every
admitted instance. The printed OPBHS is not one, and no other is known to us. The failure of one
algorithm does not refute the row. No repaired rule is presented here as OPBHS.

## The loop

`loopWorld` is the rhombus with seven nodes per side and the black hole in the corner `(0,0)`; the
particles start at `(6,3)`, `(5,3)`, `(4,3)`. The run is `roundRobin`: each particle in turn looks and
moves at once, and the three frames are equal and fixed. After two rounds the configuration repeats
every 49 rounds (147 activations), and only nodes of the rows `y = 2` and `y = 3` are entered
(`opbhs_loops`; the period is checked by kernel evaluation in `Opbhs.loop_period`).

The reason is one missing colour change. At the end `x = 6` the head H turns clockwise into row 2 and
the three particles form a Δ. When the head has gone on to `(5,2)`, the central particle at `(6,2)` is
at the boundary and the head is not, so `a₂` ends in its last "else": expand, no colour. The central
particle stays B, and at `x = 0` the head turns clockwise again, back into row 3. The text (p. 8) says
that the central particle becomes H after a clockwise turn, and the proof of Theorem 5 (pp. 21-22) uses
turns that alternate; the tables do not produce this.

## The open entries, and why the loop does not depend on them

The tables do not determine the action in some views. `Opbhs.table` is `none` there, and `opbhs F`
then follows `F.fill`, an arbitrary function of the view. The tables also print no output rule;
`F.out` is arbitrary. All results hold for every `F`. The open entries are:

* `a₁`, no Δ: which neighbour is `q` if none or both are at the boundary;
* `a₂`: `q` at the boundary and off the axis, `p` not at the boundary; the node between `q` and `r` not
  empty;
* `a₅`: both others expanded toward `p`; several `w`; no `y`, more than two, or two on one side of the
  axis; `z` not empty or not determined; `|N(r,BOU)|` when `p` cannot see enough of it;
* `a₆`: what "else if" attaches to when the particle in the corner is not `p`; no `x` or several.

The computation fails at an open entry (`Opbhs.act`), so `Opbhs.reach_loop` and `Opbhs.loop_period`
prove that the run meets none. The entries used, with activations counted from 0 (0 to 5
come before the period, 6 to 152 are one period):

| Entry | Condition met | Result | Activations, for example |
|---|---|---|---|
| `a₁`, no Δ | exactly one neighbour at the boundary | expand toward it | 1 (before the period only) |
| `a₄`, no Δ | `q` expanded toward `r` | B, expand toward `q` | 2, 22, 34, 104, 149 |
| `a₅`, `x` BOU, on one axis | two nodes `y`, `q` is B | H, expand to the clockwise `y` | 3, 84, 150 |
| `a₁`, Δ | `p` and `q` at the boundary, `r` clockwise and not | H, expand parallel to `(q,r)` | 9, 93 |
| `a₂`, off the axis | `p`, `q` not at the boundary, `r` at it | expand between `q` and `r` | 14, 97 |
| `a₂`, last "else", off the axis | `p` at the boundary, `q` not | expand toward `q`, no colour | 20, 103 |
| `a₂`, last "else", on the axis | | expand toward `q`, no colour | 32, 112, 148 |
| `a₅`, `x` not BOU | on one axis | H, expand to `x` | 36, 114 |
| `a₅`, `x` not BOU | `q`, `r` at the boundary, `p` not | H, expand to `x` | 24, 105 |
| `a₃` | `q` is H, `r` is B, the rotation is clockwise | nothing | 92 |
| `final` | one particle in range | nothing | 30, 78 |
| no action applies | `p` is an end of the line and nothing is expanded, or the expansion it sees is toward neither `p` nor the third particle | nothing | 10, 13, 90, 111 |

## Correction to the notes of task #6802

The notes give the start `(3,3)`, `(2,3)`, `(1,3)`. Its first expansion does meet an open entry (`a₁`,
no neighbour at the boundary). The start used here enters the same loop without it.

## Readings of the tables

* Δ means that the three particles are mutually adjacent. EMPTY includes the black hole.
* `|N(r,BOU)|` for `r` at distance two is counted in the view of `p`. If `p` sees a boundary node next
  to `r`, then `r` is at the boundary; if it sees none and cannot see all neighbours of `r`, the entry
  is open wherever the answer matters.
* In `a₂`, `r` may be contracted or expanded, since the action itself has a case "`r` is EXPANDED".
* A particle to which no printed action applies stays as it is.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace Opbhs

/-! ## Reading a view

Positions are displacements from the active particle `p`, in its own labels, so `p` is at `0`. -/

/-- What `p` reads at displacement `x`, or `none` if `x` is out of its two-hop range. -/
def read (v : View 2) (x : Node) : Option (Cell 2) :=
  if x = 0 then some .self
  else match dirs.find? fun d => decide (x = dirVec d) with
    | some d => some (v.near d)
    | none =>
      match (dirs.flatMap fun d => dirs.map fun e => (d, e)).find?
          fun f => decide (x = dirVec f.1 + dirVec f.2) with
      | some f => some (v.far f.1 f.2)
      | none => none

/-- The 18 displacements within two hops. -/
def range : List Node :=
  [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1), (2, 0), (1, 1), (0, 2), (-1, 2), (-2, 2),
    (-2, 1), (-2, 0), (-1, -1), (0, -2), (1, -2), (2, -2), (2, -1)]

/-- Another particle in range: its node, its colour, and `none` if it is contracted. For an expanded
particle `tail = some t`, where `t` is the direction of its expansion if the target is in range. -/
structure Seen where
  pos : Node
  col : Fin 2
  tail : Option (Option (ZMod 6))

/-- The other particles in range. -/
def seen (v : View 2) : List Seen := range.filterMap fun x =>
  match read v x with
  | some (.contracted k) => some ⟨x, k, none⟩
  | some (.expanded k t) => some ⟨x, k, some t⟩
  | _ => none

/-- `|N(x,BOU)|`, as far as `p` sees it. It is the true number if `x` is `p` or a neighbour. -/
def bou (v : View 2) (x : Node) : ℕ :=
  (dirs.filter fun d => decide (read v (x + dirVec d) = some .boundary)).length

/-- Some neighbour of `x` is out of the range of `p`. -/
def hidden (v : View 2) (x : Node) : Bool := dirs.any fun d => (read v (x + dirVec d)).isNone

/-- The direction of a displacement of length one. -/
def dir (x : Node) : Option (ZMod 6) := dirs.find? fun d => decide (x = dirVec d)

/-- The particle is expanded. -/
def Seen.exp (s : Seen) : Bool := s.tail.isSome

/-- The particle is expanded toward `x`. -/
def Seen.toward (s : Seen) (x : Node) : Bool :=
  match s.tail with
  | some (some d) => decide (s.pos + dirVec d = x)
  | _ => false

/-! ## The printed tables

Colour `0` is B and colour `1` is H. Directions increase counterclockwise. In a Δ, the neighbour `q`
of `p` is the clockwise one exactly if its direction is one more than that of the other neighbour. -/

/-- An entry of the tables: the new colour (`none`: no colour is printed) and stay or expand. The
value `none` means that the tables do not determine the action. -/
abbrev Entry := Option (Option (Fin 2) × Silbot.Action)

/-- No action. -/
def idle : Entry := some (none, .stay)
/-- "`p` expands", with no colour printed. -/
def keep (d : ZMod 6) : Entry := some (none, .expand d)
/-- "`p` colors itself `k` and expands". -/
def go (k : Fin 2) (d : ZMod 6) : Entry := some (some k, .expand d)

/-- The empty neighbours `x` of `p` with `|N(x,BOU)| ≥ m`. -/
def emptyBou (v : View 2) (m : ℕ) : List (ZMod 6) :=
  dirs.filter fun d => decide (v.near d = .empty ∧ m ≤ bou v (dirVec d))

/-- Action `a₁` (Table III): both neighbours are contracted and B. OPEN: without a Δ, which neighbour
is `q` if none or both of them are at the boundary; `x` not empty. -/
def a1 (v : View 2) (Δ : Bool) (a b : Seen) (da db : ZMod 6) : Entry :=
  if Δ then
    if 1 ≤ bou v 0 ∨ 1 ≤ bou v a.pos ∨ 1 ≤ bou v b.pos then
      if bou v 0 = 0 then idle
      else
        let r := if da = db + 1 then a else b
        let q := if da = db + 1 then b else a
        if bou v r.pos = 0 ∧ 1 ≤ bou v q.pos then
          match dir (r.pos - q.pos) with
          | some d => if v.near d = .empty then go 1 d else none
          | none => none
        else if bou v r.pos = 0 ∧ bou v q.pos = 0 then some (some 1, .stay)
        else idle
    else if range.any fun x => decide (read v x = some .boundary) then some (some 1, .stay)
    else idle
  else if 1 ≤ bou v a.pos ∧ bou v b.pos = 0 then keep da
  else if 1 ≤ bou v b.pos ∧ bou v a.pos = 0 then keep db
  else none

/-- Action `a₂` (Table III): `q` is contracted and H, `r` is B. The axis from `r` to `p` has direction
`dr + 3`. OPEN: `q` at the boundary, off the axis, and `p` not at the boundary (the scope of the last
"`p` expands" is given by the indentation only); the node between `q` and `r` not empty. -/
def a2 (v : View 2) (Δ : Bool) (q r : Seen) (dq dr : ZMod 6) : Entry :=
  if Δ then
    if r.toward 0 then keep dq else if dq = dr + 1 then idle else keep dq
  else if dq = dr + 3 then keep dq
  else
    let c : Fin 2 := if dq = dr + 2 then 1 else 0
    if 1 ≤ bou v q.pos then
      if 1 ≤ bou v 0 then go c dq else none
    else if bou v 0 = 0 then
      if 1 ≤ bou v r.pos then
        let x := if dq = dr + 2 then dr + 1 else dr + 5
        if v.near x = .empty then keep x else none
      else go c dq
    else keep dq

/-- Action `a₃` (Table IV), in a Δ with exactly two particles at the boundary. -/
def a3 (v : View 2) (a b : Seen) (da db : ZMod 6) : Entry :=
  if bou v 0 = 0 then idle
  else if a.col = 1 ∧ b.col = 0 then
    if da = db + 4 ∨ da = db + 5 then go 0 da else idle
  else if b.col = 1 ∧ a.col = 0 then
    if db = da + 4 ∨ db = da + 5 then go 0 db else idle
  else if 1 ≤ bou v a.pos then keep da
  else keep db

/-- Action `a₄` (Table IV): the neighbour `q` is expanded toward `r`. -/
def a4 (v : View 2) (Δ : Bool) (q r : Seen) (dq : ZMod 6) : Entry :=
  match Δ, dir r.pos with
  | true, some dr =>
    if dq = dr + 1 then idle
    else if bou v 0 = 0 ∧ bou v q.pos = 0 ∧ bou v r.pos = 0 then go 0 dr
    else go 0 dq
  | _, _ => go 0 dq

/-- The node `z` of `a₅`: opposite to the expansion of `r`. OPEN: `z` not empty, or the direction of
`r` not visible. -/
def a5z (v : View 2) (r : Seen) : Entry :=
  match r.tail with
  | some (some t) => if v.near (t + 3) = .empty then go 1 (t + 3) else none
  | _ => none

/-- Action `a₅` (Table V): both others are expanded, `q` toward `p`. OPEN: several nodes `w`; no node
`y`, more than two, or two on the same side of the axis; and `|N(r,BOU)|` if `p` sees no boundary
node next to `r` and does not see all neighbours of `r`. -/
def a5 (v : View 2) (q r : Seen) (dq : ZMod 6) : Entry :=
  let d := dq + 3
  let aligned : Bool := decide (r.pos.1 * q.pos.2 = r.pos.2 * q.pos.1)
  if v.near d = .boundary then
    if aligned then
      match emptyBou v 1 with
      | [] => none
      | [y] => go 1 y
      | [y, y'] =>
        match [y, y'].filter fun e =>
            decide (e = d + 5 ∨ e = d + 4) == decide (q.col = 0) with
        | [e] => go 1 e
        | _ => none
      | _ => none
    else match emptyBou v 4 with
      | [] => a5z v r
      | [w] => go 1 w
      | _ => none
  else if aligned then go 1 d
  else if 1 ≤ bou v 0 then a5z v r
  else if bou v r.pos = 0 ∧ hidden v r.pos then none
  else if (1 ≤ bou v q.pos ∧ 1 ≤ bou v r.pos) ∨ (bou v q.pos = 0 ∧ bou v r.pos = 0) then go 1 d
  else a5z v r

/-- Action `a₆` (Table V), in a Δ with all three particles at the boundary. OPEN: what the two "else
if" attach to when the particle in the corner is not `p`; no node `x`, or several. -/
def a6 (v : View 2) (a b : Seen) (da db : ZMod 6) : Entry :=
  let P := bou v 0
  let A := bou v a.pos
  let B := bou v b.pos
  if A < P ∧ B < P then go 0 (if da = db + 1 then da else db)
  else if (a.exp ∧ b.exp) ∨ a.toward 0 ∨ b.toward 0 then
    if (P < A ∧ B < A) ∨ (P < B ∧ A < B) then none
    else if a.exp ∧ b.exp then
      match emptyBou v 1 with
      | [x] => go 1 x
      | _ => none
    else if a.toward 0 then go 0 db else go 0 da
  else idle

/-- **The printed tables of OPBHS** ([DiLuna2026Proximity], Tables II-VI): the tasks are tested from
`T₇` down to `T₁`, as in the definition of the predicates `P_i`. The value is `none` exactly where the
tables leave the action open. -/
def table (v : View 2) : Entry :=
  match seen v with
  | [a, b] =>
    match dir a.pos, dir b.pos with
    | some da, some db =>
      let Δ := (dir (b.pos - a.pos)).isSome
      let n := (if 1 ≤ bou v 0 then 1 else 0) + (if 1 ≤ bou v a.pos then 1 else 0) +
        (if 1 ≤ bou v b.pos then 1 else 0)
      if Δ ∧ n = 3 then a6 v a b da db
      else if a.exp ∧ b.exp ∧ a.toward 0 ∧ b.toward 0 then none
      else if a.exp ∧ b.exp ∧ a.toward 0 then a5 v a b da
      else if a.exp ∧ b.exp ∧ b.toward 0 then a5 v b a db
      else if a.toward b.pos then a4 v Δ a b da
      else if b.toward a.pos then a4 v Δ b a db
      else if Δ ∧ n = 2 ∧ ¬ a.exp ∧ ¬ b.exp ∧ (a.col = 1 ∨ b.col = 1) then a3 v a b da db
      else if ¬ a.exp ∧ a.col = 1 ∧ b.col = 0 then a2 v Δ a b da db
      else if ¬ b.exp ∧ b.col = 1 ∧ a.col = 0 then a2 v Δ b a db da
      else if ¬ a.exp ∧ ¬ b.exp ∧ a.col = 0 ∧ b.col = 0 then a1 v Δ a b da db
      else idle
    | some da, none =>
      if a.exp ∧ b.exp ∧ a.toward 0 then a5 v a b da
      else if a.toward b.pos then a4 v false a b da else idle
    | none, some db =>
      if a.exp ∧ b.exp ∧ b.toward 0 then a5 v b a db
      else if b.toward a.pos then a4 v false b a db else idle
    | none, none => idle
  | _ => idle

end Opbhs

/-- **A completion of the tables**: an action for every view where the tables leave it open, and an
output rule (the tables print none). Both may be anything that depends on the view only. -/
structure Completion where
  fill : View 2 → Option (Fin 2) × Silbot.Action
  out : View 2 → Finset (List (ZMod 6))

/-- **Algorithm OPBHS as printed**, with two colours, under the completion `F`. -/
def opbhs (F : Completion) : Algo := ⟨1, fun v => (Opbhs.table v).getD (F.fill v), F.out⟩

theorem opbhs_colours (F : Completion) : (opbhs F).colours = 2 := rfl

/-- The rhombus with seven nodes per side: 49 nodes. -/
def rhombus7 : Area := ⟨0, 6, 0, 6, 0, 12⟩

/-- **The world on which OPBHS loops**: the black hole is in the corner `(0,0)`, and the particles
start in the row `y = 3`, at `(6,3)`, `(5,3)` and `(4,3)`. -/
def loopWorld : World := ⟨rhombus7, (0, 0), ![(6, 3), (5, 3), (4, 3)]⟩

theorem loopWorld_admitted : loopWorld.Admitted := by
  refine ⟨by decide +kernel, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · have h0 : loopWorld.start 0 ∈ Set.range loopWorld.start := ⟨0, rfl⟩
    have h1 : loopWorld.start 1 ∈ Set.range loopWorld.start := ⟨1, rfl⟩
    have h2 : loopWorld.start 2 ∈ Set.range loopWorld.start := ⟨2, rfl⟩
    have a0 : (induced (Set.range loopWorld.start)).Adj ⟨_, h1⟩ ⟨_, h0⟩ :=
      show lattice.Adj (loopWorld.start 1) (loopWorld.start 0) from ⟨0, by decide⟩
    have a2 : (induced (Set.range loopWorld.start)).Adj ⟨_, h1⟩ ⟨_, h2⟩ :=
      show lattice.Adj (loopWorld.start 1) (loopWorld.start 2) from ⟨3, by decide⟩
    refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨⟨_, h1⟩, ?_⟩
    rintro ⟨_, ⟨i, rfl⟩⟩
    fin_cases i
    · exact a0.reachable
    · exact SimpleGraph.Reachable.refl _
    · exact a2.reachable
  · intro h
    obtain ⟨d, hd⟩ := h 0 2 (by decide)
    revert d
    decide

namespace Opbhs

/-! ## A computable copy of the round-robin run

All three particles are alive. A step fails (`none`) if the tables leave the action open or if the
particle enters the black hole, so a successful computation proves that neither happens. -/

/-- A particle: its node, its target and its colour. -/
structure Part where
  head : Node
  tail : Option Node
  col : Fin 2
  deriving DecidableEq

/-- A configuration of three living particles. -/
structure Trio where
  a : Part
  b : Part
  c : Part
  deriving DecidableEq

/-- The particle `i`. -/
def Trio.get (T : Trio) : Fin 3 → Part
  | 0 => T.a
  | 1 => T.b
  | 2 => T.c

/-- Replace the particle `i`. -/
def Trio.set (T : Trio) (x : Part) : Fin 3 → Trio
  | 0 => ⟨x, T.b, T.c⟩
  | 1 => ⟨T.a, x, T.c⟩
  | 2 => ⟨T.a, T.b, x⟩

theorem Trio.get_set (T : Trio) (x : Part) (i j : Fin 3) :
    (T.set x i).get j = if j = i then x else T.get j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The configuration of the model. -/
def Trio.cfg (T : Trio) : Config 2 :=
  ⟨fun i => ⟨(T.get i).head, (T.get i).tail⟩, fun i => (T.get i).col, fun _ => true⟩

/-- The move of particle `i`, computable. -/
def move (T : Trio) (i : Fin 3) (a : Silbot.Decision) : Silbot.Shape :=
  match (T.get i).tail, a with
  | some w, _ => if ∃ j, (T.get j).head = w then ⟨(T.get i).head, (T.get i).tail⟩ else ⟨w, none⟩
  | none, .stay => ⟨(T.get i).head, (T.get i).tail⟩
  | none, .toward w =>
    if (∃ d, w = (T.get i).head + dirVec d) ∧ ¬ ∃ j,
        ((T.get j).head = (T.get i).head ∧ (T.get j).tail = some w) ∨
        ((T.get j).head = w ∧ (T.get j).tail = some (T.get i).head)
    then ⟨(T.get i).head, some w⟩ else ⟨(T.get i).head, (T.get i).tail⟩

theorem move_eq (T : Trio) (i : Fin 3) (h : T.cfg.alive i = true) (a : Silbot.Decision) :
    Silbot.moveShape T.cfg.living ⟨i, h⟩ a = move T i a := by
  have hocc : ∀ w, Silbot.occupiedAt T.cfg.living w ↔ ∃ j, (T.get j).head = w := fun w =>
    ⟨fun ⟨j, hj⟩ => ⟨j.1, hj⟩, fun ⟨j, hj⟩ => ⟨⟨j, rfl⟩, hj⟩⟩
  have hedge : ∀ x w, Silbot.edgeOccupied T.cfg.living x w ↔ ∃ j,
      ((T.get j).head = x ∧ (T.get j).tail = some w) ∨
      ((T.get j).head = w ∧ (T.get j).tail = some x) := fun x w =>
    ⟨fun ⟨j, hj⟩ => ⟨j.1, hj⟩, fun ⟨j, hj⟩ => ⟨⟨j, rfl⟩, hj⟩⟩
  have hs : T.cfg.living ⟨i, h⟩ = ⟨(T.get i).head, (T.get i).tail⟩ := rfl
  classical
  unfold Silbot.moveShape move
  rw [hs]
  cases ht : (T.get i).tail with
  | some w =>
    exact if_congr (hocc w) rfl rfl
  | none =>
    cases a with
    | stay => rfl
    | toward w =>
      exact if_congr (and_congr Iff.rfl (not_congr (hedge _ w))) rfl rfl

/-- The common frame of the round-robin run. -/
def frame : LocalOrientation := ⟨0, false⟩

/-- What the tables make particle `i` decide. -/
def decide' (T : Trio) (i : Fin 3) : Option (Decided 2) :=
  match (T.get i).tail with
  | some _ => some (none, .stay)
  | none => (table (look rhombus7 T.cfg i frame)).map fun e =>
      (e.1, resolve rhombus7 ⟨(T.get i).head, (T.get i).tail⟩ frame e.2)

theorem decide'_sound {T : Trio} {i : Fin 3} {a : Decided 2} (h : decide' T i = some a)
    (F : Completion) : decision (opbhs F) rhombus7 T.cfg i frame = a := by
  unfold decide' at h
  unfold decision
  have hs : T.cfg.shape i = ⟨(T.get i).head, (T.get i).tail⟩ := rfl
  cases ht : (T.get i).tail with
  | some w =>
    simp only [ht, Option.some.injEq] at h
    rw [hs, ite_eq_right (by simp [ht])]
    exact h
  | none =>
    simp only [ht, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    have hr : (opbhs F).rule (look rhombus7 T.cfg i frame) = e := by
      show (table (look rhombus7 T.cfg i frame)).getD _ = e
      rw [he]; rfl
    rw [ite_eq_left (by rw [hs]; exact ht)]
    rw [hr, hs, ht]
    rfl

/-- One activation of particle `i`: it looks and moves at once. -/
def act (T : Trio) (i : Fin 3) : Option Trio :=
  match decide' T i with
  | none => none
  | some a => if (move T i a.2).head = (0, 0) then none
      else some (T.set ⟨(move T i a.2).head, (move T i a.2).tail, a.1.getD (T.get i).col⟩ i)

theorem act_sound {T T' : Trio} {i : Fin 3} (h : act T i = some T') (F : Completion)
    (ha : T.cfg.alive i = true) :
    T.cfg.act (0, 0) i ha (decision (opbhs F) rhombus7 T.cfg i frame) = T'.cfg := by
  unfold act at h
  cases hd : decide' T i with
  | none => simp [hd] at h
  | some a =>
    rw [decide'_sound hd F]
    simp only [hd] at h
    split_ifs at h with hh
    obtain rfl := Option.some.inj h
    simp only [Config.act, move_eq]
    simp only [Trio.cfg, Config.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> funext j <;> by_cases hj : j = i
    all_goals first
      | (subst hj; simp [Trio.get_set, hh])
      | simp [Trio.get_set, hj]

/-- One round: the particles 0, 1 and 2 are activated in turn. -/
def round (T : Trio) : Option Trio := ((act T 0).bind (act · 1)).bind (act · 2)

/-- `n` rounds. -/
def rounds : ℕ → Trio → Option Trio
  | 0, T => some T
  | n + 1, T => (round T).bind (rounds n)

/-- The state between two activations: nothing is pending. -/
def st (T : Trio) : State 2 := ⟨T.cfg, fun _ => none⟩

theorem states_act (F : Completion) {k : ℕ} {T T' : Trio} {i : Fin 3} (hi : k % 3 = i.val)
    (hs : states (opbhs F) loopWorld roundRobin (2 * k) = st T) (h : act T i = some T') :
    states (opbhs F) loopWorld roundRobin (2 * (k + 1)) = st T' := by
  have t0 : turn (2 * k) = i := Fin.ext (by simp only [turn]; omega)
  have t1 : turn (2 * k + 1) = i := Fin.ext (by simp only [turn]; omega)
  have e0 : roundRobin.ev (2 * k) = .look i := by
    simp only [roundRobin, t0]; rw [ite_eq_left (by omega)]
  have e1 : roundRobin.ev (2 * k + 1) = .move i := by
    simp only [roundRobin, t1]; rw [ite_eq_right (by omega)]
  show ((states (opbhs F) loopWorld roundRobin (2 * k)).step (opbhs F) loopWorld roundRobin.orient
    (roundRobin.ev (2 * k))).step (opbhs F) loopWorld roundRobin.orient
      (roundRobin.ev (2 * k + 1)) = st T'
  rw [hs, e0, e1, step_look (opbhs F) loopWorld roundRobin.orient (s := st T) (i := i) rfl rfl]
  rw [step_move (opbhs F) loopWorld roundRobin.orient (i := i)
    (a := decision (opbhs F) rhombus7 T.cfg i frame) rfl (Function.update_self ..)]
  have := act_sound h F rfl
  refine (congrArg₂ State.mk this ?_)
  funext j
  by_cases hj : j = i
  · subst hj; exact Function.update_self ..
  · exact (Function.update_of_ne hj ..).trans (Function.update_of_ne hj ..)

theorem states_round (F : Completion) {m : ℕ} {T T' : Trio}
    (hs : states (opbhs F) loopWorld roundRobin (6 * m) = st T) (h : round T = some T') :
    states (opbhs F) loopWorld roundRobin (6 * (m + 1)) = st T' := by
  simp only [round, Option.bind_eq_some_iff] at h
  obtain ⟨U, ⟨V, h0, h1⟩, h2⟩ := h
  have e : 6 * m = 2 * (3 * m) := by ring
  rw [e] at hs
  have s1 := states_act F (i := 0) (by change 3 * m % 3 = 0; omega) hs h0
  have s2 := states_act F (i := 1) (by change (3 * m + 1) % 3 = 1; omega) s1 h1
  have s3 := states_act F (i := 2) (by change (3 * m + 1 + 1) % 3 = 2; omega) s2 h2
  rw [show 6 * (m + 1) = 2 * (3 * m + 1 + 1 + 1) by ring]
  exact s3

theorem states_rounds (F : Completion) (n : ℕ) : ∀ {m : ℕ} {T T' : Trio},
    states (opbhs F) loopWorld roundRobin (6 * m) = st T → rounds n T = some T' →
    states (opbhs F) loopWorld roundRobin (6 * (m + n)) = st T' := by
  induction n with
  | zero =>
    intro m T T' hs h
    obtain rfl := Option.some.inj h
    exact hs
  | succ n ih =>
    intro m T T' hs h
    obtain ⟨U, h0, h1⟩ := Option.bind_eq_some_iff.1 h
    have := ih (states_round F hs h0) h1
    rwa [show m + 1 + n = m + (n + 1) by ring] at this

/-! ## The period -/

/-- The start. -/
def start : Trio := ⟨⟨(6, 3), none, 0⟩, ⟨(5, 3), none, 0⟩, ⟨(4, 3), none, 0⟩⟩

/-- The configuration after two rounds. It comes back every 49 rounds. -/
def loopA : Trio := ⟨⟨(6, 3), some (6, 2), 1⟩, ⟨(5, 3), some (6, 3), 0⟩, ⟨(4, 3), some (5, 3), 0⟩⟩

/-- The configuration one round after `loopA`. -/
def loopB : Trio := ⟨⟨(6, 2), none, 1⟩, ⟨(6, 3), none, 0⟩, ⟨(5, 3), none, 0⟩⟩

theorem reach_loop : rounds 2 start = some loopA := by decide +kernel

theorem loop_moves : rounds 1 loopA = some loopB := by decide +kernel

/-- **One period**: 49 rounds (147 activations) lead from `loopA` back to `loopA`. No particle enters
the black hole, and no activation meets an open entry of the tables. -/
theorem loop_period : rounds 49 loopA = some loopA := by decide +kernel

theorem states_start (F : Completion) :
    states (opbhs F) loopWorld roundRobin (6 * 0) = st start := by
  have hs : (fun i => (⟨loopWorld.start i, none⟩ : Silbot.Shape)) = start.cfg.shape := by
    funext j; fin_cases j <;> rfl
  have hc : (fun _ => 0 : Fin 3 → Fin 2) = start.cfg.colour := by
    funext j; fin_cases j <;> rfl
  exact congrArg₂ (fun s c => (⟨⟨s, c, fun _ => true⟩, fun _ => none⟩ : State 2)) hs hc

theorem states_loop (F : Completion) (m : ℕ) :
    states (opbhs F) loopWorld roundRobin (6 * (2 + 49 * m)) = st loopA := by
  induction m with
  | zero => exact states_rounds F 2 (states_start F) reach_loop
  | succ m ih => exact states_rounds F 49 ih loop_period

end Opbhs

open Opbhs

/-- **The loop**: from activation 6 on (event 12), the state of the round-robin run on `loopWorld` is
the same after every 147 activations (294 events), and one round later it is a different one. This
holds for every completion of the tables. -/
theorem opbhs_loops (F : Completion) (m : ℕ) :
    states (opbhs F) loopWorld roundRobin (12 + 294 * m) = st loopA ∧
    states (opbhs F) loopWorld roundRobin (12 + 294 * m + 6) = st loopB := by
  have h := states_loop F m
  refine ⟨?_, ?_⟩
  · rw [show 12 + 294 * m = 6 * (2 + 49 * m) by ring]; exact h
  · rw [show 12 + 294 * m + 6 = 6 * (2 + 49 * m + 1) by ring]
    exact states_rounds F 1 h loop_moves

/-- **OPBHS as printed does not solve proximity black hole search on `loopWorld`**, under any
completion of the tables: the configuration changes for ever. -/
theorem opbhs_not_solves (F : Completion) : ¬ Solves .proximity (opbhs F) loopWorld := by
  intro h
  obtain ⟨t, -, hq, -⟩ := h _ (exists_admissible _ _)
  obtain ⟨hA, hB⟩ := opbhs_loops F t
  have e := (hq (12 + 294 * t) (by omega)).trans (hq (12 + 294 * t + 6) (by omega)).symm
  rw [hA, hB] at e
  have e' : ((6, 3) : Node) = (6, 2) := congrArg (fun c : Config 2 => (c.shape 0).head) e
  exact absurd e' (by decide)

/-- **No number of epochs bounds the printed tables on `loopWorld`**, so in particular not `18N`. -/
theorem opbhs_no_bound (F : Completion) (b : ℕ) :
    ¬ UniformBound .proximity (opbhs F) loopWorld b :=
  fun h => opbhs_not_solves F fun r hr => let ⟨t, ht, _⟩ := h r hr; ⟨t, ht⟩

/-- **The statement of Theorem 5 is false for the printed tables**, under every completion: OPBHS does
not solve every admitted instance. This says nothing about other algorithms with two colours. -/
theorem theorem5_printed_false (F : Completion) :
    ¬ ∀ w : World, w.Admitted → Solves .proximity (opbhs F) w :=
  fun h => opbhs_not_solves F (h _ loopWorld_admitted)

/-! ## What stays open: the row and the time bound -/

/-- The row `proximity_0` of the survey at `model_proximity`. STATED ONLY: neither proved nor
refuted. It asks for some algorithm with at most two colours, not for OPBHS. -/
def rowProximity0 : Prop :=
  Claims.black_hole_search_amoebots.obligation_DiLuna2026Proximity_proximity_0
    model_proximity model_proximity_assumptions

/-- The survey's bound for the row: one algorithm with at most two colours that solves every admitted
instance with `N` nodes within `18N` epochs. STATED ONLY: neither proved nor refuted. -/
def bound18N : Prop :=
  ∃ P : Algo, P.colours ≤ 2 ∧
    ∀ w : World, w.Admitted → UniformBound .proximity P w (18 * w.area.nodes.card)

end MobilityMatters.Survey.BlackHoleSearchAmoebots
