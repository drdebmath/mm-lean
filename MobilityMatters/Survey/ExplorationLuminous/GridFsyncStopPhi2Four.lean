module

public import MobilityMatters.Assemble.LuminousGridVariants

@[expose] public section

/-!
# Four oblivious robots, one colour, `φ = 2`, no chirality: terminating grid exploration (FSYNC)

[Nagahama2022Grid] §4.2.4 (PDF p. 12): Algorithm 2 (§4.2.2, p. 11) with the robot of colour `W`
replaced by a tower of two robots of colour `G`.  Stated over the engine of the variant
`grid-fsync-stop-phi2` (`Assemble.LuminousGridVariants`: `GridAlgo2`, `Solves2G`, the range of
`GridWorld`).  Subtask of hub task #697.
-/

/-!
## Status

| Source | Lean name | Status |
|---|---|---|
| [Nagahama2022Grid] §4.2.4 (4 oblivious robots, 1 colour, `φ = 2`, no chirality, FSYNC, terminating exploration of every grid of the range) | `four_one_colour_explores` | PROVED |

The source's construction is informal (rules drawn as pictures); the row is existential, so the
proof exhibits its own algorithm `fourAlgo` of the same kind and proves it on every grid of the
range against every admissible scheduler (every frame that realises the canonical view).

## The algorithm `fourAlgo`

Four robots, one colour (they are oblivious: the light never changes).  Robots `0` and `1` are
singles, robots `2` and `3` start on one node: a tower `T` (a node with count 2).  The formation
is Algorithm 2's: a lead single `L`, a trail single `R` beside it in the row, and the tower `T`
(Algorithm 2's `W`) on the unexplored side of `R`.

* **Pass** (rows `r`, `r + 1`): eastward `R (r,c), L (r,c+1), T (r+1,c)`; westward the mirror
  image.  All three move one step towards `L` per round.
* **Turn** (after an eastward pass, `r + 2 < m`): `R (r,n-2), L (r,n-1), T (r+1,n-2)`;
  `L` and `T` step south: `R (r,n-2), L (r+1,n-1), T (r+2,n-2)`; then `R` steps south and `T`
  east: the westward pass on rows `r + 1`, `r + 2` starts, the singles exchanging roles.  The turn
  after a westward pass is the mirror image.  So pass `r` covers row `r`, its tower covers row
  `r + 1`.
* **End** (the tower on the last row `m - 1`): at the wall `L` steps south, onto the last node
  of that row; the final configuration `R (m-2,n-2), L (m-1,n-1), T (m-1,n-2)` (or its mirror
  image) has only "stay" views.
* **Start** `R (0,0), L (0,1), T (1,0)`; for `n = 2` the transposed start `R (0,0), L (1,0),
  T (0,1)`, so that the single pass runs along the long side.

The rule `f4move` is a table (`f4table`, 86 entries) on the canonical `φ = 2` views, coded in
base 6 (`f4code`); every other view means "stay".  The table was computed from the intended run
on all grids up to `16 × 16`, and it is correct because of the lemmas here, not because of that
computation.  Departures from Algorithm 2: no colours (the `W` robot is the tower, §4.2.4), the
next pass reuses the tower's row, and the end differs (Algorithm 2 ends in a `{G, W}` tower,
which with one colour would be a 3-tower).

## The proof

* `f4nbhd` (locality): the `φ = 2` neighbourhood of a robot is a function `f4wall` of the robots'
  offsets and of the free rows and columns around it, clipped at 2.
* `f4robot`: if `f4good` holds for that pattern (every symmetry realising the canonical view maps
  the rule's move to the same world direction), the robot makes that move under every admissible
  frame.  The `f4good` facts are finite checks by `decide +kernel` on the clipped patterns
  (`f4g_*`, at most 18 patterns each).
* `f4c_*`: one round of each shape (pass, turn, end, final, and the `n = 2` run).  `f4pass`,
  `f4rows`, `f4final`: the run is `f4P` at time `r n + k`, the end `f4F` from time
  `(m-2) n + n - 1` on (`f4strip_*` for `n = 2`).  Coverage: row `a < m - 1` by the singles of
  pass `a`, row `m - 1` by the last tower and the final `L`.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridFsyncStopPhi2Four

open MobilityMatters.Assemble.LuminousGridVariants

/-! ## The algorithm -/

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
/-- The code of a cell: the number of robots on a node (at most 4), `5` for a wall. -/
def f4enc : GCell → ℕ
  | .wall => 5
  | .node l => min (l.headD 0) 4

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
/-- The code of a view: the own node and the twelve offsets in the order `offs`, base 6. -/
def f4code (self : GCell) (V : ℤ × ℤ → GCell) : ℕ :=
  offs.foldr (fun o acc => acc * 6 + f4enc (V o)) (f4enc self)

/-- Look a code up in a table of (code, direction) pairs. -/
def f4find : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | (k, d) :: t, x => if k = x then some d else f4find t x

/-- The rule table: the codes of the canonical views on which a robot moves, with the direction
of the move in the canonical frame (`0` north, `1` east, `2` south, `3` west).  Every other view
means: stay. -/
def f4table : List (ℕ × ℕ) :=
  [(2181549024, 1), (2188275264, 2), (2188359504, 2), (2191618944, 0),
   (2196984384, 1), (2198345184, 3), (2299167504, 3), (2307792384, 0),
   (2309192064, 0), (2309198544, 0), (2484114264, 2), (2490840504, 2),
   (2490846984, 2), (2494190664, 0), (2500910424, 3), (2964248784, 2),
   (3990821184, 3), (3992173994, 0), (3992174244, 2), (3992182884, 0),
   (3992220864, 3), (3992267124, 0), (3993849504, 3), (3995534304, 1),
   (4005604224, 0), (4010969664, 1), (4012330464, 3), (4051793664, 1),
   (4113152784, 3), (4121777664, 0), (4123177344, 0), (4123183824, 0),
   (4123183829, 0), (4294739064, 2), (4294748124, 0), (4294754604, 0),
   (4296414744, 3), (4298099544, 2), (4308175944, 0), (4314895704, 3),
   (4351892004, 1), (4351932144, 3), (4351938624, 3), (4353291434, 0),
   (4353291684, 1), (4353300324, 0), (4353331824, 3), (4353338304, 3),
   (4353338309, 3), (4353384564, 0), (4353525624, 3), (4353526884, 0),
   (4353534684, 0), (4353541164, 0), (4356651744, 2), (4366721664, 3),
   (4415483664, 2), (4424108544, 1), (4425508224, 0), (4425514704, 0),
   (4659216984, 2), (4659223464, 2), (4778234064, 1), (6167603304, 0),
   (6168956329, 1), (6168956364, 2), (6169002984, 0), (6170630544, 2),
   (6170637024, 1), (6180706944, 3), (6228296064, 2), (6229468944, 3),
   (6238093824, 1), (6239493504, 0), (6239499984, 0), (6239499989, 0),
   (6471529134, 0), (6473195784, 2), (6528674124, 1), (6528714264, 0),
   (6528720744, 0), (6530073769, 1), (6530113944, 0), (6530120424, 0),
   (6530309214, 0), (6530315694, 0)]

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
/-- The move of the rule on a view. -/
def f4move (v : GView2 1) : Move :=
  match f4find f4table (f4code v.self v.nbv) with
  | some d => .step ⟨d % 4, Nat.mod_lt _ (by norm_num)⟩
  | none => .stay

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
/-- A configuration: robots `0` and `1` single, robots `2` and `3` the tower. -/
def f4mk (a b t : ℕ × ℕ) : GConfig 1 4 := ![⟨a, 0⟩, ⟨b, 0⟩, ⟨t, 0⟩, ⟨t, 0⟩]

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
/-- **The algorithm**: four robots, one colour; the rule `f4move`; the start is the formation
`R (0,0), L (0,1), T (1,0)` (transposed when `n = 2`). -/
def fourAlgo : GridAlgo2 where
  robots := 4
  colours := 1
  robots_pos := by norm_num
  colours_pos := by norm_num
  rule v := (0, f4move v)
  start m n := if n = 2 then f4mk (0, 0) (1, 0) (0, 1) else f4mk (0, 0) (0, 1) (1, 0)

/-! ## Locality: a view is a wall pattern and the robots' relative offsets -/

/-- The number of robots at the offset `o`, the robots being at the offsets `rel`. -/
def f4cnt (rel : Fin 4 → ℤ × ℤ) (o : ℤ × ℤ) : ℕ :=
  (if rel 0 = o then 1 else 0) + (if rel 1 = o then 1 else 0) + (if rel 2 = o then 1 else 0) +
    (if rel 3 = o then 1 else 0)

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
/-- The view of a robot with `a`, `b`, `c`, `d` free rows/columns to the north, south, west and
east (clipped at 2) and the robots at the offsets `rel`. -/
def f4wall (a b c d : ℕ) (rel : Fin 4 → ℤ × ℤ) : ℤ × ℤ → GCell := fun o =>
  if o ∈ offs then
    (if -(a : ℤ) ≤ o.1 ∧ o.1 ≤ b ∧ -(c : ℤ) ≤ o.2 ∧ o.2 ≤ d then .node [f4cnt rel o] else .wall)
  else .wall

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
/-- The world direction of a move read through the frame `σ`. -/
def f4act (mv : Move) (σ : Dir → Dir) : Option Dir :=
  match mv with
  | .stay => none
  | .step d => some (σ d)

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
/-- **A frame-independent move**: every symmetry that realises the canonical view of `V` turns
the rule's move into the world direction `w` (`none`: stay). -/
def f4good (s : ℕ) (V : ℤ × ℤ → GCell) (w : Option Dir) : Bool :=
  syms.all fun σ => !(offs.all fun o => V (hat σ o) == canon2 V o) ||
    f4act (f4move ⟨0, .node [s], canon2 V⟩) σ == w

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
/-- The node reached from `p` by the world move `w`. -/
def f4dest (m n : ℕ) (p : ℕ × ℕ) : Option Dir → ℕ × ℕ
  | none => p
  | some d => (nbrPos m n p d).getD p

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
/-- The frames of a round are admissible for the configuration `c`. -/
def f4adm (m n : ℕ) (c : GConfig 1 4) (τ : Fin 4 → Dir → Dir) : Prop :=
  ∀ i, τ i ∈ syms ∧ ∀ o ∈ offs,
    nbhd2G m n c (c i).pos (hat (τ i) o) = canon2 (nbhd2G m n c (c i).pos) o

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4content (c : GConfig 1 4) (q : ℕ × ℕ) :
    contentG c q = .node [(if (c 0).pos = q then 1 else 0) + (if (c 1).pos = q then 1 else 0) +
      (if (c 2).pos = q then 1 else 0) + (if (c 3).pos = q then 1 else 0)] := by
  have hcol : ∀ i, (c i).col = 0 := fun i => Subsingleton.elim _ _
  unfold contentG countG
  simp only [List.ofFn_succ, List.ofFn_zero, hcol, and_true, Finset.card_filter,
    Fin.sum_univ_four]

lemma f4offs_bd : ∀ o ∈ offs, -2 ≤ o.1 ∧ o.1 ≤ 2 ∧ -2 ≤ o.2 ∧ o.2 ≤ 2 := by decide

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
/-- **Locality.** -/
lemma f4nbhd (m n : ℕ) (c : GConfig 1 4) (x y : ℕ) (hx : x < m) (hy : y < n)
    (rel : Fin 4 → ℤ × ℤ)
    (hrel : ∀ l, ((c l).pos.1 : ℤ) = x + (rel l).1 ∧ ((c l).pos.2 : ℤ) = y + (rel l).2) :
    nbhd2G m n c (x, y) = f4wall (min x 2) (min (m - 1 - x) 2) (min y 2) (min (n - 1 - y) 2) rel := by
  funext o
  unfold nbhd2G f4wall
  by_cases ho : o ∈ offs
  · obtain ⟨b1, b2, b3, b4⟩ := f4offs_bd o ho
    simp only [ho, ↓reduceIte]
    unfold cellAt
    split_ifs with hin hin'
    · rw [f4content]
      unfold f4cnt
      have key : ∀ l, ((c l).pos = (((x : ℤ) + o.1).toNat, ((y : ℤ) + o.2).toNat)) ↔ rel l = o := by
        intro l
        obtain ⟨h1, h2⟩ := hrel l
        rw [Prod.ext_iff, Prod.ext_iff]
        constructor <;> intro h <;> omega
      simp only [key]
    · exfalso; omega
    · exfalso; omega
    · rfl
  · simp only [ho, ↓reduceIte]

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
/-- **One robot's round**: its move is the one `f4good` certifies, whatever admissible frame. -/
lemma f4robot (m n : ℕ) (c : GConfig 1 4) (j : Fin 4) (σ : Dir → Dir) (x y : ℕ)
    (hpos : (c j).pos = (x, y))
    (hσ : σ ∈ syms ∧ ∀ o ∈ offs,
      nbhd2G m n c (c j).pos (hat σ o) = canon2 (nbhd2G m n c (c j).pos) o)
    (hx : x < m) (hy : y < n) (rel : Fin 4 → ℤ × ℤ)
    (hrel : ∀ l, ((c l).pos.1 : ℤ) = x + (rel l).1 ∧ ((c l).pos.2 : ℤ) = y + (rel l).2)
    (w : Option Dir)
    (hg : f4good (f4cnt rel (0, 0))
      (f4wall (min x 2) (min (m - 1 - x) 2) (min y 2) (min (n - 1 - y) 2) rel) w = true) :
    moveG m n (c j).pos (fourAlgo.rule (view2 m n c j)) σ = ⟨f4dest m n (x, y) w, (0 : Fin 1)⟩ := by
  have hV := f4nbhd m n c x y hx hy rel hrel
  have hS : contentG c (x, y) = .node [f4cnt rel (0, 0)] := by
    rw [f4content]; unfold f4cnt
    have key : ∀ l, (c l).pos = (x, y) ↔ rel l = (0, 0) := by
      intro l
      obtain ⟨h1, h2⟩ := hrel l
      rw [Prod.ext_iff, Prod.ext_iff]
      constructor <;> intro h <;> simp only at h ⊢ <;> omega
    simp only [key]
  have hview : view2 m n c j = ⟨0, .node [f4cnt rel (0, 0)],
      canon2 (f4wall (min x 2) (min (m - 1 - x) 2) (min y 2) (min (n - 1 - y) 2) rel)⟩ := by
    unfold view2
    rw [hpos, hV, hS, Subsingleton.elim (c j).col 0]
  rw [hpos] at hσ ⊢
  rw [hV] at hσ
  show moveG m n (x, y) ((0 : Fin 1), f4move (view2 m n c j)) σ = _
  rw [hview]
  unfold f4good at hg
  rw [List.all_eq_true] at hg
  have h1 := hg σ hσ.1
  have hadm : (offs.all fun o =>
      f4wall (min x 2) (min (m - 1 - x) 2) (min y 2) (min (n - 1 - y) 2) rel (hat σ o) ==
        canon2 (f4wall (min x 2) (min (m - 1 - x) 2) (min y 2) (min (n - 1 - y) 2) rel) o) = true := by
    rw [List.all_eq_true]
    intro o ho
    exact beq_iff_eq.mpr (hσ.2 o ho)
  rw [hadm, Bool.not_true, Bool.false_or, beq_iff_eq] at h1
  revert h1
  unfold moveG
  cases f4move _ with
  | stay => intro h1; simp only [f4act] at h1; subst h1; rfl
  | step d =>
    intro h1
    simp only [f4act] at h1
    subst h1
    simp only [f4dest]
    cases nbrPos m n (x, y) (σ d) <;> rfl

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4dE (m n x y : ℕ) (hx : x < m) (h : y + 1 < n) : f4dest m n (x, y) (some 1) = (x, y + 1) := by
  simp [f4dest, nbrPos, hx, h]

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4dW (m n x y : ℕ) (hx : x < m) (h : 0 < y) (hy : y < n) :
    f4dest m n (x, y) (some 3) = (x, y - 1) := by
  have : y ≠ 0 := by omega
  simp [f4dest, nbrPos, hx, this, show y - 1 < n by omega]

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4dS (m n x y : ℕ) (h : x + 1 < m) (hy : y < n) : f4dest m n (x, y) (some 2) = (x + 1, y) := by
  simp [f4dest, nbrPos, h, hy]

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4dN (m n x y : ℕ) : f4dest m n (x, y) none = (x, y) := rfl

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4botEq (a b c d : ℕ) (h1 : a = c) (h2 : b = d) :
    (⟨(a, b), 0⟩ : GBot 1) = ⟨(c, d), 0⟩ := by subst h1 h2; rfl

/-! ## The rounds of the run, one lemma per shape -/

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_aE_0 : ∀ a ∈ [0, 2], ∀ b ∈ [1, 2], ∀ c ∈ [0, 1, 2], ∀ d ∈ [2],
    f4good (f4cnt ![(0, 0), (0, 1), (1, 0), (1, 0)] (0, 0)) (f4wall a b c d ![(0, 0), (0, 1), (1, 0), (1, 0)]) (some 1) = true := by
  decide +kernel

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_aE_1 : ∀ a ∈ [0, 2], ∀ b ∈ [1, 2], ∀ c ∈ [1, 2], ∀ d ∈ [1, 2],
    f4good (f4cnt ![(0, -1), (0, 0), (1, -1), (1, -1)] (0, 0)) (f4wall a b c d ![(0, -1), (0, 0), (1, -1), (1, -1)]) (some 1) = true := by
  decide +kernel

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_aE_2 : ∀ a ∈ [1, 2], ∀ b ∈ [0, 1, 2], ∀ c ∈ [0, 1, 2], ∀ d ∈ [2],
    f4good (f4cnt ![(-1, 0), (-1, 1), (0, 0), (0, 0)] (0, 0)) (f4wall a b c d ![(-1, 0), (-1, 1), (0, 0), (0, 0)]) (some 1) = true := by
  decide +kernel

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4c_aE (m n r k : ℕ) (hr : r % 2 = 0) (h1 : r + 2 ≤ m) (h2 : k + 3 ≤ n) (τ : Fin 4 → Dir → Dir)
    (hτ : f4adm m n (f4mk (r, k) (r, k + 1) (r + 1, k)) τ) :
    step2G fourAlgo m n τ (f4mk (r, k) (r, k + 1) (r + 1, k)) = f4mk (r, k + 1) (r, k + 1 + 1) (r + 1, k + 1) := by
  funext i
  fin_cases i
  · exact (f4robot m n _ 0 _ (r) (k) rfl (hτ 0) (by omega) (by omega) ![(0, 0), (0, 1), (1, 0), (1, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) (some 1)
      (f4g_aE_0 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dE m n (r) (k) (by omega) (by omega)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 1 _ (r) (k + 1) rfl (hτ 1) (by omega) (by omega) ![(0, -1), (0, 0), (1, -1), (1, -1)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) (some 1)
      (f4g_aE_1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dE m n (r) (k + 1) (by omega) (by omega)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 2 _ (r + 1) (k) rfl (hτ 2) (by omega) (by omega) ![(-1, 0), (-1, 1), (0, 0), (0, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) (some 1)
      (f4g_aE_2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dE m n (r + 1) (k) (by omega) (by omega)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 3 _ (r + 1) (k) rfl (hτ 3) (by omega) (by omega) ![(-1, 0), (-1, 1), (0, 0), (0, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) (some 1)
      (f4g_aE_2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dE m n (r + 1) (k) (by omega) (by omega)]; exact f4botEq _ _ _ _ (by omega) (by omega))

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_aO_0 : ∀ a ∈ [1, 2], ∀ b ∈ [1, 2], ∀ c ∈ [1, 2], ∀ d ∈ [1, 2],
    f4good (f4cnt ![(0, 0), (0, 1), (1, 1), (1, 1)] (0, 0)) (f4wall a b c d ![(0, 0), (0, 1), (1, 1), (1, 1)]) (some 3) = true := by
  decide +kernel

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_aO_1 : ∀ a ∈ [1, 2], ∀ b ∈ [1, 2], ∀ c ∈ [2], ∀ d ∈ [0, 1, 2],
    f4good (f4cnt ![(0, -1), (0, 0), (1, 0), (1, 0)] (0, 0)) (f4wall a b c d ![(0, -1), (0, 0), (1, 0), (1, 0)]) (some 3) = true := by
  decide +kernel

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_aO_2 : ∀ a ∈ [2], ∀ b ∈ [0, 1, 2], ∀ c ∈ [2], ∀ d ∈ [0, 1, 2],
    f4good (f4cnt ![(-1, -1), (-1, 0), (0, 0), (0, 0)] (0, 0)) (f4wall a b c d ![(-1, -1), (-1, 0), (0, 0), (0, 0)]) (some 3) = true := by
  decide +kernel

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4c_aO (m n r k : ℕ) (hr : r % 2 = 1) (h1 : r + 2 ≤ m) (h2 : k + 3 ≤ n) (τ : Fin 4 → Dir → Dir)
    (hτ : f4adm m n (f4mk (r, n - 2 - k) (r, n - 1 - k) (r + 1, n - 1 - k)) τ) :
    step2G fourAlgo m n τ (f4mk (r, n - 2 - k) (r, n - 1 - k) (r + 1, n - 1 - k)) = f4mk (r, n - 2 - (k + 1)) (r, n - 1 - (k + 1)) (r + 1, n - 1 - (k + 1)) := by
  funext i
  fin_cases i
  · exact (f4robot m n _ 0 _ (r) (n - 2 - k) rfl (hτ 0) (by omega) (by omega) ![(0, 0), (0, 1), (1, 1), (1, 1)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) (some 3)
      (f4g_aO_0 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dW m n (r) (n - 2 - k) (by omega) (by omega) (by omega)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 1 _ (r) (n - 1 - k) rfl (hτ 1) (by omega) (by omega) ![(0, -1), (0, 0), (1, 0), (1, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) (some 3)
      (f4g_aO_1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dW m n (r) (n - 1 - k) (by omega) (by omega) (by omega)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 2 _ (r + 1) (n - 1 - k) rfl (hτ 2) (by omega) (by omega) ![(-1, -1), (-1, 0), (0, 0), (0, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) (some 3)
      (f4g_aO_2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dW m n (r + 1) (n - 1 - k) (by omega) (by omega) (by omega)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 3 _ (r + 1) (n - 1 - k) rfl (hτ 3) (by omega) (by omega) ![(-1, -1), (-1, 0), (0, 0), (0, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) (some 3)
      (f4g_aO_2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dW m n (r + 1) (n - 1 - k) (by omega) (by omega) (by omega)]; exact f4botEq _ _ _ _ (by omega) (by omega))

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_bE_0 : ∀ a ∈ [0, 2], ∀ b ∈ [2], ∀ c ∈ [1, 2], ∀ d ∈ [1],
    f4good (f4cnt ![(0, 0), (0, 1), (1, 0), (1, 0)] (0, 0)) (f4wall a b c d ![(0, 0), (0, 1), (1, 0), (1, 0)]) none = true := by
  decide +kernel

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_bE_1 : ∀ a ∈ [0, 2], ∀ b ∈ [2], ∀ c ∈ [2], ∀ d ∈ [0],
    f4good (f4cnt ![(0, -1), (0, 0), (1, -1), (1, -1)] (0, 0)) (f4wall a b c d ![(0, -1), (0, 0), (1, -1), (1, -1)]) (some 2) = true := by
  decide +kernel

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_bE_2 : ∀ a ∈ [1, 2], ∀ b ∈ [1, 2], ∀ c ∈ [1, 2], ∀ d ∈ [1],
    f4good (f4cnt ![(-1, 0), (-1, 1), (0, 0), (0, 0)] (0, 0)) (f4wall a b c d ![(-1, 0), (-1, 1), (0, 0), (0, 0)]) (some 2) = true := by
  decide +kernel

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4c_bE (m n r : ℕ) (hr : r % 2 = 0) (h1 : r + 3 ≤ m) (h2 : 3 ≤ n) (τ : Fin 4 → Dir → Dir)
    (hτ : f4adm m n (f4mk (r, n - 2) (r, n - 2 + 1) (r + 1, n - 2)) τ) :
    step2G fourAlgo m n τ (f4mk (r, n - 2) (r, n - 2 + 1) (r + 1, n - 2)) = f4mk (r, n - 2) (r + 1, n - 1) (r + 2, n - 2) := by
  funext i
  fin_cases i
  · exact (f4robot m n _ 0 _ (r) (n - 2) rfl (hτ 0) (by omega) (by omega) ![(0, 0), (0, 1), (1, 0), (1, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) none
      (f4g_bE_0 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dN m n (r) (n - 2)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 1 _ (r) (n - 2 + 1) rfl (hτ 1) (by omega) (by omega) ![(0, -1), (0, 0), (1, -1), (1, -1)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) (some 2)
      (f4g_bE_1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dS m n (r) (n - 2 + 1) (by omega) (by omega)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 2 _ (r + 1) (n - 2) rfl (hτ 2) (by omega) (by omega) ![(-1, 0), (-1, 1), (0, 0), (0, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) (some 2)
      (f4g_bE_2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dS m n (r + 1) (n - 2) (by omega) (by omega)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 3 _ (r + 1) (n - 2) rfl (hτ 3) (by omega) (by omega) ![(-1, 0), (-1, 1), (0, 0), (0, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) (some 2)
      (f4g_bE_2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dS m n (r + 1) (n - 2) (by omega) (by omega)]; exact f4botEq _ _ _ _ (by omega) (by omega))

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_bO_0 : ∀ a ∈ [1, 2], ∀ b ∈ [2], ∀ c ∈ [0], ∀ d ∈ [2],
    f4good (f4cnt ![(0, 0), (0, 1), (1, 1), (1, 1)] (0, 0)) (f4wall a b c d ![(0, 0), (0, 1), (1, 1), (1, 1)]) (some 2) = true := by
  decide +kernel

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_bO_1 : ∀ a ∈ [1, 2], ∀ b ∈ [2], ∀ c ∈ [1], ∀ d ∈ [1, 2],
    f4good (f4cnt ![(0, -1), (0, 0), (1, 0), (1, 0)] (0, 0)) (f4wall a b c d ![(0, -1), (0, 0), (1, 0), (1, 0)]) none = true := by
  decide +kernel

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_bO_2 : ∀ a ∈ [2], ∀ b ∈ [1, 2], ∀ c ∈ [1], ∀ d ∈ [1, 2],
    f4good (f4cnt ![(-1, -1), (-1, 0), (0, 0), (0, 0)] (0, 0)) (f4wall a b c d ![(-1, -1), (-1, 0), (0, 0), (0, 0)]) (some 2) = true := by
  decide +kernel

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4c_bO (m n r : ℕ) (hr : r % 2 = 1) (h1 : r + 3 ≤ m) (h2 : 3 ≤ n) (τ : Fin 4 → Dir → Dir)
    (hτ : f4adm m n (f4mk (r, n - 2 - (n - 2)) (r, n - 1 - (n - 2)) (r + 1, n - 1 - (n - 2))) τ) :
    step2G fourAlgo m n τ (f4mk (r, n - 2 - (n - 2)) (r, n - 1 - (n - 2)) (r + 1, n - 1 - (n - 2))) = f4mk (r + 1, 0) (r, 1) (r + 2, 1) := by
  funext i
  fin_cases i
  · exact (f4robot m n _ 0 _ (r) (n - 2 - (n - 2)) rfl (hτ 0) (by omega) (by omega) ![(0, 0), (0, 1), (1, 1), (1, 1)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) (some 2)
      (f4g_bO_0 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dS m n (r) (n - 2 - (n - 2)) (by omega) (by omega)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 1 _ (r) (n - 1 - (n - 2)) rfl (hτ 1) (by omega) (by omega) ![(0, -1), (0, 0), (1, 0), (1, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) none
      (f4g_bO_1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dN m n (r) (n - 1 - (n - 2))]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 2 _ (r + 1) (n - 1 - (n - 2)) rfl (hτ 2) (by omega) (by omega) ![(-1, -1), (-1, 0), (0, 0), (0, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) (some 2)
      (f4g_bO_2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dS m n (r + 1) (n - 1 - (n - 2)) (by omega) (by omega)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 3 _ (r + 1) (n - 1 - (n - 2)) rfl (hτ 3) (by omega) (by omega) ![(-1, -1), (-1, 0), (0, 0), (0, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) (some 2)
      (f4g_bO_2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dS m n (r + 1) (n - 1 - (n - 2)) (by omega) (by omega)]; exact f4botEq _ _ _ _ (by omega) (by omega))

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_cE_0 : ∀ a ∈ [0, 2], ∀ b ∈ [2], ∀ c ∈ [1, 2], ∀ d ∈ [1],
    f4good (f4cnt ![(0, 0), (1, 1), (2, 0), (2, 0)] (0, 0)) (f4wall a b c d ![(0, 0), (1, 1), (2, 0), (2, 0)]) (some 2) = true := by
  decide +kernel

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_cE_1 : ∀ a ∈ [1, 2], ∀ b ∈ [1, 2], ∀ c ∈ [2], ∀ d ∈ [0],
    f4good (f4cnt ![(-1, -1), (0, 0), (1, -1), (1, -1)] (0, 0)) (f4wall a b c d ![(-1, -1), (0, 0), (1, -1), (1, -1)]) none = true := by
  decide +kernel

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_cE_2 : ∀ a ∈ [2], ∀ b ∈ [0, 1, 2], ∀ c ∈ [1, 2], ∀ d ∈ [1],
    f4good (f4cnt ![(-2, 0), (-1, 1), (0, 0), (0, 0)] (0, 0)) (f4wall a b c d ![(-2, 0), (-1, 1), (0, 0), (0, 0)]) (some 1) = true := by
  decide +kernel

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4c_cE (m n r : ℕ) (hr : r % 2 = 0) (h1 : r + 3 ≤ m) (h2 : 3 ≤ n) (τ : Fin 4 → Dir → Dir)
    (hτ : f4adm m n (f4mk (r, n - 2) (r + 1, n - 1) (r + 2, n - 2)) τ) :
    step2G fourAlgo m n τ (f4mk (r, n - 2) (r + 1, n - 1) (r + 2, n - 2)) = f4mk (r + 1, n - 2 - 0) (r + 1, n - 1 - 0) (r + 1 + 1, n - 1 - 0) := by
  funext i
  fin_cases i
  · exact (f4robot m n _ 0 _ (r) (n - 2) rfl (hτ 0) (by omega) (by omega) ![(0, 0), (1, 1), (2, 0), (2, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) (some 2)
      (f4g_cE_0 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dS m n (r) (n - 2) (by omega) (by omega)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 1 _ (r + 1) (n - 1) rfl (hτ 1) (by omega) (by omega) ![(-1, -1), (0, 0), (1, -1), (1, -1)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) none
      (f4g_cE_1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dN m n (r + 1) (n - 1)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 2 _ (r + 2) (n - 2) rfl (hτ 2) (by omega) (by omega) ![(-2, 0), (-1, 1), (0, 0), (0, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) (some 1)
      (f4g_cE_2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dE m n (r + 2) (n - 2) (by omega) (by omega)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 3 _ (r + 2) (n - 2) rfl (hτ 3) (by omega) (by omega) ![(-2, 0), (-1, 1), (0, 0), (0, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) (some 1)
      (f4g_cE_2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dE m n (r + 2) (n - 2) (by omega) (by omega)]; exact f4botEq _ _ _ _ (by omega) (by omega))

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_cO_0 : ∀ a ∈ [2], ∀ b ∈ [1, 2], ∀ c ∈ [0], ∀ d ∈ [2],
    f4good (f4cnt ![(0, 0), (-1, 1), (1, 1), (1, 1)] (0, 0)) (f4wall a b c d ![(0, 0), (-1, 1), (1, 1), (1, 1)]) none = true := by
  decide +kernel

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_cO_1 : ∀ a ∈ [1, 2], ∀ b ∈ [2], ∀ c ∈ [1], ∀ d ∈ [1, 2],
    f4good (f4cnt ![(1, -1), (0, 0), (2, 0), (2, 0)] (0, 0)) (f4wall a b c d ![(1, -1), (0, 0), (2, 0), (2, 0)]) (some 2) = true := by
  decide +kernel

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_cO_2 : ∀ a ∈ [2], ∀ b ∈ [0, 1, 2], ∀ c ∈ [1], ∀ d ∈ [1, 2],
    f4good (f4cnt ![(-1, -1), (-2, 0), (0, 0), (0, 0)] (0, 0)) (f4wall a b c d ![(-1, -1), (-2, 0), (0, 0), (0, 0)]) (some 3) = true := by
  decide +kernel

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4c_cO (m n r : ℕ) (hr : r % 2 = 1) (h1 : r + 3 ≤ m) (h2 : 3 ≤ n) (τ : Fin 4 → Dir → Dir)
    (hτ : f4adm m n (f4mk (r + 1, 0) (r, 1) (r + 2, 1)) τ) :
    step2G fourAlgo m n τ (f4mk (r + 1, 0) (r, 1) (r + 2, 1)) = f4mk (r + 1, 0) (r + 1, 0 + 1) (r + 1 + 1, 0) := by
  funext i
  fin_cases i
  · exact (f4robot m n _ 0 _ (r + 1) (0) rfl (hτ 0) (by omega) (by omega) ![(0, 0), (-1, 1), (1, 1), (1, 1)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) none
      (f4g_cO_0 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dN m n (r + 1) (0)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 1 _ (r) (1) rfl (hτ 1) (by omega) (by omega) ![(1, -1), (0, 0), (2, 0), (2, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) (some 2)
      (f4g_cO_1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dS m n (r) (1) (by omega) (by omega)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 2 _ (r + 2) (1) rfl (hτ 2) (by omega) (by omega) ![(-1, -1), (-2, 0), (0, 0), (0, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) (some 3)
      (f4g_cO_2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dW m n (r + 2) (1) (by omega) (by omega) (by omega)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 3 _ (r + 2) (1) rfl (hτ 3) (by omega) (by omega) ![(-1, -1), (-2, 0), (0, 0), (0, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) (some 3)
      (f4g_cO_2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dW m n (r + 2) (1) (by omega) (by omega) (by omega)]; exact f4botEq _ _ _ _ (by omega) (by omega))

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_dE_0 : ∀ a ∈ [0, 2], ∀ b ∈ [1], ∀ c ∈ [1, 2], ∀ d ∈ [1],
    f4good (f4cnt ![(0, 0), (0, 1), (1, 0), (1, 0)] (0, 0)) (f4wall a b c d ![(0, 0), (0, 1), (1, 0), (1, 0)]) none = true := by
  decide +kernel

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_dE_1 : ∀ a ∈ [0, 2], ∀ b ∈ [1], ∀ c ∈ [2], ∀ d ∈ [0],
    f4good (f4cnt ![(0, -1), (0, 0), (1, -1), (1, -1)] (0, 0)) (f4wall a b c d ![(0, -1), (0, 0), (1, -1), (1, -1)]) (some 2) = true := by
  decide +kernel

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_dE_2 : ∀ a ∈ [1, 2], ∀ b ∈ [0], ∀ c ∈ [1, 2], ∀ d ∈ [1],
    f4good (f4cnt ![(-1, 0), (-1, 1), (0, 0), (0, 0)] (0, 0)) (f4wall a b c d ![(-1, 0), (-1, 1), (0, 0), (0, 0)]) none = true := by
  decide +kernel

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4c_dE (m n : ℕ) (hr : (m - 2) % 2 = 0) (h1 : 2 ≤ m) (h2 : 3 ≤ n) (τ : Fin 4 → Dir → Dir)
    (hτ : f4adm m n (f4mk (m - 2, n - 2) (m - 2, n - 2 + 1) (m - 2 + 1, n - 2)) τ) :
    step2G fourAlgo m n τ (f4mk (m - 2, n - 2) (m - 2, n - 2 + 1) (m - 2 + 1, n - 2)) = f4mk (m - 2, n - 2) (m - 1, n - 1) (m - 1, n - 2) := by
  funext i
  fin_cases i
  · exact (f4robot m n _ 0 _ (m - 2) (n - 2) rfl (hτ 0) (by omega) (by omega) ![(0, 0), (0, 1), (1, 0), (1, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) none
      (f4g_dE_0 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dN m n (m - 2) (n - 2)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 1 _ (m - 2) (n - 2 + 1) rfl (hτ 1) (by omega) (by omega) ![(0, -1), (0, 0), (1, -1), (1, -1)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) (some 2)
      (f4g_dE_1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dS m n (m - 2) (n - 2 + 1) (by omega) (by omega)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 2 _ (m - 2 + 1) (n - 2) rfl (hτ 2) (by omega) (by omega) ![(-1, 0), (-1, 1), (0, 0), (0, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) none
      (f4g_dE_2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dN m n (m - 2 + 1) (n - 2)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 3 _ (m - 2 + 1) (n - 2) rfl (hτ 3) (by omega) (by omega) ![(-1, 0), (-1, 1), (0, 0), (0, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) none
      (f4g_dE_2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dN m n (m - 2 + 1) (n - 2)]; exact f4botEq _ _ _ _ (by omega) (by omega))

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_dO_0 : ∀ a ∈ [1, 2], ∀ b ∈ [1], ∀ c ∈ [0], ∀ d ∈ [2],
    f4good (f4cnt ![(0, 0), (0, 1), (1, 1), (1, 1)] (0, 0)) (f4wall a b c d ![(0, 0), (0, 1), (1, 1), (1, 1)]) (some 2) = true := by
  decide +kernel

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_dO_1 : ∀ a ∈ [1, 2], ∀ b ∈ [1], ∀ c ∈ [1], ∀ d ∈ [1, 2],
    f4good (f4cnt ![(0, -1), (0, 0), (1, 0), (1, 0)] (0, 0)) (f4wall a b c d ![(0, -1), (0, 0), (1, 0), (1, 0)]) none = true := by
  decide +kernel

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_dO_2 : ∀ a ∈ [2], ∀ b ∈ [0], ∀ c ∈ [1], ∀ d ∈ [1, 2],
    f4good (f4cnt ![(-1, -1), (-1, 0), (0, 0), (0, 0)] (0, 0)) (f4wall a b c d ![(-1, -1), (-1, 0), (0, 0), (0, 0)]) none = true := by
  decide +kernel

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4c_dO (m n : ℕ) (hr : (m - 2) % 2 = 1) (h1 : 2 ≤ m) (h2 : 3 ≤ n) (τ : Fin 4 → Dir → Dir)
    (hτ : f4adm m n (f4mk (m - 2, n - 2 - (n - 2)) (m - 2, n - 1 - (n - 2)) (m - 2 + 1, n - 1 - (n - 2))) τ) :
    step2G fourAlgo m n τ (f4mk (m - 2, n - 2 - (n - 2)) (m - 2, n - 1 - (n - 2)) (m - 2 + 1, n - 1 - (n - 2))) = f4mk (m - 1, 0) (m - 2, 1) (m - 1, 1) := by
  funext i
  fin_cases i
  · exact (f4robot m n _ 0 _ (m - 2) (n - 2 - (n - 2)) rfl (hτ 0) (by omega) (by omega) ![(0, 0), (0, 1), (1, 1), (1, 1)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) (some 2)
      (f4g_dO_0 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dS m n (m - 2) (n - 2 - (n - 2)) (by omega) (by omega)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 1 _ (m - 2) (n - 1 - (n - 2)) rfl (hτ 1) (by omega) (by omega) ![(0, -1), (0, 0), (1, 0), (1, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) none
      (f4g_dO_1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dN m n (m - 2) (n - 1 - (n - 2))]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 2 _ (m - 2 + 1) (n - 1 - (n - 2)) rfl (hτ 2) (by omega) (by omega) ![(-1, -1), (-1, 0), (0, 0), (0, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) none
      (f4g_dO_2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dN m n (m - 2 + 1) (n - 1 - (n - 2))]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 3 _ (m - 2 + 1) (n - 1 - (n - 2)) rfl (hτ 3) (by omega) (by omega) ![(-1, -1), (-1, 0), (0, 0), (0, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) none
      (f4g_dO_2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dN m n (m - 2 + 1) (n - 1 - (n - 2))]; exact f4botEq _ _ _ _ (by omega) (by omega))

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_eE_0 : ∀ a ∈ [0, 2], ∀ b ∈ [1], ∀ c ∈ [1, 2], ∀ d ∈ [1],
    f4good (f4cnt ![(0, 0), (1, 1), (1, 0), (1, 0)] (0, 0)) (f4wall a b c d ![(0, 0), (1, 1), (1, 0), (1, 0)]) none = true := by
  decide +kernel

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_eE_1 : ∀ a ∈ [1, 2], ∀ b ∈ [0], ∀ c ∈ [2], ∀ d ∈ [0],
    f4good (f4cnt ![(-1, -1), (0, 0), (0, -1), (0, -1)] (0, 0)) (f4wall a b c d ![(-1, -1), (0, 0), (0, -1), (0, -1)]) none = true := by
  decide +kernel

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_eE_2 : ∀ a ∈ [1, 2], ∀ b ∈ [0], ∀ c ∈ [1, 2], ∀ d ∈ [1],
    f4good (f4cnt ![(-1, 0), (0, 1), (0, 0), (0, 0)] (0, 0)) (f4wall a b c d ![(-1, 0), (0, 1), (0, 0), (0, 0)]) none = true := by
  decide +kernel

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4c_eE (m n : ℕ) (hr : (m - 2) % 2 = 0) (h1 : 2 ≤ m) (h2 : 3 ≤ n) (τ : Fin 4 → Dir → Dir)
    (hτ : f4adm m n (f4mk (m - 2, n - 2) (m - 1, n - 1) (m - 1, n - 2)) τ) :
    step2G fourAlgo m n τ (f4mk (m - 2, n - 2) (m - 1, n - 1) (m - 1, n - 2)) = f4mk (m - 2, n - 2) (m - 1, n - 1) (m - 1, n - 2) := by
  funext i
  fin_cases i
  · exact (f4robot m n _ 0 _ (m - 2) (n - 2) rfl (hτ 0) (by omega) (by omega) ![(0, 0), (1, 1), (1, 0), (1, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) none
      (f4g_eE_0 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dN m n (m - 2) (n - 2)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 1 _ (m - 1) (n - 1) rfl (hτ 1) (by omega) (by omega) ![(-1, -1), (0, 0), (0, -1), (0, -1)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) none
      (f4g_eE_1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dN m n (m - 1) (n - 1)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 2 _ (m - 1) (n - 2) rfl (hτ 2) (by omega) (by omega) ![(-1, 0), (0, 1), (0, 0), (0, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) none
      (f4g_eE_2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dN m n (m - 1) (n - 2)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 3 _ (m - 1) (n - 2) rfl (hτ 3) (by omega) (by omega) ![(-1, 0), (0, 1), (0, 0), (0, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) none
      (f4g_eE_2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dN m n (m - 1) (n - 2)]; exact f4botEq _ _ _ _ (by omega) (by omega))

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_eO_0 : ∀ a ∈ [2], ∀ b ∈ [0], ∀ c ∈ [0], ∀ d ∈ [2],
    f4good (f4cnt ![(0, 0), (-1, 1), (0, 1), (0, 1)] (0, 0)) (f4wall a b c d ![(0, 0), (-1, 1), (0, 1), (0, 1)]) none = true := by
  decide +kernel

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_eO_1 : ∀ a ∈ [1, 2], ∀ b ∈ [1], ∀ c ∈ [1], ∀ d ∈ [1, 2],
    f4good (f4cnt ![(1, -1), (0, 0), (1, 0), (1, 0)] (0, 0)) (f4wall a b c d ![(1, -1), (0, 0), (1, 0), (1, 0)]) none = true := by
  decide +kernel

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_eO_2 : ∀ a ∈ [2], ∀ b ∈ [0], ∀ c ∈ [1], ∀ d ∈ [1, 2],
    f4good (f4cnt ![(0, -1), (-1, 0), (0, 0), (0, 0)] (0, 0)) (f4wall a b c d ![(0, -1), (-1, 0), (0, 0), (0, 0)]) none = true := by
  decide +kernel

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4c_eO (m n : ℕ) (hr : (m - 2) % 2 = 1) (h1 : 2 ≤ m) (h2 : 3 ≤ n) (τ : Fin 4 → Dir → Dir)
    (hτ : f4adm m n (f4mk (m - 1, 0) (m - 2, 1) (m - 1, 1)) τ) :
    step2G fourAlgo m n τ (f4mk (m - 1, 0) (m - 2, 1) (m - 1, 1)) = f4mk (m - 1, 0) (m - 2, 1) (m - 1, 1) := by
  funext i
  fin_cases i
  · exact (f4robot m n _ 0 _ (m - 1) (0) rfl (hτ 0) (by omega) (by omega) ![(0, 0), (-1, 1), (0, 1), (0, 1)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) none
      (f4g_eO_0 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dN m n (m - 1) (0)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 1 _ (m - 2) (1) rfl (hτ 1) (by omega) (by omega) ![(1, -1), (0, 0), (1, 0), (1, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) none
      (f4g_eO_1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dN m n (m - 2) (1)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 2 _ (m - 1) (1) rfl (hτ 2) (by omega) (by omega) ![(0, -1), (-1, 0), (0, 0), (0, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) none
      (f4g_eO_2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dN m n (m - 1) (1)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m n _ 3 _ (m - 1) (1) rfl (hτ 3) (by omega) (by omega) ![(0, -1), (-1, 0), (0, 0), (0, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) none
      (f4g_eO_2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dN m n (m - 1) (1)]; exact f4botEq _ _ _ _ (by omega) (by omega))

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_tA_0 : ∀ a ∈ [0, 1, 2], ∀ b ∈ [2], ∀ c ∈ [0], ∀ d ∈ [1],
    f4good (f4cnt ![(0, 0), (1, 0), (0, 1), (0, 1)] (0, 0)) (f4wall a b c d ![(0, 0), (1, 0), (0, 1), (0, 1)]) (some 2) = true := by
  decide +kernel

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_tA_1 : ∀ a ∈ [1, 2], ∀ b ∈ [1, 2], ∀ c ∈ [0], ∀ d ∈ [1],
    f4good (f4cnt ![(-1, 0), (0, 0), (-1, 1), (-1, 1)] (0, 0)) (f4wall a b c d ![(-1, 0), (0, 0), (-1, 1), (-1, 1)]) (some 2) = true := by
  decide +kernel

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_tA_2 : ∀ a ∈ [0, 1, 2], ∀ b ∈ [2], ∀ c ∈ [1], ∀ d ∈ [0],
    f4good (f4cnt ![(0, -1), (1, -1), (0, 0), (0, 0)] (0, 0)) (f4wall a b c d ![(0, -1), (1, -1), (0, 0), (0, 0)]) (some 2) = true := by
  decide +kernel

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4c_tA (m k : ℕ) (h1 : k + 3 ≤ m) (τ : Fin 4 → Dir → Dir)
    (hτ : f4adm m 2 (f4mk (k, 0) (k + 1, 0) (k, 1)) τ) :
    step2G fourAlgo m 2 τ (f4mk (k, 0) (k + 1, 0) (k, 1)) = f4mk (k + 1, 0) (k + 1 + 1, 0) (k + 1, 1) := by
  funext i
  fin_cases i
  · exact (f4robot m 2 _ 0 _ (k) (0) rfl (hτ 0) (by omega) (by omega) ![(0, 0), (1, 0), (0, 1), (0, 1)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) (some 2)
      (f4g_tA_0 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dS m 2 (k) (0) (by omega) (by omega)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m 2 _ 1 _ (k + 1) (0) rfl (hτ 1) (by omega) (by omega) ![(-1, 0), (0, 0), (-1, 1), (-1, 1)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) (some 2)
      (f4g_tA_1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dS m 2 (k + 1) (0) (by omega) (by omega)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m 2 _ 2 _ (k) (1) rfl (hτ 2) (by omega) (by omega) ![(0, -1), (1, -1), (0, 0), (0, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) (some 2)
      (f4g_tA_2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dS m 2 (k) (1) (by omega) (by omega)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m 2 _ 3 _ (k) (1) rfl (hτ 3) (by omega) (by omega) ![(0, -1), (1, -1), (0, 0), (0, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) (some 2)
      (f4g_tA_2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dS m 2 (k) (1) (by omega) (by omega)]; exact f4botEq _ _ _ _ (by omega) (by omega))

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_tD_0 : ∀ a ∈ [1, 2], ∀ b ∈ [1], ∀ c ∈ [0], ∀ d ∈ [1],
    f4good (f4cnt ![(0, 0), (1, 0), (0, 1), (0, 1)] (0, 0)) (f4wall a b c d ![(0, 0), (1, 0), (0, 1), (0, 1)]) none = true := by
  decide +kernel

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_tD_1 : ∀ a ∈ [2], ∀ b ∈ [0], ∀ c ∈ [0], ∀ d ∈ [1],
    f4good (f4cnt ![(-1, 0), (0, 0), (-1, 1), (-1, 1)] (0, 0)) (f4wall a b c d ![(-1, 0), (0, 0), (-1, 1), (-1, 1)]) (some 1) = true := by
  decide +kernel

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_tD_2 : ∀ a ∈ [1, 2], ∀ b ∈ [1], ∀ c ∈ [1], ∀ d ∈ [0],
    f4good (f4cnt ![(0, -1), (1, -1), (0, 0), (0, 0)] (0, 0)) (f4wall a b c d ![(0, -1), (1, -1), (0, 0), (0, 0)]) none = true := by
  decide +kernel

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4c_tD (m : ℕ) (h1 : 3 ≤ m) (τ : Fin 4 → Dir → Dir)
    (hτ : f4adm m 2 (f4mk (m - 2, 0) (m - 2 + 1, 0) (m - 2, 1)) τ) :
    step2G fourAlgo m 2 τ (f4mk (m - 2, 0) (m - 2 + 1, 0) (m - 2, 1)) = f4mk (m - 2, 0) (m - 1, 1) (m - 2, 1) := by
  funext i
  fin_cases i
  · exact (f4robot m 2 _ 0 _ (m - 2) (0) rfl (hτ 0) (by omega) (by omega) ![(0, 0), (1, 0), (0, 1), (0, 1)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) none
      (f4g_tD_0 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dN m 2 (m - 2) (0)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m 2 _ 1 _ (m - 2 + 1) (0) rfl (hτ 1) (by omega) (by omega) ![(-1, 0), (0, 0), (-1, 1), (-1, 1)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) (some 1)
      (f4g_tD_1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dE m 2 (m - 2 + 1) (0) (by omega) (by omega)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m 2 _ 2 _ (m - 2) (1) rfl (hτ 2) (by omega) (by omega) ![(0, -1), (1, -1), (0, 0), (0, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) none
      (f4g_tD_2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dN m 2 (m - 2) (1)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m 2 _ 3 _ (m - 2) (1) rfl (hτ 3) (by omega) (by omega) ![(0, -1), (1, -1), (0, 0), (0, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) none
      (f4g_tD_2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dN m 2 (m - 2) (1)]; exact f4botEq _ _ _ _ (by omega) (by omega))

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_tE_0 : ∀ a ∈ [1, 2], ∀ b ∈ [1], ∀ c ∈ [0], ∀ d ∈ [1],
    f4good (f4cnt ![(0, 0), (1, 1), (0, 1), (0, 1)] (0, 0)) (f4wall a b c d ![(0, 0), (1, 1), (0, 1), (0, 1)]) none = true := by
  decide +kernel

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_tE_1 : ∀ a ∈ [2], ∀ b ∈ [0], ∀ c ∈ [1], ∀ d ∈ [0],
    f4good (f4cnt ![(-1, -1), (0, 0), (-1, 0), (-1, 0)] (0, 0)) (f4wall a b c d ![(-1, -1), (0, 0), (-1, 0), (-1, 0)]) none = true := by
  decide +kernel

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4g_tE_2 : ∀ a ∈ [1, 2], ∀ b ∈ [1], ∀ c ∈ [1], ∀ d ∈ [0],
    f4good (f4cnt ![(0, -1), (1, 0), (0, 0), (0, 0)] (0, 0)) (f4wall a b c d ![(0, -1), (1, 0), (0, 0), (0, 0)]) none = true := by
  decide +kernel

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4c_tE (m : ℕ) (h1 : 3 ≤ m) (τ : Fin 4 → Dir → Dir)
    (hτ : f4adm m 2 (f4mk (m - 2, 0) (m - 1, 1) (m - 2, 1)) τ) :
    step2G fourAlgo m 2 τ (f4mk (m - 2, 0) (m - 1, 1) (m - 2, 1)) = f4mk (m - 2, 0) (m - 1, 1) (m - 2, 1) := by
  funext i
  fin_cases i
  · exact (f4robot m 2 _ 0 _ (m - 2) (0) rfl (hτ 0) (by omega) (by omega) ![(0, 0), (1, 1), (0, 1), (0, 1)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) none
      (f4g_tE_0 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dN m 2 (m - 2) (0)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m 2 _ 1 _ (m - 1) (1) rfl (hτ 1) (by omega) (by omega) ![(-1, -1), (0, 0), (-1, 0), (-1, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) none
      (f4g_tE_1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dN m 2 (m - 1) (1)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m 2 _ 2 _ (m - 2) (1) rfl (hτ 2) (by omega) (by omega) ![(0, -1), (1, 0), (0, 0), (0, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) none
      (f4g_tE_2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dN m 2 (m - 2) (1)]; exact f4botEq _ _ _ _ (by omega) (by omega))
  · exact (f4robot m 2 _ 3 _ (m - 2) (1) rfl (hτ 3) (by omega) (by omega) ![(0, -1), (1, 0), (0, 0), (0, 0)]
      (fun l => by fin_cases l <;> simp [f4mk] <;> omega) none
      (f4g_tE_2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))).trans
      (by rw [f4dN m 2 (m - 2) (1)]; exact f4botEq _ _ _ _ (by omega) (by omega))

/-! ## The shapes of the run -/

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
/-- The pass on rows `r`, `r + 1` after `k` rounds: eastward for even `r` (`R` robot `0`, `L`
robot `1`), westward for odd `r` (`R` robot `1`, `L` robot `0`); the tower `T` is south of `R`. -/
def f4P (_m n r k : ℕ) : GConfig 1 4 :=
  if r % 2 = 0 then f4mk (r, k) (r, k + 1) (r + 1, k)
  else f4mk (r, n - 2 - k) (r, n - 1 - k) (r + 1, n - 1 - k)

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
/-- The middle of the turn after the pass on rows `r`, `r + 1`. -/
def f4Y (_m n r : ℕ) : GConfig 1 4 :=
  if r % 2 = 0 then f4mk (r, n - 2) (r + 1, n - 1) (r + 2, n - 2) else f4mk (r + 1, 0) (r, 1) (r + 2, 1)

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
/-- The final configuration (`n ≥ 3`). -/
def f4F (m n : ℕ) : GConfig 1 4 :=
  if (m - 2) % 2 = 0 then f4mk (m - 2, n - 2) (m - 1, n - 1) (m - 1, n - 2)
  else f4mk (m - 1, 0) (m - 2, 1) (m - 1, 1)

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4s_P (m n r k : ℕ) (h1 : r + 2 ≤ m) (h2 : k + 3 ≤ n) (τ : Fin 4 → Dir → Dir)
    (hτ : f4adm m n (f4P m n r k) τ) : step2G fourAlgo m n τ (f4P m n r k) = f4P m n r (k + 1) := by
  rcases Nat.mod_two_eq_zero_or_one r with hr | hr
  · have e1 : f4P m n r k = f4mk (r, k) (r, k + 1) (r + 1, k) := by simp [f4P, hr]
    have e2 : f4P m n r (k + 1) = f4mk (r, k + 1) (r, k + 1 + 1) (r + 1, k + 1) := by simp [f4P, hr]
    rw [e1] at hτ ⊢; rw [e2]; exact f4c_aE m n r k hr h1 h2 τ hτ
  · have e1 : f4P m n r k = f4mk (r, n - 2 - k) (r, n - 1 - k) (r + 1, n - 1 - k) := by
      simp [f4P, hr]
    have e2 : f4P m n r (k + 1) =
        f4mk (r, n - 2 - (k + 1)) (r, n - 1 - (k + 1)) (r + 1, n - 1 - (k + 1)) := by
      simp [f4P, hr]
    rw [e1] at hτ ⊢; rw [e2]; exact f4c_aO m n r k hr h1 h2 τ hτ

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4s_PY (m n r : ℕ) (h1 : r + 3 ≤ m) (h2 : 3 ≤ n) (τ : Fin 4 → Dir → Dir)
    (hτ : f4adm m n (f4P m n r (n - 2)) τ) : step2G fourAlgo m n τ (f4P m n r (n - 2)) = f4Y m n r := by
  rcases Nat.mod_two_eq_zero_or_one r with hr | hr
  · have e1 : f4P m n r (n - 2) = f4mk (r, n - 2) (r, n - 2 + 1) (r + 1, n - 2) := by simp [f4P, hr]
    have e2 : f4Y m n r = f4mk (r, n - 2) (r + 1, n - 1) (r + 2, n - 2) := by simp [f4Y, hr]
    rw [e1] at hτ ⊢; rw [e2]; exact f4c_bE m n r hr h1 h2 τ hτ
  · have e1 : f4P m n r (n - 2) =
        f4mk (r, n - 2 - (n - 2)) (r, n - 1 - (n - 2)) (r + 1, n - 1 - (n - 2)) := by simp [f4P, hr]
    have e2 : f4Y m n r = f4mk (r + 1, 0) (r, 1) (r + 2, 1) := by simp [f4Y, hr]
    rw [e1] at hτ ⊢; rw [e2]; exact f4c_bO m n r hr h1 h2 τ hτ

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4s_YP (m n r : ℕ) (h1 : r + 3 ≤ m) (h2 : 3 ≤ n) (τ : Fin 4 → Dir → Dir)
    (hτ : f4adm m n (f4Y m n r) τ) : step2G fourAlgo m n τ (f4Y m n r) = f4P m n (r + 1) 0 := by
  rcases Nat.mod_two_eq_zero_or_one r with hr | hr
  · have h' : (r + 1) % 2 = 1 := by omega
    have e1 : f4Y m n r = f4mk (r, n - 2) (r + 1, n - 1) (r + 2, n - 2) := by simp [f4Y, hr]
    have e2 : f4P m n (r + 1) 0 = f4mk (r + 1, n - 2 - 0) (r + 1, n - 1 - 0) (r + 1 + 1, n - 1 - 0) := by
      simp [f4P, h']
    rw [e1] at hτ ⊢; rw [e2]; exact f4c_cE m n r hr h1 h2 τ hτ
  · have h' : (r + 1) % 2 = 0 := by omega
    have e1 : f4Y m n r = f4mk (r + 1, 0) (r, 1) (r + 2, 1) := by simp [f4Y, hr]
    have e2 : f4P m n (r + 1) 0 = f4mk (r + 1, 0) (r + 1, 0 + 1) (r + 1 + 1, 0) := by simp [f4P, h']
    rw [e1] at hτ ⊢; rw [e2]; exact f4c_cO m n r hr h1 h2 τ hτ

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4s_PF (m n : ℕ) (h1 : 2 ≤ m) (h2 : 3 ≤ n) (τ : Fin 4 → Dir → Dir)
    (hτ : f4adm m n (f4P m n (m - 2) (n - 2)) τ) :
    step2G fourAlgo m n τ (f4P m n (m - 2) (n - 2)) = f4F m n := by
  rcases Nat.mod_two_eq_zero_or_one (m - 2) with hr | hr
  · have e1 : f4P m n (m - 2) (n - 2) = f4mk (m - 2, n - 2) (m - 2, n - 2 + 1) (m - 2 + 1, n - 2) := by
      simp [f4P, hr]
    have e2 : f4F m n = f4mk (m - 2, n - 2) (m - 1, n - 1) (m - 1, n - 2) := by simp [f4F, hr]
    rw [e1] at hτ ⊢; rw [e2]; exact f4c_dE m n hr h1 h2 τ hτ
  · have e1 : f4P m n (m - 2) (n - 2) =
        f4mk (m - 2, n - 2 - (n - 2)) (m - 2, n - 1 - (n - 2)) (m - 2 + 1, n - 1 - (n - 2)) := by
      simp [f4P, hr]
    have e2 : f4F m n = f4mk (m - 1, 0) (m - 2, 1) (m - 1, 1) := by simp [f4F, hr]
    rw [e1] at hτ ⊢; rw [e2]; exact f4c_dO m n hr h1 h2 τ hτ

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4s_FF (m n : ℕ) (h1 : 2 ≤ m) (h2 : 3 ≤ n) (τ : Fin 4 → Dir → Dir)
    (hτ : f4adm m n (f4F m n) τ) : step2G fourAlgo m n τ (f4F m n) = f4F m n := by
  rcases Nat.mod_two_eq_zero_or_one (m - 2) with hr | hr
  · have e : f4F m n = f4mk (m - 2, n - 2) (m - 1, n - 1) (m - 1, n - 2) := by simp [f4F, hr]
    rw [e] at hτ ⊢; exact f4c_eE m n hr h1 h2 τ hτ
  · have e : f4F m n = f4mk (m - 1, 0) (m - 2, 1) (m - 1, 1) := by simp [f4F, hr]
    rw [e] at hτ ⊢; exact f4c_eO m n hr h1 h2 τ hτ

/-! ## The run under every admissible scheduler -/

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4adm_of (m n : ℕ) (σ : ℕ → Fin 4 → Dir → Dir) (hσ : Admissible2G fourAlgo m n σ) (t : ℕ)
    (c : GConfig 1 4) (h : run2G fourAlgo m n σ t = c) : f4adm m n c (σ t) := by
  intro i
  have := hσ t i
  rw [h] at this
  exact this

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4run_succ (m n : ℕ) (σ : ℕ → Fin 4 → Dir → Dir) (t : ℕ) :
    run2G fourAlgo m n σ (t + 1) = step2G fourAlgo m n (σ t) (run2G fourAlgo m n σ t) := rfl

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4pass (m n : ℕ) (σ : ℕ → Fin 4 → Dir → Dir) (hσ : Admissible2G fourAlgo m n σ) (r : ℕ)
    (hr : r + 2 ≤ m) (hn : 3 ≤ n) (h0 : run2G fourAlgo m n σ (r * n) = f4P m n r 0) :
    ∀ k, k ≤ n - 2 → run2G fourAlgo m n σ (r * n + k) = f4P m n r k := by
  intro k
  induction k with
  | zero => intro _; simpa using h0
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    rw [← Nat.add_assoc, f4run_succ, ih']
    exact f4s_P m n r k hr (by omega) _ (f4adm_of m n σ hσ _ _ ih')

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4rows (m n : ℕ) (σ : ℕ → Fin 4 → Dir → Dir) (hσ : Admissible2G fourAlgo m n σ)
    (_hm : 2 ≤ m) (hn : 3 ≤ n) : ∀ r, r + 2 ≤ m → run2G fourAlgo m n σ (r * n) = f4P m n r 0 := by
  intro r
  induction r with
  | zero =>
    intro _
    rw [Nat.zero_mul]
    show fourAlgo.start m n = f4P m n 0 0
    simp [fourAlgo, f4P, show n ≠ 2 by omega]
  | succ r ih =>
    intro hr
    have hp := f4pass m n σ hσ r (by omega) hn (ih (by omega)) (n - 2) le_rfl
    have hY : run2G fourAlgo m n σ (r * n + (n - 2) + 1) = f4Y m n r := by
      rw [f4run_succ, hp]
      exact f4s_PY m n r (by omega) hn _ (f4adm_of m n σ hσ _ _ hp)
    have hP : run2G fourAlgo m n σ (r * n + (n - 2) + 1 + 1) = f4P m n (r + 1) 0 := by
      rw [f4run_succ, hY]
      exact f4s_YP m n r (by omega) hn _ (f4adm_of m n σ hσ _ _ hY)
    have e : (r + 1) * n = r * n + (n - 2) + 1 + 1 := by rw [Nat.succ_mul]; omega
    rw [e]
    exact hP

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4final (m n : ℕ) (σ : ℕ → Fin 4 → Dir → Dir) (hσ : Admissible2G fourAlgo m n σ)
    (hm : 2 ≤ m) (hn : 3 ≤ n) :
    ∀ t, (m - 2) * n + (n - 1) ≤ t → run2G fourAlgo m n σ t = f4F m n := by
  have hp := f4pass m n σ hσ (m - 2) (by omega) hn (f4rows m n σ hσ hm hn (m - 2) (by omega))
    (n - 2) le_rfl
  have hF : run2G fourAlgo m n σ ((m - 2) * n + (n - 2) + 1) = f4F m n := by
    rw [f4run_succ, hp]
    exact f4s_PF m n hm hn _ (f4adm_of m n σ hσ _ _ hp)
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => rw [show (m - 2) * n + (n - 1) = (m - 2) * n + (n - 2) + 1 by omega]; exact hF
  | succ t ht ih =>
    rw [f4run_succ, ih]
    exact f4s_FF m n hm hn _ (f4adm_of m n σ hσ _ _ ih)

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4vis (m n : ℕ) (σ : ℕ → Fin 4 → Dir → Dir) (T t : ℕ) (i : Fin 4) (ht : t ≤ T)
    (p : ℕ × ℕ) (hp : (run2G fourAlgo m n σ t i).pos = p) : p ∈ visited2G fourAlgo m n σ T := by
  unfold visited2G
  rw [Finset.mem_biUnion]
  exact ⟨t, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hp⟩⟩

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4onGrid (m n : ℕ) (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) : StartOnGrid2 fourAlgo m n := by
  intro i
  by_cases hn : n = 2
  · subst hn
    fin_cases i <;> simp [fourAlgo, f4mk] <;> omega
  · fin_cases i <;> simp [fourAlgo, f4mk, hn] <;> omega

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4solves_main (m n : ℕ) (hm : 2 ≤ m) (hn : 3 ≤ n) : Solves2G fourAlgo m n := by
  refine ⟨f4onGrid m n (Or.inl ⟨hm, hn⟩), fun σ hσ => ?_⟩
  have hfin := f4final m n σ hσ hm hn
  refine ⟨(m - 2) * n + (n - 1), fun t ht => by rw [hfin t ht, hfin _ le_rfl], ?_⟩
  intro p hp
  obtain ⟨a, b⟩ := p
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
  replace ha := Finset.mem_range.mp ha
  replace hb := Finset.mem_range.mp hb
  set T := (m - 2) * n + (n - 1) with hT
  by_cases har : a + 2 ≤ m
  · have hrow := f4rows m n σ hσ hm hn a har
    have hmul := Nat.mul_le_mul_right n (show a ≤ m - 2 by omega)
    rcases Nat.mod_two_eq_zero_or_one a with hpa | hpa
    · by_cases hbn : b ≤ n - 2
      · apply f4vis m n σ T (a * n + b) 0 (by omega)
        rw [f4pass m n σ hσ a har hn hrow b hbn]
        simp [f4P, hpa, f4mk]
      · apply f4vis m n σ T (a * n + (n - 2)) 1 (by omega)
        rw [f4pass m n σ hσ a har hn hrow (n - 2) le_rfl]
        simp [f4P, hpa, f4mk]
        omega
    · by_cases hb0 : b = 0
      · apply f4vis m n σ T (a * n + (n - 2)) 0 (by omega)
        rw [f4pass m n σ hσ a har hn hrow (n - 2) le_rfl]
        simp [f4P, hpa, f4mk]
        omega
      · apply f4vis m n σ T (a * n + (n - 1 - b)) 1 (by omega)
        rw [f4pass m n σ hσ a har hn hrow (n - 1 - b) (by omega)]
        simp [f4P, hpa, f4mk]
        omega
  · have hrow := f4rows m n σ hσ hm hn (m - 2) (by omega)
    have hmul : (m - 2) * n ≤ (m - 2) * n := le_rfl
    rcases Nat.mod_two_eq_zero_or_one (m - 2) with hpa | hpa
    · by_cases hbn : b ≤ n - 2
      · apply f4vis m n σ T ((m - 2) * n + b) 2 (by omega)
        rw [f4pass m n σ hσ (m - 2) (by omega) hn hrow b hbn]
        simp [f4P, hpa, f4mk]
        omega
      · apply f4vis m n σ T T 1 le_rfl
        rw [hfin T le_rfl]
        simp [f4F, hpa, f4mk]
        omega
    · by_cases hb0 : b = 0
      · apply f4vis m n σ T T 0 le_rfl
        rw [hfin T le_rfl]
        simp [f4F, hpa, f4mk]
        omega
      · apply f4vis m n σ T ((m - 2) * n + (n - 1 - b)) 2 (by omega)
        rw [f4pass m n σ hσ (m - 2) (by omega) hn hrow (n - 1 - b) (by omega)]
        simp [f4P, hpa, f4mk]
        omega

/-! ## Grids with two columns: the transposed run -/

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4strip_pass (m : ℕ) (σ : ℕ → Fin 4 → Dir → Dir) (hσ : Admissible2G fourAlgo m 2 σ)
    (hm : 3 ≤ m) : ∀ k, k ≤ m - 2 → run2G fourAlgo m 2 σ k = f4mk (k, 0) (k + 1, 0) (k, 1) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    rw [f4run_succ, ih']
    exact f4c_tA m k (by omega) _ (f4adm_of m 2 σ hσ _ _ ih')

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4strip_final (m : ℕ) (σ : ℕ → Fin 4 → Dir → Dir) (hσ : Admissible2G fourAlgo m 2 σ)
    (hm : 3 ≤ m) : ∀ t, m - 1 ≤ t → run2G fourAlgo m 2 σ t = f4mk (m - 2, 0) (m - 1, 1) (m - 2, 1) := by
  have hp := f4strip_pass m σ hσ hm (m - 2) le_rfl
  have hF : run2G fourAlgo m 2 σ (m - 2 + 1) = f4mk (m - 2, 0) (m - 1, 1) (m - 2, 1) := by
    rw [f4run_succ, hp]
    exact f4c_tD m hm _ (f4adm_of m 2 σ hσ _ _ hp)
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    conv_lhs => rw [show m - 1 = m - 2 + 1 by omega]
    exact hF
  | succ t ht ih =>
    rw [f4run_succ, ih]
    exact f4c_tE m hm _ (f4adm_of m 2 σ hσ _ _ ih)

open MobilityMatters.Assemble.LuminousGrid MobilityMatters.Theorems.GridThreeRobotsTwoColours in
lemma f4solves_strip (m : ℕ) (hm : 3 ≤ m) : Solves2G fourAlgo m 2 := by
  refine ⟨f4onGrid m 2 (Or.inr ⟨hm, rfl⟩), fun σ hσ => ?_⟩
  have hfin := f4strip_final m σ hσ hm
  refine ⟨m - 1, fun t ht => by rw [hfin t ht, hfin _ le_rfl], ?_⟩
  intro p hp
  obtain ⟨a, b⟩ := p
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
  replace ha := Finset.mem_range.mp ha
  replace hb := Finset.mem_range.mp hb
  by_cases har : a ≤ m - 2
  · have hrun := f4strip_pass m σ hσ hm a har
    by_cases hb0 : b = 0
    · apply f4vis m 2 σ (m - 1) a 0 (by omega)
      rw [hrun]
      simp [f4mk, hb0]
    · apply f4vis m 2 σ (m - 1) a 2 (by omega)
      rw [hrun]
      simp [f4mk]
      omega
  · by_cases hb0 : b = 0
    · apply f4vis m 2 σ (m - 1) (m - 2) 1 (by omega)
      rw [f4strip_pass m σ hσ hm (m - 2) le_rfl]
      simp [f4mk]
      omega
    · apply f4vis m 2 σ (m - 1) (m - 1) 1 le_rfl
      rw [hfin _ le_rfl]
      simp [f4mk]
      omega

/-- **[Nagahama2022Grid] §4.2.4**: some `φ = 2` algorithm with four robots and one colour explores
every grid of the range `m ≥ 2, n ≥ 3` (or `m ≥ 3, n = 2`) and terminates, against every
admissible scheduler. -/
theorem four_one_colour_explores :
    ∃ alg : GridAlgo2, alg.robots = 4 ∧ alg.colours = 1 ∧
      ∀ m n : ℕ, (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2) → Solves2G alg m n := by
  refine ⟨fourAlgo, rfl, rfl, fun m n h => ?_⟩
  rcases h with ⟨hm, hn⟩ | ⟨hm, hn⟩
  · exact f4solves_main m n hm hn
  · subst hn
    exact f4solves_strip m hm

end MobilityMatters.Survey.ExplorationLuminous.GridFsyncStopPhi2Four
