module

public import MobilityMatters.Assemble.LuminousGridPerpetual
public import MobilityMatters.Assemble.LuminousGridPerpetual.GridFsyncPerpetualChirality

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# Two robots with two colours explore the `11 × 11` grid perpetually (chirality, `φ = 1`)

[Bramas2023Chirality], Theorem 3, says that two robots with two colours cannot explore
perpetually (FSYNC, `φ = 1`, common chirality).  Its proof starts on "a grid of size at least
`10 × 10` whose number of lines or columns is even" and argues that, near a wall, the two
robots either stay in a box of bounded size, or leave the wall straight back to the opposite
wall, or follow the wall to a corner.  It does not treat a **split**: one robot (the
*marker*) stays put one node away from the wall, while the other (the *walker*) goes round
the whole boundary and comes back to it.  The walker's colour on its return gives the parity
of the marker's column, and the marker's colour (it flips every round) gives the parity of
the duration of the tour.  So a pair that arrives at a wall can leave it one column further
east or west, depending on the parity, and on a grid whose two sides are odd the column of
the pair marches across the grid.

This file is a certificate, in the generated model of `grid-fsync-perpetual-chirality`
(`Assemble/LuminousGridPerpetual.lean`: `GridAlgo`, `runC`, `AdmissibleC`, `PerpC`), that the
paper's choice of a grid with an even side is essential:

* `mwAlgo`: two robots, two colours, the rule `Mw` (written relative to the walls and to the
  other robot; `Mw_rot`, by `decide`: it commutes with the rotations, so the scheduler's
  rotation never matters, `stepC_world`).
* `mwAlgo_solves_11`: **`mwAlgo` explores the `11 × 11` grid perpetually**, for every
  admissible scheduler.  The run is the iterate of a step on the states (`sstep`,
  `wstep_toC`, `runC_iter`); one period (`1608` rounds) is checked by the kernel
  (`per_11`, `cov_11`), and the two robots never share a node (`apart_11`), so the run is also
  one of the paper's exclusive model.
* `not_questionOn_11`: the impossibility of `lb_Bramas2023Chirality_grid_fsync_perpetual_chirality_1`
  restricted to the class `{11 × 11}` is **false** in the generated model.

The obligation itself (`QuestionOn` on the class of all grids) is untouched: `mwAlgo` fails on
every grid with an even side (`search/grid-perpetual/check_marker_walker.py`: every odd × odd
grid with sides `5..21` is explored, no grid with an even side is). Whether some two-colour
algorithm explores every grid is settled elsewhere: `twoColAlgo_solves` in
`GridPerpetualTwoColourTableSolves.lean` proves that one does (every `m × n` grid with
`m, n ≥ 2`), so the obligation on the class of all grids is refuted there; see also
`proof/grid-perpetual-chirality-theorem3-plan.md`.

Linkage (audit task 327): class (d), superseded by `twoColAlgo_solves`
(`GridPerpetualTwoColourTableSolves.lean`). `mwAlgo_solves_11` and `not_questionOn_11` are
stated in the generated model `assemblePerpChirality` of `grid-fsync-perpetual-chirality`, for
the class `{11 × 11}` only; they prove no generated row and do not refute the obligation
`obligation_lb_Bramas2023Chirality_grid_fsync_perpetual_chirality_1` (catalogue record
`exploration-luminous/grid-fsync-perpetual-chirality/lower_bound/Bramas2023Chirality#eb751469b5cdc6163909a578db8e668cf8bc4af274725d0703ad183c37dad7e5`),
which quantifies over all grids. The file is kept as a historical certificate; its statements
are unchanged.

**The rule** (frame: for a robot on a side, the wall is "up" and "right" is clockwise along
the side; in the open, directions are relative to the other robot `p`):
* free (no wall, no robot seen): stay, flip the colour (the marker);
* in the open, the other robot at `p`: colour `0` seeing `1`: step to `p` (follow); `1` seeing
  `0`: step away from `p` (lead); `0` seeing `0`: step to `p + 1`, become `1`; `1` seeing `1`:
  step to `p + 3`;
* on a side, alone: step clockwise, flip the colour (the walker); in a corner, alone: colour
  `0` steps clockwise and becomes `1`, colour `1` stays and becomes `0`;
* on a side with the other robot: the six entries of `sideRule` (arrival, split, and the three
  meetings);
* anything else (towers, two walls not in a corner, a corner with a robot): stay.
-/

namespace MobilityMatters.Theorems.GridPerpetualMarkerWalker

open MobilityMatters.Formalization
open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir rot nbrPos Move allNodes)
open MobilityMatters.Assemble.LuminousGrid (GCell GBot GConfig countG contentG nbhdG GridAlgo
  StartOnGrid)
open MobilityMatters.Assemble.LuminousGridVariants (rots canonR viewR stepC runC AdmissibleC moveG)
open MobilityMatters.Assemble.LuminousGridPerpetual

/-! ## The rule -/

/-- What the rule distinguishes in a node: a wall, an empty node, one robot of colour `0`,
one robot of colour `1`, anything else (a tower). -/
inductive Cl where
  | wall
  | emp
  | r0
  | r1
  | oth
  deriving DecidableEq

instance : Fintype Cl := ⟨{.wall, .emp, .r0, .r1, .oth}, by intro x; cases x <;> simp⟩

/-- The class of a content (two colours). -/
def cl : GCell → Cl
  | .wall => .wall
  | .node l => if l = [0, 0] then .emp else if l = [1, 0] then .r0
    else if l = [0, 1] then .r1 else .oth

/-- A tower on the robot's own node. -/
def tw : GCell → Bool
  | .wall => false
  | .node l => decide (2 ≤ l.sum)

def isR : Cl → Bool
  | .r0 => true
  | .r1 => true
  | .oth => true
  | _ => false

/-- The directions of the walls, and of the occupied neighbours. -/
def wl (g : Dir → Cl) : List Dir := (List.finRange 4).filter fun d => decide (g d = .wall)
def ol (g : Dir → Cl) : List Dir := (List.finRange 4).filter fun d => isR (g d)

/-- In the open, the other robot (class `o`) at `p`. -/
def openRule (col : Fin 2) (o : Cl) (p : Dir) : Fin 2 × Move :=
  match col.val, o with
  | 0, .r1 => (0, .step p)
  | 1, .r0 => (1, .step (p + 2))
  | 0, .r0 => (1, .step (p + 1))
  | 1, .r1 => (1, .step (p + 3))
  | _, _ => (col, .stay)

/-- On a side (the wall at `w`), the other robot (class `o`) at `w + rel`: `rel = 1` on the
right (clockwise), `2` below, `3` on the left. -/
def sideRule (col : Fin 2) (o : Cl) (rel w : Dir) : Fin 2 × Move :=
  match col.val, o, rel.val with
  | 1, .r0, 2 => (1, .step (w + 1))   -- arrival of the leader: clockwise
  | 1, .r0, 3 => (0, .step (w + 1))   -- split: the walker leaves clockwise
  | 0, .r1, 1 => (0, .step (w + 2))   -- split: the marker steps in
  | 0, .r1, 2 => (0, .step (w + 2))   -- meeting (1, 0): the run inwards
  | 0, .r0, 2 => (0, .step (w + 1))   -- meeting (0, 0): one step clockwise
  | 1, .r1, 2 => (0, .step (w + 3))   -- meeting (1, 1): one step counterclockwise
  | _, _, _ => (col, .stay)

/-- Alone in a corner whose walls are `w` and `w + 1`. -/
def cornerAlone (col : Fin 2) (w : Dir) : Fin 2 × Move :=
  if col = 0 then (1, .step (w + 2)) else (0, .stay)

/-- **The rule** on a neighbourhood, in the frame of the view. -/
def Mw (col : Fin 2) (tow : Bool) (g : Dir → Cl) : Fin 2 × Move :=
  if tow then (col, .stay) else
  match wl g, ol g with
  | [], [] => (col + 1, .stay)
  | [], [p] => openRule col (g p) p
  | [w], [] => (col + 1, .step (w + 1))
  | [w], [p] => sideRule col (g p) (p - w) w
  | [a, b], [] =>
    if b = a + 1 then cornerAlone col a else if a = b + 1 then cornerAlone col b
    else (col, .stay)
  | _, _ => (col, .stay)

/-- A move read through a frame. -/
def mvMap (ρ : Dir → Dir) (a : Fin 2 × Move) : Fin 2 × Move :=
  (a.1, match a.2 with
    | .stay => .stay
    | .step d => .step (ρ d))

def g4 (a b c d : Cl) : Dir → Cl := fun j =>
  if j.val = 0 then a else if j.val = 1 then b else if j.val = 2 then c else d

lemma g4_eta (g : Dir → Cl) : g = g4 (g 0) (g 1) (g 2) (g 3) := by
  funext j
  fin_cases j <;> rfl

/-- **The rule commutes with the rotations** (checked on all `2 · 2 · 5⁴ · 4` cases). -/
lemma Mw_rot4 : ∀ (col : Fin 2) (tow : Bool) (a b c d : Cl) (k : Dir),
    mvMap (rot k) (Mw col tow (fun j => g4 a b c d (rot k j))) = Mw col tow (g4 a b c d) := by
  decide +kernel

lemma Mw_rot (col : Fin 2) (tow : Bool) (g : Dir → Cl) (k : Dir) :
    mvMap (rot k) (Mw col tow (fun j => g (rot k j))) = Mw col tow g := by
  rw [g4_eta g]
  exact Mw_rot4 _ _ _ _ _ _ _

/-! ## The algorithm and frame independence -/

/-- A state: the node and colour of robot `0`, the node and colour of robot `1`. -/
structure S where
  a : ℕ × ℕ
  ca : Fin 2
  b : ℕ × ℕ
  cb : Fin 2
  deriving DecidableEq

def toC (s : S) : GConfig 2 2 := fun i => if i = 0 then ⟨s.a, s.ca⟩ else ⟨s.b, s.cb⟩

/-- The start: a run heading north in column `1`, the colour `1` ahead (row `m - 2`), the
colour `0` behind (row `m - 1`). -/
def s0 (m : ℕ) : S := ⟨(m - 1, 1), 0, (m - 2, 1), 1⟩

/-- **The marker–walker algorithm**: two robots, two colours, the rule `Mw` on the classes of
the canonical view. -/
def mwAlgo : GridAlgo where
  robots := 2
  colours := 2
  robots_pos := by norm_num
  colours_pos := by norm_num
  rule v := Mw v.own (tw v.self) (fun j => cl (v.nb j))
  start m _ := toC (s0 m)

lemma rots_rot {ρ : Dir → Dir} (h : ρ ∈ rots) : ∃ k, ρ = rot k := by
  simp only [rots, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

lemma moveG_mvMap (m n : ℕ) (pos : ℕ × ℕ) (a : Fin 2 × Move) (ρ : Dir → Dir) :
    moveG m n pos a ρ = moveG m n pos (mvMap ρ a) id := by
  obtain ⟨c, mv⟩ := a
  cases mv <;> rfl

/-- **Frame independence**: under any admissible rotation, the move in the world is the rule
applied to the neighbourhood in the world frame. -/
lemma world_move (m n : ℕ) (pos : ℕ × ℕ) (col : Fin 2) (tow : Bool) (N : Dir → GCell)
    (ρ : Dir → Dir) (hρ : ρ ∈ rots) (hreal : ∀ j, N (ρ j) = canonR N j) :
    moveG m n pos (Mw col tow (fun j => cl (canonR N j))) ρ =
      moveG m n pos (Mw col tow (fun d => cl (N d))) id := by
  have : (fun j => cl (canonR N j)) = fun j => cl (N (ρ j)) := by
    funext j; rw [← hreal j]
  rw [this]
  obtain ⟨k, rfl⟩ := rots_rot hρ
  rw [moveG_mvMap, Mw_rot col tow (fun d => cl (N d)) k]

/-- The step in the world frame. -/
def wstep (m n : ℕ) (c : GConfig 2 2) : GConfig 2 2 := fun i =>
  moveG m n (c i).pos
    (Mw (c i).col (tw (contentG c (c i).pos)) (fun d => cl (nbhdG m n c (c i).pos d))) id

lemma stepC_world (m n : ℕ) (σ : Fin mwAlgo.robots → Dir → Dir) (c : GConfig 2 2)
    (hσ : ∀ i, σ i ∈ rots ∧ ∀ j, nbhdG m n c (c i).pos (σ i j) = canonR (nbhdG m n c (c i).pos) j) :
    stepC mwAlgo m n σ c = wstep m n c :=
  funext fun i => world_move m n _ _ _ _ _ (hσ i).1 (hσ i).2

/-! ## The step on states -/

/-- The content of the node `q` in the configuration of a state. -/
def fc (s : S) (q : ℕ × ℕ) : GCell :=
  .node [(if s.a = q ∧ s.ca = 0 then 1 else 0) + (if s.b = q ∧ s.cb = 0 then 1 else 0),
    (if s.a = q ∧ s.ca = 1 then 1 else 0) + (if s.b = q ∧ s.cb = 1 then 1 else 0)]

lemma countG_two {k : ℕ} (c : GConfig k 2) (q : ℕ × ℕ) (j : Fin k) :
    countG c q j = (if (c 0).pos = q ∧ (c 0).col = j then 1 else 0) +
      (if (c 1).pos = q ∧ (c 1).col = j then 1 else 0) := by
  unfold countG
  rw [Finset.card_filter, Fin.sum_univ_two]

lemma contentG_toC (s : S) (q : ℕ × ℕ) : contentG (toC s) q = fc s q := by
  unfold contentG fc
  simp only [List.ofFn_succ, List.ofFn_zero, countG_two]
  rfl

/-- The neighbourhood of `p` in the configuration of a state. -/
def fn (m n : ℕ) (s : S) (p : ℕ × ℕ) (d : Dir) : GCell :=
  match nbrPos m n p d with
  | none => .wall
  | some q => fc s q

lemma nbhdG_toC (m n : ℕ) (s : S) (p : ℕ × ℕ) : nbhdG m n (toC s) p = fn m n s p := by
  funext d
  unfold nbhdG fn
  cases nbrPos m n p d with
  | none => rfl
  | some q => exact contentG_toC s q

/-- The move of a robot at `p` of colour `c` in the state `s`. -/
def mv (m n : ℕ) (s : S) (p : ℕ × ℕ) (c : Fin 2) : GBot 2 :=
  moveG m n p (Mw c (tw (fc s p)) (fun d => cl (fn m n s p d))) id

/-- **The step on states.** -/
def sstep (m n : ℕ) (s : S) : S :=
  match mv m n s s.a s.ca, mv m n s s.b s.cb with
  | ⟨pa, ca⟩, ⟨pb, cb⟩ => ⟨pa, ca, pb, cb⟩

lemma wstep_toC (m n : ℕ) (s : S) : wstep m n (toC s) = toC (sstep m n s) := by
  funext i
  fin_cases i
  · show moveG m n s.a (Mw s.ca (tw (contentG (toC s) s.a))
        (fun d => cl (nbhdG m n (toC s) s.a d))) id = _
    rw [contentG_toC, nbhdG_toC]
    show mv m n s s.a s.ca = _
    unfold sstep toC
    rcases mv m n s s.a s.ca with ⟨pa, ca⟩
    rcases mv m n s s.b s.cb with ⟨pb, cb⟩
    rfl
  · show moveG m n s.b (Mw s.cb (tw (contentG (toC s) s.b))
        (fun d => cl (nbhdG m n (toC s) s.b d))) id = _
    rw [contentG_toC, nbhdG_toC]
    show mv m n s s.b s.cb = _
    unfold sstep toC
    rcases mv m n s s.a s.ca with ⟨pa, ca⟩
    rcases mv m n s s.b s.cb with ⟨pb, cb⟩
    rfl

/-- **The run is the iterate of `sstep`**, for every admissible scheduler. -/
theorem runC_iter (m n : ℕ) (σ : ℕ → Fin mwAlgo.robots → Dir → Dir)
    (hσ : AdmissibleC mwAlgo m n σ) :
    ∀ t, runC mwAlgo m n σ t = toC ((sstep m n)^[t] (s0 m)) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have hσt := hσ t
    rw [ih] at hσt
    show stepC mwAlgo m n (σ t) (runC mwAlgo m n σ t) = _
    rw [ih, stepC_world m n (σ t) _ hσt, wstep_toC, Function.iterate_succ_apply']

/-! ## Perpetual exploration from a periodic orbit -/

/-- The nodes of the robots along the first `P` rounds cover the grid. -/
def covers (m n P : ℕ) (s : S) : Bool :=
  let orb := List.iterate (sstep m n) s P
  (List.range m).all fun x => (List.range n).all fun y =>
    orb.any fun u => decide (u.a = (x, y)) || decide (u.b = (x, y))

/-- **A periodic orbit that covers the grid explores it perpetually.** -/
theorem perp_of_periodic (m n P : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (hP : 0 < P)
    (hper : (sstep m n)^[P] (s0 m) = s0 m) (hcov : covers m n P (s0 m) = true) :
    PerpC mwAlgo m n := by
  refine ⟨fun i => ?_, fun σ hσ => ?_⟩
  · fin_cases i
    · show m - 1 < m ∧ 1 < n; omega
    · show m - 2 < m ∧ 1 < n; omega
  · intro u hu t
    obtain ⟨x, y⟩ := u
    have hu' : x < m ∧ y < n := by simpa [allNodes, Finset.mem_product] using hu
    unfold covers at hcov
    simp only [List.all_eq_true, List.mem_range, List.any_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hcov
    obtain ⟨v, hv, hvu⟩ := hcov x hu'.1 y hu'.2
    obtain ⟨r, hr, rfl⟩ := List.mem_iterate.1 hv
    have hfix : ((sstep m n)^[P])^[t] (s0 m) = s0 m := Function.iterate_fixed hper t
    refine ⟨r + P * t, by nlinarith, ?_⟩
    rw [runC_iter m n σ hσ, Function.iterate_add_apply, Function.iterate_mul, hfix]
    rcases hvu with h | h
    · exact ⟨⟨0, by decide⟩, h⟩
    · exact ⟨⟨1, by decide⟩, h⟩

/-! ## The `11 × 11` grid -/

-- the kernel evaluates 1608 nested rounds
set_option maxRecDepth 200000

/-- One period: `1608` rounds bring the start back. -/
lemma per_11 : (sstep 11 11)^[1608] (s0 11) = s0 11 := by decide +kernel

/-- The period covers the grid. -/
lemma cov_11 : covers 11 11 1608 (s0 11) = true := by decide +kernel

/-- The two robots are never on the same node (so the run is one of the exclusive model of
[Bramas2023Chirality] as well). -/
lemma apart_11 : (List.iterate (sstep 11 11) (s0 11) 1608).all (fun u => decide (u.a ≠ u.b)) =
    true := by
  decide +kernel

/-- **Two robots with two colours explore the `11 × 11` grid perpetually** (FSYNC, `φ = 1`,
common chirality), for every admissible scheduler. -/
theorem mwAlgo_solves_11 : PerpC mwAlgo 11 11 :=
  perp_of_periodic 11 11 1608 (by norm_num) (by norm_num) (by norm_num) per_11 cov_11

/-- In every round of every admissible run on the `11 × 11` grid, the robots are on two
different nodes. -/
theorem mwAlgo_exclusive_11 (σ : ℕ → Fin mwAlgo.robots → Dir → Dir)
    (hσ : AdmissibleC mwAlgo 11 11 σ) (t : ℕ) :
    (runC mwAlgo 11 11 σ t ⟨0, by decide⟩).pos ≠ (runC mwAlgo 11 11 σ t ⟨1, by decide⟩).pos := by
  have hall := apart_11
  simp only [List.all_eq_true, decide_eq_true_eq] at hall
  have hfix : ((sstep 11 11)^[1608])^[t / 1608] (s0 11) = s0 11 :=
    Function.iterate_fixed per_11 _
  have ht : t = t % 1608 + 1608 * (t / 1608) := (Nat.mod_add_div t 1608).symm
  have hmem : (sstep 11 11)^[t % 1608] (s0 11) ∈ List.iterate (sstep 11 11) (s0 11) 1608 :=
    List.mem_iterate.2 ⟨t % 1608, Nat.mod_lt _ (by norm_num), rfl⟩
  rw [runC_iter 11 11 σ hσ, ht, Function.iterate_add_apply, Function.iterate_mul, hfix]
  exact hall _ hmem

/-! ## In the generated model -/

/-- The `11 × 11` grid, an instance of the generated model. -/
def w11 : assemblePerpChirality.World := ⟨(11, 11), by norm_num, by norm_num⟩

/-- **The impossibility of Theorem 3 restricted to the `11 × 11` grid is false** in the
generated model: two robots with two colours meet the goal there.  So a proof of
`lb_Bramas2023Chirality_grid_fsync_perpetual_chirality_1` must choose its grid with care (the
paper takes an even side). -/
theorem not_questionOn_11 :
    ¬ QuestionOn assemblePerpChirality (fun w => w.1 = (11, 11)) (Bound.exact 2)
      (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite := by
  intro h
  apply h
  refine ⟨mwAlgo, fun _ => rfl, fun _ => le_rfl, trivial, trivial,
    ⟨w11, ⟨by decide, by decide⟩, rfl⟩, ?_⟩
  rintro ⟨⟨m, n⟩, hmn⟩ _ hw
  simp only at hw
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
  exact mwAlgo_solves_11

end MobilityMatters.Theorems.GridPerpetualMarkerWalker

#print axioms MobilityMatters.Theorems.GridPerpetualMarkerWalker.mwAlgo_solves_11
#print axioms MobilityMatters.Theorems.GridPerpetualMarkerWalker.mwAlgo_exclusive_11
#print axioms MobilityMatters.Theorems.GridPerpetualMarkerWalker.not_questionOn_11
