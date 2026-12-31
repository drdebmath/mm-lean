module

public import MobilityMatters.Theorems.GridPerpetualVTwo22

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

/-!
# Two robots with two colours explore every grid perpetually (`φ = 1`, chirality): the table

Linkage (audit task 327): class (b), a supporting file (the rule `Rw`, the step, tours) of the
`GridPerpetualTwoColourTable{Walk,Main,Thin,Two,Solves}` family; its user is `twoColAlgo_solves`
(`GridPerpetualTwoColourTableSolves.lean`, class (a)), which the bridge
`Survey/ExplorationLuminous/GeneratedGridPerpetualRefute.lean` (`twoColAlgo_admitted`) uses to
refute `obligation_lb_Bramas2023Chirality_grid_fsync_perpetual_chirality_1` (record
`exploration-luminous/grid-fsync-perpetual-chirality/lower_bound/Bramas2023Chirality#eb751469b5cdc6163909a578db8e668cf8bc4af274725d0703ad183c37dad7e5`).
Also used by
`GridPerpetualTwoColourTableWalk.lean` and `Survey/ExplorationLuminous/GridTwoColourFixed*`.

[Bramas2023Chirality], Theorem 3, says that two robots with two colours cannot explore every
grid perpetually (FSYNC, visibility `φ = 1`, common chirality).  This file and its companions
(`GridPerpetualTwoColourTableWalk.lean`, `…Main.lean`, `…Thin.lean`, `…Two.lean` and
`…Solves.lean`, which holds the final theorem `twoColAlgo_solves`) prove the
contrary in the generated model of `grid-fsync-perpetual-chirality`
(`Assemble/LuminousGridPerpetual.lean`): a table of **30 views** with **two colours** explores
every `m × n` grid with `m, n ≥ 2`.

The table was found by a bounded search (`search/grid-perpetual-local/local_search.c`; the Lean
table `tab` is printed by `search/grid-perpetual-local/gen_lean_table.py` from
`found_6_10.txt`).  The three claims of this sentence are checked by the Python scripts named
here, not by Lean.  It is exclusive (no tower, no edge swap), and it never moves at a symmetric
view, so it is also an algorithm of the paper's model; moreover it explores from **every**
placement of the local pattern "colour `0` next to colour `1`"
(`search/grid-perpetual-local/validate_local.py`, every grid with sides `2..24`), so its set of
initial configurations is locally defined in the sense of the paper's §2.7.

This file:
* **the rule** `Rw`, in the codes of the search (`wt`: open / side / corner; `rel`: where the
  other robot is; `act`: the colour and the move in the frame of the walls, or of the other
  robot); `Rw_rot` (`decide`): it commutes with the rotations, so the scheduler's rotation never
  matters (`stepC_world`);
* **the step on states** `nextS` (two robots: node and colour each), `wstep_toC`, `runC_iter`;
* **the symmetries**: the quarter turn `sigS` of the grid (`nextS_sigma`), the exchange of the
  robots (`nextS_swap`);
* **tours** (`Tour`): the run goes from one state to another and occupies a set of nodes on the
  way; tours compose (`tour_trans`) and are carried by the quarter turn (`tour_sigma`);
* `perpC_of_tour`: a tour from the start back to the start that occupies every node gives
  perpetual exploration.
-/

namespace MobilityMatters.Theorems.GridPerpetualTwoColourTable

open MobilityMatters.Formalization
open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir rot nbrPos Move allNodes)
open MobilityMatters.Assemble.LuminousGrid (GCell GBot GConfig countG contentG nbhdG GridAlgo
  StartOnGrid)
open MobilityMatters.Assemble.LuminousGridVariants (rots canonR viewR stepC runC AdmissibleC moveG)
open MobilityMatters.Assemble.LuminousGridPerpetual
open MobilityMatters.Theorems.GridPerpetualVTwo22 (sig nbr_sig sig_lt)
open MobilityMatters.Theorems.GridPerpetualVOne32 (nb0 nb1 nb2 nb3 nbr_cases)

/-! ## The rule -/

/-- What the rule distinguishes in a node: a wall, an empty node, one robot of colour `0`, one
robot of colour `1`, anything else (two robots). -/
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

/-- **The table** (`search/grid-perpetual-local/found_6_10.txt`, printed by
`gen_lean_table.py`): `(wt, rel, own, oc) ↦ (colour, move code)`.
* `wt`: `0` no wall (open), `1` one wall (side), `2` two walls (corner);
* `rel`: `0` alone; in the open `2`: the other robot is a neighbour; on a side `2` below
  (opposite the wall), `3` on the left, `4` on the right (right = clockwise along the side);
  in a corner `2` on the clockwise neighbour, `3` on the counterclockwise one;
* `own`, `oc`: the robot's colour and the other robot's;
* the move code: in the open `0` stay, `1 … 4` towards the other robot turned by `0 … 3`
  quarters clockwise; on a side `0` stay, `1` right, `2` down, `3` left; in a corner `0` stay,
  `1` clockwise, `2` counterclockwise. -/
def tab : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, 0, 0, 0 => some (1, 0)
  | 0, 0, 1, 0 => some (1, 0)
  | 0, 2, 0, 0 => some (1, 2)
  | 0, 2, 0, 1 => some (0, 2)
  | 0, 2, 1, 0 => some (1, 4)
  | 0, 2, 1, 1 => some (1, 1)
  | 1, 0, 0, 0 => some (0, 1)
  | 1, 0, 1, 0 => some (1, 3)
  | 1, 2, 0, 0 => some (1, 1)
  | 1, 2, 0, 1 => some (0, 3)
  | 1, 2, 1, 0 => some (1, 1)
  | 1, 2, 1, 1 => some (1, 1)
  | 1, 3, 0, 0 => some (1, 0)
  | 1, 3, 0, 1 => some (0, 1)
  | 1, 3, 1, 0 => some (0, 1)
  | 1, 3, 1, 1 => some (1, 2)
  | 1, 4, 0, 0 => some (0, 2)
  | 1, 4, 0, 1 => some (0, 1)
  | 1, 4, 1, 0 => some (1, 3)
  | 1, 4, 1, 1 => some (0, 2)
  | 2, 0, 0, 0 => some (1, 2)
  | 2, 0, 1, 0 => some (0, 1)
  | 2, 2, 0, 0 => some (0, 0)
  | 2, 2, 0, 1 => some (0, 1)
  | 2, 2, 1, 0 => some (0, 1)
  | 2, 2, 1, 1 => some (0, 0)
  | 2, 3, 0, 0 => some (0, 1)
  | 2, 3, 0, 1 => some (0, 1)
  | 2, 3, 1, 0 => some (0, 1)
  | 2, 3, 1, 1 => some (1, 1)
  | _, _, _, _ => none

/-- A move code as a direction. -/
def dn (k : ℕ) : Dir := ⟨k % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The action of the table at the view `(wt, rel, own, oc)`, whose frame is anchored at `an`
(the wall of a side, the first wall clockwise of a corner, the other robot in the open). -/
def act (wt rel : ℕ) (own : Fin 2) (oc : ℕ) (an : Dir) : Fin 2 × Move :=
  match tab wt rel own.val oc with
  | none => (own, .stay)
  | some (c, mv) =>
    (if c = 0 then 0 else 1,
      if mv = 0 then .stay
      else if wt = 0 then (if rel < 2 then .stay else .step (an + dn (mv - 1)))
      else if wt = 1 then .step (an + dn mv)
      else .step (an + dn (mv + 1)))

/-- The colour code of a robot's class. -/
def ocOf : Cl → ℕ
  | .r1 => 1
  | _ => 0

/-- On a side with the wall at `w`, the code of the direction `p` of the other robot. -/
def sideRel (p w : Dir) : ℕ := if p = w + 2 then 2 else if p = w + 3 then 3 else 4

/-- The anchor of a corner with walls `a < b`: the wall whose clockwise neighbour is a wall. -/
def cornerOf (a b : Dir) : Option Dir :=
  if b = a + 1 then some a else if a = b + 1 then some b else none

/-- **The rule** on a neighbourhood, in the frame of the view. -/
def Rw (col : Fin 2) (tow : Bool) (g : Dir → Cl) : Fin 2 × Move :=
  if tow then (col, .stay) else
  match wl g, ol g with
  | [], [] => act 0 0 col 0 0
  | [], [p] => if g p = .oth then (col, .stay) else act 0 2 col (ocOf (g p)) p
  | [w], [] => act 1 0 col 0 w
  | [w], [p] => if g p = .oth then (col, .stay) else act 1 (sideRel p w) col (ocOf (g p)) w
  | [a, b], [] =>
    match cornerOf a b with
    | some w => act 2 0 col 0 w
    | none => (col, .stay)
  | [a, b], [p] =>
    match cornerOf a b with
    | some w =>
      if g p = .oth then (col, .stay) else act 2 (if p = w + 2 then 2 else 3) col (ocOf (g p)) w
    | none => (col, .stay)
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
lemma Rw_rot4 : ∀ (col : Fin 2) (tow : Bool) (a b c d : Cl) (k : Dir),
    mvMap (rot k) (Rw col tow (fun j => g4 a b c d (rot k j))) = Rw col tow (g4 a b c d) := by
  decide +kernel

lemma Rw_rot (col : Fin 2) (tow : Bool) (g : Dir → Cl) (k : Dir) :
    mvMap (rot k) (Rw col tow (fun j => g (rot k j))) = Rw col tow g := by
  rw [g4_eta g]
  exact Rw_rot4 _ _ _ _ _ _ _

lemma mvMap_rot_comp : ∀ (a b : Dir) (x : Fin 2 × Move),
    mvMap (rot a) (mvMap (rot b) x) = mvMap (rot (b + a)) x := by
  intro a b x
  obtain ⟨c, mv⟩ := x
  cases mv with
  | stay => rfl
  | step d =>
    simp only [mvMap, Move.step.injEq, Prod.mk.injEq, true_and]
    revert a b d; decide

lemma mvMap_rot0 (x : Fin 2 × Move) : mvMap (rot 0) x = x := by
  obtain ⟨c, mv⟩ := x
  cases mv with
  | stay => rfl
  | step d =>
    simp only [mvMap, Move.step.injEq, Prod.mk.injEq, true_and]
    revert d; decide

/-- The rule on a neighbourhood turned by a quarter. -/
lemma Rw_rot1 (col : Fin 2) (tow : Bool) (g : Dir → Cl) :
    Rw col tow (fun j => g (rot 1 j)) = mvMap (rot 3) (Rw col tow g) := by
  rw [← Rw_rot col tow g 1, mvMap_rot_comp]
  exact (mvMap_rot0 _).symm

/-! ## States, the step on states, frame independence -/

/-- A state: the node and colour of robot `0`, the node and colour of robot `1`. -/
structure St where
  p : ℕ × ℕ
  a : Fin 2
  q : ℕ × ℕ
  b : Fin 2
  deriving DecidableEq

def toC (s : St) : GConfig 2 2 := fun i => if i = 0 then ⟨s.p, s.a⟩ else ⟨s.q, s.b⟩

/-- The content of the node `x` in the configuration of a state. -/
def fc (s : St) (x : ℕ × ℕ) : GCell :=
  .node [(if s.p = x ∧ s.a = 0 then 1 else 0) + (if s.q = x ∧ s.b = 0 then 1 else 0),
    (if s.p = x ∧ s.a = 1 then 1 else 0) + (if s.q = x ∧ s.b = 1 then 1 else 0)]

lemma countG_two {k : ℕ} (c : GConfig k 2) (x : ℕ × ℕ) (j : Fin k) :
    countG c x j = (if (c 0).pos = x ∧ (c 0).col = j then 1 else 0) +
      (if (c 1).pos = x ∧ (c 1).col = j then 1 else 0) := by
  unfold countG
  rw [Finset.card_filter, Fin.sum_univ_two]

lemma contentG_toC (s : St) (x : ℕ × ℕ) : contentG (toC s) x = fc s x := by
  unfold contentG fc
  simp only [List.ofFn_succ, List.ofFn_zero, countG_two]
  rfl

/-- The neighbourhood of `x` in the configuration of a state. -/
def fn (m n : ℕ) (s : St) (x : ℕ × ℕ) (d : Dir) : GCell :=
  match nbrPos m n x d with
  | none => .wall
  | some y => fc s y

lemma nbhdG_toC (m n : ℕ) (s : St) (x : ℕ × ℕ) : nbhdG m n (toC s) x = fn m n s x := by
  funext d
  unfold nbhdG fn
  cases nbrPos m n x d with
  | none => rfl
  | some y => exact contentG_toC s y

/-- The move of a robot on `x` of colour `c` in the state `s`. -/
def mvR (m n : ℕ) (s : St) (x : ℕ × ℕ) (c : Fin 2) : GBot 2 :=
  moveG m n x (Rw c (tw (fc s x)) (fun d => cl (fn m n s x d))) id

/-- **The step on states.** -/
def nextS (m n : ℕ) (s : St) : St :=
  ⟨(mvR m n s s.p s.a).pos, (mvR m n s s.p s.a).col, (mvR m n s s.q s.b).pos,
    (mvR m n s s.q s.b).col⟩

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
    moveG m n pos (Rw col tow (fun j => cl (canonR N j))) ρ =
      moveG m n pos (Rw col tow (fun d => cl (N d))) id := by
  have : (fun j => cl (canonR N j)) = fun j => cl (N (ρ j)) := by
    funext j; rw [← hreal j]
  rw [this]
  obtain ⟨k, rfl⟩ := rots_rot hρ
  rw [moveG_mvMap, Rw_rot col tow (fun d => cl (N d)) k]

/-- The step in the world frame. -/
def wstep (m n : ℕ) (c : GConfig 2 2) : GConfig 2 2 := fun i =>
  moveG m n (c i).pos
    (Rw (c i).col (tw (contentG c (c i).pos)) (fun d => cl (nbhdG m n c (c i).pos d))) id

lemma wstep_toC (m n : ℕ) (s : St) : wstep m n (toC s) = toC (nextS m n s) := by
  funext i
  fin_cases i
  · show moveG m n s.p (Rw s.a (tw (contentG (toC s) s.p))
        (fun d => cl (nbhdG m n (toC s) s.p d))) id = _
    rw [contentG_toC, nbhdG_toC]
    rfl
  · show moveG m n s.q (Rw s.b (tw (contentG (toC s) s.q))
        (fun d => cl (nbhdG m n (toC s) s.q d))) id = _
    rw [contentG_toC, nbhdG_toC]
    rfl

/-! ## The quarter turn and the exchange of the robots

`sig A B` sends the `A × B` grid onto the `B × A` grid, `(r, c) ↦ (B - 1 - c, r)`
(`GridPerpetualVTwo22.sig`); `ψ = σ ∘ σ` is the half turn of the `A × B` grid. -/

def sigS (A B : ℕ) (s : St) : St := ⟨sig A B s.p, s.a, sig A B s.q, s.b⟩

def swap (s : St) : St := ⟨s.q, s.b, s.p, s.a⟩

/-- The half turn of the `A × B` grid. -/
def psiS (A B : ℕ) (s : St) : St := sigS B A (sigS A B s)

/-- Both robots on the `A × B` grid. -/
def OnG (A B : ℕ) (s : St) : Prop := s.p.1 < A ∧ s.p.2 < B ∧ s.q.1 < A ∧ s.q.2 < B

instance (A B : ℕ) (s : St) : Decidable (OnG A B s) := by unfold OnG; infer_instance

lemma onG_sig {A B : ℕ} {s : St} (h : OnG A B s) : OnG B A (sigS A B s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨(sig_lt A B _ h1 h2).1, (sig_lt A B _ h1 h2).2, (sig_lt A B _ h3 h4).1,
    (sig_lt A B _ h3 h4).2⟩

lemma sig_inj {A B : ℕ} {x y : ℕ × ℕ} (hx : x.2 < B) (hy : y.2 < B) (h : sig A B x = sig A B y) :
    x = y := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only [sig, Prod.mk.injEq] at h hx hy ⊢
  omega

lemma fc_sig {A B : ℕ} {s : St} (h : OnG A B s) {x : ℕ × ℕ} (hx : x.2 < B) :
    fc (sigS A B s) (sig A B x) = fc s x := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 : (sig A B s.p = sig A B x) ↔ s.p = x :=
    ⟨fun e => sig_inj h2 hx e, fun e => by rw [e]⟩
  have e2 : (sig A B s.q = sig A B x) ↔ s.q = x :=
    ⟨fun e => sig_inj h4 hx e, fun e => by rw [e]⟩
  simp only [fc, sigS, e1, e2]

lemma nbr_lt {A B : ℕ} {x y : ℕ × ℕ} {d : Dir} (h : nbrPos A B x d = some y) :
    y.1 < A ∧ y.2 < B :=
  ⟨(nbr_cases A B x y d h).1, (nbr_cases A B x y d h).2.1⟩

lemma fn_sig {A B : ℕ} {s : St} (h : OnG A B s) {x : ℕ × ℕ} (hx1 : x.1 < A) (hx2 : x.2 < B)
    (d : Dir) : fn B A (sigS A B s) (sig A B x) (rot 3 d) = fn A B s x d := by
  unfold fn
  rw [nbr_sig A B x hx1 hx2 d]
  cases hy : nbrPos A B x d with
  | none => rfl
  | some y => exact fc_sig h (nbr_lt hy).2

lemma tw_fc_sig {A B : ℕ} {s : St} (h : OnG A B s) {x : ℕ × ℕ} (hx : x.2 < B) :
    tw (fc (sigS A B s) (sig A B x)) = tw (fc s x) := by
  rw [fc_sig h hx]

lemma rot3_rot1 : ∀ j : Dir, rot 3 (rot 1 j) = j := by decide

lemma mvR_sig {A B : ℕ} {s : St} (h : OnG A B s) {x : ℕ × ℕ} (hx1 : x.1 < A) (hx2 : x.2 < B)
    (c : Fin 2) :
    mvR B A (sigS A B s) (sig A B x) c = ⟨sig A B (mvR A B s x c).pos, (mvR A B s x c).col⟩ := by
  unfold mvR
  rw [tw_fc_sig h hx2]
  have hg : (fun d => cl (fn B A (sigS A B s) (sig A B x) d)) =
      fun j => cl (fn A B s x (rot 1 j)) := by
    funext j
    show cl (fn B A (sigS A B s) (sig A B x) j) = cl (fn A B s x (rot 1 j))
    rw [← fn_sig h hx1 hx2 (rot 1 j), rot3_rot1]
  have key : Rw c (tw (fc s x)) (fun d => cl (fn B A (sigS A B s) (sig A B x) d)) =
      mvMap (rot 3) (Rw c (tw (fc s x)) (fun d => cl (fn A B s x d))) := by
    rw [hg]; exact Rw_rot1 c _ (fun d => cl (fn A B s x d))
  rw [key]
  generalize Rw c (tw (fc s x)) (fun d => cl (fn A B s x d)) = t
  obtain ⟨c', mv⟩ := t
  cases mv with
  | stay => rfl
  | step d =>
    simp only [mvMap, moveG, id]
    rw [nbr_sig A B x hx1 hx2]
    cases nbrPos A B x d <;> rfl

/-- **`nextS` commutes with the quarter turn.** -/
theorem nextS_sigma {A B : ℕ} {s : St} (h : OnG A B s) :
    nextS B A (sigS A B s) = sigS A B (nextS A B s) := by
  have h' := h
  obtain ⟨h1, h2, h3, h4⟩ := h'
  unfold nextS sigS
  simp only
  have e1 := mvR_sig h h1 h2 s.a
  have e2 := mvR_sig h h3 h4 s.b
  simp only [sigS] at e1 e2
  rw [e1, e2]

lemma fc_swap (s : St) (x : ℕ × ℕ) : fc (swap s) x = fc s x := by
  unfold fc swap
  simp only
  rw [Nat.add_comm (if s.q = x ∧ s.b = 0 then 1 else 0),
    Nat.add_comm (if s.q = x ∧ s.b = 1 then 1 else 0)]

lemma nextS_swap (m n : ℕ) (s : St) : nextS m n (swap s) = swap (nextS m n s) := by
  have hf : fc (swap s) = fc s := funext (fc_swap s)
  have hn : fn m n (swap s) = fn m n s := by
    funext x d; unfold fn; cases nbrPos m n x d <;> simp [hf]
  have hm : mvR m n (swap s) = mvR m n s := by
    funext x c; unfold mvR; rw [hf, hn]
  show nextS m n (swap s) = swap (nextS m n s)
  unfold nextS
  rw [hm]
  rfl

lemma iter_swap (m n k : ℕ) (s : St) : (nextS m n)^[k] (swap s) = swap ((nextS m n)^[k] s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, nextS_swap, ih]

lemma swap_swap (s : St) : swap (swap s) = s := rfl

lemma moveG_lt {m n : ℕ} {x : ℕ × ℕ} (hx1 : x.1 < m) (hx2 : x.2 < n) (a : Fin 2 × Move) :
    (moveG m n x a id).pos.1 < m ∧ (moveG m n x a id).pos.2 < n := by
  obtain ⟨c, mv⟩ := a
  cases mv with
  | stay => exact ⟨hx1, hx2⟩
  | step d =>
    simp only [moveG, id]
    cases hy : nbrPos m n x d with
    | none => exact ⟨hx1, hx2⟩
    | some y => exact nbr_lt hy

lemma onG_next {m n : ℕ} {s : St} (h : OnG m n s) : OnG m n (nextS m n s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨(moveG_lt h1 h2 _).1, (moveG_lt h1 h2 _).2, (moveG_lt h3 h4 _).1, (moveG_lt h3 h4 _).2⟩

lemma onG_iter {m n : ℕ} {s : St} (h : OnG m n s) (k : ℕ) : OnG m n ((nextS m n)^[k] s) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact onG_next ih

lemma onG_swap {m n : ℕ} {s : St} (h : OnG m n s) : OnG m n (swap s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h3, h4, h1, h2⟩

lemma iter_sigma {A B : ℕ} {s : St} (h : OnG A B s) (k : ℕ) :
    (nextS B A)^[k] (sigS A B s) = sigS A B ((nextS A B)^[k] s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, nextS_sigma (onG_iter h k), Function.iterate_succ_apply']

/-! ## Tours

`Tour m n s t V`: from `s`, the run reaches `t` (or `t` with the robots exchanged), and every node
of `V` is occupied on the way. -/

def Occ (s : St) (v : ℕ × ℕ) : Prop := s.p = v ∨ s.q = v

def Tour (m n : ℕ) (s t : St) (V : ℕ × ℕ → Prop) : Prop :=
  ∃ k, ((nextS m n)^[k] s = t ∨ (nextS m n)^[k] s = swap t) ∧
    ∀ v, V v → ∃ i ≤ k, Occ ((nextS m n)^[i] s) v

lemma occ_swap {s : St} {v : ℕ × ℕ} : Occ (swap s) v ↔ Occ s v := by
  unfold Occ swap; simp only; tauto

lemma tour_swap_start {m n : ℕ} {s t : St} {V : ℕ × ℕ → Prop} (h : Tour m n s t V) :
    Tour m n (swap s) t V := by
  obtain ⟨k, hk, hc⟩ := h
  refine ⟨k, ?_, fun v hv' => ?_⟩
  · rw [iter_swap]
    rcases hk with e | e <;> rw [e]
    · exact Or.inr rfl
    · exact Or.inl rfl
  · obtain ⟨i, hi, ho⟩ := hc v hv'
    exact ⟨i, hi, by rw [iter_swap]; exact occ_swap.mpr ho⟩

lemma tour_swap_end {m n : ℕ} {s t : St} {V : ℕ × ℕ → Prop} (h : Tour m n s t V) :
    Tour m n s (swap t) V := by
  obtain ⟨k, hk, hc⟩ := h
  refine ⟨k, ?_, hc⟩
  rcases hk with e | e
  · exact Or.inr (by rw [e]; rfl)
  · exact Or.inl e

lemma tour_mono {m n : ℕ} {s t : St} {V W : ℕ × ℕ → Prop} (h : Tour m n s t V)
    (hW : ∀ v, W v → V v) : Tour m n s t W := by
  obtain ⟨k, hk, hc⟩ := h
  exact ⟨k, hk, fun v hw => hc v (hW v hw)⟩

lemma tour_trans {m n : ℕ} {s t u : St} {V W : ℕ × ℕ → Prop} (h1 : Tour m n s t V)
    (h2 : Tour m n t u W) : Tour m n s u (fun v => V v ∨ W v) := by
  obtain ⟨k, hk, hc⟩ := h1
  have h2' : Tour m n ((nextS m n)^[k] s) u W := by
    rcases hk with e | e
    · rw [e]; exact h2
    · rw [e]; exact tour_swap_start h2
  obtain ⟨l, hl, hd⟩ := h2'
  refine ⟨l + k, ?_, fun v hvw => ?_⟩
  · rw [Function.iterate_add_apply]; exact hl
  · rcases hvw with hV | hW
    · obtain ⟨i, hi, ho⟩ := hc v hV
      exact ⟨i, by omega, ho⟩
    · obtain ⟨i, hi, ho⟩ := hd v hW
      refine ⟨i + k, by omega, ?_⟩
      rw [Function.iterate_add_apply]; exact ho

lemma tour_refl (m n : ℕ) (s : St) : Tour m n s s (fun v => Occ s v) :=
  ⟨0, Or.inl rfl, fun v hv => ⟨0, le_rfl, hv⟩⟩

lemma tour_of_eq {m n : ℕ} {s t : St} (h : s = t) : Tour m n s t (fun _ => False) :=
  ⟨0, Or.inl h, fun v hv => hv.elim⟩

/-- A walk through explicit states. -/
lemma tour_walk {m n : ℕ} (st : ℕ → St) (k : ℕ) (h : ∀ i < k, nextS m n (st i) = st (i + 1)) :
    Tour m n (st 0) (st k) (fun v => ∃ i ≤ k, Occ (st i) v) := by
  have hit : ∀ i ≤ k, (nextS m n)^[i] (st 0) = st i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega), h i (by omega)]
  refine ⟨k, Or.inl (hit k le_rfl), fun v ⟨i, hi, ho⟩ => ⟨i, hi, ?_⟩⟩
  rw [hit i hi]; exact ho

/-- One step. -/
lemma tour_step {m n : ℕ} {s t : St} (h : nextS m n s = t) :
    Tour m n s t (fun v => Occ s v ∨ Occ t v) := by
  refine ⟨1, Or.inl h, fun v hv => ?_⟩
  rcases hv with hv | hv
  · exact ⟨0, by omega, hv⟩
  · exact ⟨1, le_rfl, by rw [Function.iterate_one, h]; exact hv⟩

/-- **Tours are carried by the quarter turn.** -/
theorem tour_sigma {A B : ℕ} {s t : St} {V : ℕ × ℕ → Prop} (hs : OnG A B s) (h : Tour A B s t V) :
    Tour B A (sigS A B s) (sigS A B t) (fun v => ∃ u, V u ∧ sig A B u = v) := by
  obtain ⟨k, hk, hc⟩ := h
  refine ⟨k, ?_, fun v ⟨u, hu, hvu⟩ => ?_⟩
  · rw [iter_sigma hs k]
    rcases hk with e | e <;> rw [e]
    · exact Or.inl rfl
    · exact Or.inr rfl
  · obtain ⟨i, hi, ho⟩ := hc u hu
    refine ⟨i, hi, ?_⟩
    rw [iter_sigma hs i, ← hvu]
    rcases ho with e | e
    · left; show sig A B _ = _; rw [e]
    · right; show sig A B _ = _; rw [e]

/-- The half turn of a node of the `A × B` grid. -/
def psi (A B : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := sig B A (sig A B x)

lemma psi_eq (A B : ℕ) (x : ℕ × ℕ) (h1 : x.1 < A) (h2 : x.2 < B) :
    psi A B x = (A - 1 - x.1, B - 1 - x.2) := by
  obtain ⟨r, c⟩ := x
  simp only [psi, sig, Prod.mk.injEq] at h1 h2 ⊢

lemma psiS_eq (A B : ℕ) (s : St) (h : OnG A B s) :
    psiS A B s = ⟨(A - 1 - s.p.1, B - 1 - s.p.2), s.a, (A - 1 - s.q.1, B - 1 - s.q.2), s.b⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold psiS sigS
  simp only
  rw [show sig B A (sig A B s.p) = psi A B s.p from rfl, psi_eq A B s.p h1 h2,
    show sig B A (sig A B s.q) = psi A B s.q from rfl, psi_eq A B s.q h3 h4]

/-- **Tours are carried by the half turn.** -/
theorem tour_psi {A B : ℕ} {s t : St} {V : ℕ × ℕ → Prop} (hs : OnG A B s) (h : Tour A B s t V) :
    Tour A B (psiS A B s) (psiS A B t) (fun v => ∃ u, V u ∧ psi A B u = v) := by
  have h2 := tour_sigma (onG_sig hs) (tour_sigma hs h)
  refine tour_mono h2 (fun v ⟨u, hu, hv⟩ => ⟨sig A B u, ⟨u, hu, rfl⟩, hv⟩)

lemma psiS_psiS {A B : ℕ} {s : St} (h : OnG A B s) : psiS A B (psiS A B s) = s := by
  have h' : OnG A B (psiS A B s) := onG_sig (onG_sig h)
  rw [psiS_eq A B _ h', psiS_eq A B _ h]
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨⟨r, c⟩, a, ⟨r', c'⟩, b⟩ := s
  simp only at h1 h2 h3 h4 ⊢
  congr 1 <;> simp only [Prod.mk.injEq] <;> omega

lemma onG_psi {A B : ℕ} {s : St} (h : OnG A B s) : OnG A B (psiS A B s) :=
  onG_sig (onG_sig h)

/-! ## Perpetual exploration from a closed tour -/

/-- **A closed tour that occupies every node gives perpetual exploration**: if, from `s`, the
run comes back to `s` (or to `s` with the robots exchanged) and occupies every node of the grid
on the way, then every node is occupied infinitely often. -/
theorem often_of_tour {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {s : St}
    (h : Tour m n s s (fun v => v.1 < m ∧ v.2 < n)) :
    ∀ v : ℕ × ℕ, v.1 < m → v.2 < n → ∀ t, ∃ t', t ≤ t' ∧ Occ ((nextS m n)^[t'] s) v := by
  obtain ⟨k, hk, hc⟩ := h
  have hk0 : k ≠ 0 := by
    rintro rfl
    have occ0 : ∀ v : ℕ × ℕ, v.1 < m → v.2 < n → Occ s v := by
      intro v h1 h2
      obtain ⟨i, hi, ho⟩ := hc v ⟨h1, h2⟩
      have : i = 0 := by omega
      subst this; simpa using ho
    have a := occ0 (0, 0) (by simp; omega) (by simp; omega)
    have b := occ0 (0, 1) (by simp; omega) (by simp; omega)
    have c := occ0 (1, 0) (by simp; omega) (by simp; omega)
    unfold Occ at a b c
    rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
      simp_all [Prod.ext_iff]
  have hloop : (nextS m n)^[2 * k] s = s := by
    rcases hk with e | e
    · rw [two_mul, Function.iterate_add_apply, e, e]
    · rw [two_mul, Function.iterate_add_apply, e, iter_swap, e, swap_swap]
  have hfix : ∀ j, (nextS m n)^[2 * k * j] s = s := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show 2 * k * (j + 1) = 2 * k + 2 * k * j by ring, Function.iterate_add_apply, ih,
        hloop]
  intro v hv1 hv2 t
  obtain ⟨i, hi, ho⟩ := hc v ⟨hv1, hv2⟩
  refine ⟨i + 2 * k * t, by nlinarith [Nat.one_le_iff_ne_zero.mpr hk0], ?_⟩
  rw [Function.iterate_add_apply, hfix]
  exact ho

end MobilityMatters.Theorems.GridPerpetualTwoColourTable
