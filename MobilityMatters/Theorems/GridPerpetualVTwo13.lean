module

public import MobilityMatters.Theorems.GridPerpetualVTwo22

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

/-!
# `V^two_13`: three oblivious robots explore every grid perpetually (`φ = 2`, chirality)

Linkage (audit task 328): class (a), a proof of a generated row, in the generated model
`model_grid_fsync_perpetual_chirality_phi2`.  The bridge is
`Survey/ExplorationLuminous/GeneratedGridPerpetualVTwo13.lean` (`vTwo13_admitted` from
`vTwo13_solves`): `result_three_oblivious_phi2`
(`obligation_Bramas2023Chirality_grid_fsync_perpetual_chirality_phi2_1`, record
`exploration-luminous/grid-fsync-perpetual-chirality-phi2/result/Bramas2023Chirality#1bb68e41477ec19f965709194c227820f382104ee87622305225ef1b53f4e82a`).
Reachable (root import).

The algorithm `V^two_13` of Bramas, Lafourcade and Devismes ([Bramas2023Chirality], §5.2,
Figs. 23–30, Theorem 7), on the grid model of `Assemble/LuminousGridPerpetual.lean` (`φ = 2`: the
twelve nodes at distance one or two, a common chirality, the canonical view is the least of the
four rotated copies, the scheduler's frames are rotations that realise it; FSYNC; transparent
robots; one colour, so the robots are oblivious).

* **The rule** (`Rv`): the twelve pictures of Figs. 23, 24, 26, 28 and 30 (`pics`), as drawn: a
  node is a robot, an empty node, a wall, a hatched node (a wall or an empty node) or a node
  hidden behind a robot (`×`, anything, so the rule reads the transparent view as the paper's
  opaque one); every picture in every rotation, and the robot takes the move they give.  The
  transcription is `search/grid-perpetual/vtwo13.py`; `vtwo13_lean.py` generates `pics` and checks
  that no two fitting pictures disagree on any of the 6399 views three robots on distinct nodes
  can produce.  **No correction is needed**: as transcribed, the paper's rules explore every
  grid from `3 × 3` to `13 × 13` from the start below, without towers and without two robots
  crossing an edge (`vtwo13.py`).
* **Frame independence** (`Rv_rot`): the rule tries the four rotations and keeps the move only if
  the fitting pictures agree, so it commutes with the rotations (`pick_rot`, a `decide` on four
  optional moves); the step of the model is the step in the world frame (`stepR2_world`), and with
  three robots on distinct nodes it is `nextS`, which reads only the relative positions of the
  other two robots and the walls (`gW3`, `bitsOf`, `wstep_cfg`).  The robots are anonymous:
  `nextS` commutes with their renaming (`nextS_perm`), and the tours end up to a renaming.
* **The walk** (at least four rows and four columns): the shape `<` (`Ast r c`: the tip on
  `(r + 1, c)`, the arms on `(r, c + 1)` and `(r + 2, c + 1)`) crosses the grid eastwards
  (Fig. 23, `step_E1`), turns at the east wall into the shape `L` one row lower (Figs. 25–26,
  `step_T1`), which crosses the grid westwards (Fig. 24, `step_E2`) and turns at the west wall into
  `<` (Figs. 27–28, `step_T2`, `step_T3`); each band moves one row down.  In the bottom rows `<`
  turns back at the corner without changing its shape (Figs. 29–30, `step_T4`) into its image by
  the half turn `ψ` of the grid, and the way back is the image of the way out by `ψ`
  (`tour_psi`).  **Three rows**: `<` crosses the grid and turns at the corner in three rounds
  (`step_K1`–`step_K3`; Fig. 26a needs an empty node two steps behind the tip, so the turn of the
  three columns differs from the general one).  **Three columns and more rows**: the three-row
  walk turned by a quarter (`tour_sigma`).  Each step is a `decide` on the wall patterns it can
  see (`fE10`, …).
* **The start** (the model designates one per grid): `<` in the top-left corner, the tip on
  `(1, 0)`, the arms on `(0, 1)` and `(2, 1)` (a configuration of the paper's locally defined set,
  the `<` shapes); on a grid with three columns and more rows, the same start turned by a quarter.
-/

namespace MobilityMatters.Theorems.GridPerpetualVTwo13

open MobilityMatters.Formalization
open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir rot nbrPos Move allNodes)
open MobilityMatters.Assemble.LuminousGrid (GCell GBot GConfig countG contentG)
open MobilityMatters.Assemble.LuminousGridVariants (rots moveG offs hat cellAt)
open MobilityMatters.Assemble.LuminousGridPerpetual
open MobilityMatters.Theorems.GridPerpetualVTwo22 (offsF perm r1 hat_perm perm_perm perm_inv
  perm_inj find_unique find_none mvRot rot_rot Bits bitsOf inb inb_iff relIdx relIdx_eq
  relIdx_spec relIdx_sig offsF_inj offsF_ne offsF_bd sig rotB offsF_perm3 inb_rot bits_sig
  nbr_sig sig_lt vecI nbr_eq offsF_vals)

/-! ## Views on the twelve indices -/

/-- What the rule distinguishes in a node: a wall, an empty node, one robot, anything else. -/
inductive Cls where
  | wall
  | emp
  | rob
  | robX
  deriving DecidableEq

/-- The class of a content (one colour). -/
def cls : GCell → Cls
  | .wall => .wall
  | .node l => if l = [0] then .emp else if l = [1] then .rob else .robX

/-- A view: the classes of the twelve nodes, in the order of `offs`. -/
abbrev V12 := Fin 12 → Cls

/-- A node of a picture: a robot, an empty node, a wall, a wall or an empty node (the paper's
hatched nodes), anything (the paper's nodes hidden behind a robot, `×`). -/
inductive Cn where
  | R
  | E
  | W
  | A
  | X

def okC : Cn → Cls → Bool
  | .R, c => c == .rob
  | .E, c => c == .emp
  | .W, c => c == .wall
  | .A, c => c == .wall || c == .emp
  | .X, _ => true

/-- A picture of the paper: the twelve nodes (in the order of `offs`) and the move. -/
structure Pic where
  cells : List Cn
  mv : Move

/-- **The pictures of `V^two_13`** ([Bramas2023Chirality], §5.2, Figs. 23, 24, 26, 28, 30), as
drawn (directions: `0` north, `1` east, `2` south, `3` west); generated by
`search/grid-perpetual/vtwo13_lean.py` from the transcription `vtwo13.py`. -/
def pics : List Pic := [
  -- 23a
  ⟨[.A, .A, .E, .R, .A, .A, .E, .E, .A, .E, .R, .A], .step 1⟩,
  -- 23b
  ⟨[.A, .A, .A, .A, .A, .E, .E, .A, .R, .E, .E, .R], .step 1⟩,
  -- 23c
  ⟨[.R, .R, .E, .E, .A, .E, .E, .A, .A, .A, .A, .A], .step 1⟩,
  -- 24a
  ⟨[.X, .E, .R, .A, .X, .R, .A, .A, .E, .E, .A, .A], .step 3⟩,
  -- 24b
  ⟨[.A, .E, .E, .R, .A, .E, .R, .X, .E, .E, .E, .A], .step 3⟩,
  -- 24c
  ⟨[.A, .A, .A, .A, .E, .E, .A, .A, .R, .R, .A, .X], .step 3⟩,
  -- 26a
  ⟨[.A, .E, .E, .R, .E, .E, .E, .W, .E, .E, .R, .E], .step 2⟩,
  -- 26b
  ⟨[.A, .A, .A, .W, .A, .E, .W, .W, .R, .E, .W, .R], .step 2⟩,
  -- 28a
  ⟨[.A, .W, .E, .R, .W, .W, .R, .X, .W, .E, .E, .A], .step 2⟩,
  -- 28b
  ⟨[.X, .W, .R, .E, .W, .W, .E, .A, .W, .A, .A, .A], .step 1⟩,
  -- 30a
  ⟨[.E, .E, .E, .R, .A, .E, .E, .W, .E, .E, .R, .W], .step 0⟩,
  -- 30b
  ⟨[.R, .R, .E, .W, .A, .E, .W, .W, .W, .W, .W, .W], .step 3⟩]

/-- The picture fits the view. -/
def fitsP (p : Pic) (g : V12) : Bool :=
  (List.finRange 12).all fun i => okC (p.cells.getD i.val .X) (g i)

/-- The world move of the first picture that fits the view turned by `rot k`. -/
def mvAt (g : V12) (k : Dir) : Option Move :=
  (pics.find? fun p => fitsP p fun i => g (perm k i)).map fun p => mvRot k p.mv

/-- The move when the moves found agree; otherwise (none, or a conflict) stay. -/
def pick (l : List (Option Move)) : Move :=
  match (l.filterMap id).dedup with
  | [x] => x
  | _ => .stay

/-- **The rule of `V^two_13`** on a view: every picture in every rotation; the robot takes the
move of the pictures that fit (they never disagree on a view that three robots produce,
`vtwo13_lean.py`), and stays if none fits. -/
def Rv (g : V12) : Move := pick [mvAt g 0, mvAt g 1, mvAt g 2, mvAt g 3]

/-! ## Frame independence -/

/-- The moves, a finite type. -/
def moveEquiv : Option Dir ≃ Move where
  toFun o := match o with
    | none => .stay
    | some d => .step d
  invFun mv := match mv with
    | .stay => none
    | .step d => some d
  left_inv o := by cases o <;> rfl
  right_inv mv := by cases mv <;> rfl

instance : Fintype Move := Fintype.ofEquiv _ moveEquiv

lemma mvAt_perm (g : V12) (a k : Dir) :
    (mvAt (fun x => g (perm a x)) k).map (mvRot a) = mvAt g (k + a) := by
  unfold mvAt
  have h : (fun p => fitsP p fun i => g (perm a (perm k i))) =
      (fun p => fitsP p fun i => g (perm (k + a) i)) := by
    funext p; congr 1; funext i; rw [perm_perm]
  rw [h, Option.map_map]
  congr 1
  funext p
  show mvRot a (mvRot k p.mv) = mvRot (k + a) p.mv
  cases p.mv with
  | stay => rfl
  | step d => simp only [mvRot, rot_rot]

lemma pick_rot : ∀ (a : Dir) (x0 x1 x2 x3 : Option Move),
    mvRot a (pick [x0, x1, x2, x3]) =
      pick [(![x0, x1, x2, x3] (0 - a)).map (mvRot a), (![x0, x1, x2, x3] (1 - a)).map (mvRot a),
        (![x0, x1, x2, x3] (2 - a)).map (mvRot a), (![x0, x1, x2, x3] (3 - a)).map (mvRot a)] := by
  decide +kernel

lemma vec4 {α : Type} (f : Dir → α) : ∀ y : Dir, ![f 0, f 1, f 2, f 3] y = f y := by
  intro y; fin_cases y <;> rfl

/-- **The rule commutes with the rotations.** -/
theorem Rv_rot (g : V12) (a : Dir) : mvRot a (Rv (fun x => g (perm a x))) = Rv g := by
  unfold Rv
  rw [pick_rot a]
  simp only [vec4 (fun k => mvAt (fun x => g (perm a x)) k), mvAt_perm, sub_add_cancel]


/-! ## The view in the world frame -/

/-- The view read off a list of twelve contents. -/
def g12 (l : List GCell) : V12 := fun i => cls (at2 l i.val)

/-- The view of the node `p` in the world frame. -/
def gWorld {r : ℕ} (m n : ℕ) (c : GConfig 1 r) (p : ℕ × ℕ) : V12 := fun i =>
  cls (cellAt m n c ((p.1 : ℤ) + (offsF i).1) ((p.2 : ℤ) + (offsF i).2))

lemma at2_copy2 {r : ℕ} (m n : ℕ) (c : GConfig 1 r) (p : ℕ × ℕ) (ρ : Dir → Dir) (i : Fin 12) :
    at2 (copy2 m n c p ρ) i.val =
      cellAt m n c ((p.1 : ℤ) + (hat ρ (offsF i)).1) ((p.2 : ℤ) + (hat ρ (offsF i)).2) := by
  unfold at2 copy2 offsF
  rw [List.getElem?_map]
  have h : offs[i.val]? = some (offs.get ⟨i.val, by have := i.isLt; simp [offs]⟩) := by
    simp
  rw [h]
  rfl

lemma g12_copy2 {r : ℕ} (m n : ℕ) (c : GConfig 1 r) (p : ℕ × ℕ) (k : Dir) :
    g12 (copy2 m n c p (rot k)) = fun i => gWorld m n c p (perm k i) := by
  funext i
  unfold g12 gWorld
  rw [at2_copy2, hat_perm]

lemma moveG_rot (m n : ℕ) (pos : ℕ × ℕ) (col : Fin 1) (mv : Move) (k : Dir) :
    moveG m n pos (col, mv) (rot k) = moveG m n pos (col, mvRot k mv) id := by
  cases mv <;> rfl

/-- **Frame independence**: the move of a robot in the world, under any rotation that realises
its canonical view, is the move of the rule on its view in the world. -/
lemma world_move {r : ℕ} (m n : ℕ) (c : GConfig 1 r) (p : ℕ × ℕ) (ρ : Dir → Dir)
    (hρ : ρ ∈ rots) (hreal : copy2 m n c p ρ = canon2R m n c p) :
    moveG m n p ((0 : Fin 1), Rv (g12 (canon2R m n c p))) ρ =
      moveG m n p ((0 : Fin 1), Rv (gWorld m n c p)) id := by
  obtain ⟨k, rfl⟩ := MobilityMatters.Theorems.GridPerpetualVOne32.rots_rot hρ
  rw [← hreal, g12_copy2, moveG_rot, Rv_rot]

/-! ## Three robots -/

/-- **Three robots**, by their positions (one colour). -/
abbrev St := Fin 3 → ℕ × ℕ

def cfg (s : St) : GConfig 1 3 := fun i => ⟨s i, 0⟩

/-- The view of a robot that sees the other robots at the indices `jq`, `jr` (if they are in
its view), with the walls `b`. -/
def gW3 (jq jr : Option (Fin 12)) (b : Bits) : V12 := fun i =>
  if jq = some i ∨ jr = some i then .rob else if inb b i then .emp else .wall

/-- The move of the robot on `p` that sees the two others on `q` and `r`. -/
def robMove (m n : ℕ) (p q r : ℕ × ℕ) : ℕ × ℕ :=
  (moveG m n p ((0 : Fin 1), Rv (gW3 (relIdx p q) (relIdx p r) (bitsOf m n p))) id).pos

/-- The two other robots. -/
def o1 : Fin 3 → Fin 3 := ![1, 0, 0]
def o2 : Fin 3 → Fin 3 := ![2, 2, 1]

/-- **One round of three robots.** -/
def nextS (m n : ℕ) (s : St) : St := fun i => robMove m n (s i) (s (o1 i)) (s (o2 i))

lemma gW3_comm (jq jr : Option (Fin 12)) (b : Bits) : gW3 jq jr b = gW3 jr jq b := by
  funext i; unfold gW3; simp only [or_comm]

lemma robMove_comm (m n : ℕ) (p q r : ℕ × ℕ) : robMove m n p q r = robMove m n p r q := by
  unfold robMove; rw [gW3_comm]

lemma others_perm : ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 3),
    (π (o1 i) = o1 (π i) ∧ π (o2 i) = o2 (π i)) ∨ (π (o1 i) = o2 (π i) ∧ π (o2 i) = o1 (π i)) := by
  decide

/-- **The round does not depend on the names of the robots.** -/
lemma nextS_perm (m n : ℕ) (s : St) (π : Equiv.Perm (Fin 3)) :
    nextS m n (s ∘ π) = nextS m n s ∘ π := by
  funext i
  show robMove m n (s (π i)) (s (π (o1 i))) (s (π (o2 i))) =
    robMove m n (s (π i)) (s (o1 (π i))) (s (o2 (π i)))
  rcases others_perm π i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, robMove_comm]

lemma iter_perm (m n k : ℕ) (s : St) (π : Equiv.Perm (Fin 3)) :
    (nextS m n)^[k] (s ∘ π) = (nextS m n)^[k] s ∘ π := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, nextS_perm, ih]

/-- **The three robots are on the grid, on three distinct nodes.** -/
def Valid (m n : ℕ) (s : St) : Prop :=
  (∀ i, (s i).1 < m ∧ (s i).2 < n) ∧ Function.Injective s

lemma valid_perm {m n : ℕ} {s : St} (π : Equiv.Perm (Fin 3)) :
    Valid m n (s ∘ π) ↔ Valid m n s := by
  unfold Valid
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun a b h => ?_⟩
    · have := h1 (π.symm i); simpa using this
    · have := @h2 (π.symm a) (π.symm b) (by simpa using h)
      simpa using this
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => h1 (π i), h2.comp π.injective⟩

/-- The class of a node in the configuration of three robots on distinct nodes. -/
lemma cls_cfg (s : St) (hs : Function.Injective s) (z : ℕ × ℕ) :
    cls (contentG (cfg s) z) = if z = s 0 ∨ z = s 1 ∨ z = s 2 then .rob else .emp := by
  have h01 : s 0 ≠ s 1 := fun h => absurd (hs h) (by decide)
  have h02 : s 0 ≠ s 2 := fun h => absurd (hs h) (by decide)
  have h12 : s 1 ≠ s 2 := fun h => absurd (hs h) (by decide)
  unfold contentG countG cfg
  simp only [List.ofFn_succ, List.ofFn_zero, Finset.card_filter, Fin.sum_univ_three]
  by_cases a : s 0 = z <;> by_cases b : s 1 = z <;> by_cases c : s 2 = z <;>
    simp_all [cls, eq_comm]

/-- **The view of a robot**: the other robots at their relative indices, walls where the grid
ends. -/
lemma gWorld_of {c : GConfig 1 3} (m n : ℕ) (p q r : ℕ × ℕ)
    (hc : ∀ z, cls (contentG c z) = if z = p ∨ z = q ∨ z = r then .rob else .emp)
    (hp : p.1 < m ∧ p.2 < n) (hq : q.1 < m ∧ q.2 < n) (hr : r.1 < m ∧ r.2 < n) :
    gWorld m n c p = gW3 (relIdx p q) (relIdx p r) (bitsOf m n p) := by
  funext i
  unfold gWorld gW3 cellAt
  have hne0 := offsF_ne i
  have key : ∀ x : ℕ × ℕ, (relIdx p x = some i ↔
      ((x.1 : ℤ) = p.1 + (offsF i).1 ∧ (x.2 : ℤ) = p.2 + (offsF i).2)) := by
    intro x
    exact ⟨relIdx_spec, fun ⟨h1, h2⟩ => relIdx_eq h1 h2⟩
  by_cases hin : 0 ≤ (p.1 : ℤ) + (offsF i).1 ∧ (p.1 : ℤ) + (offsF i).1 < m ∧
      0 ≤ (p.2 : ℤ) + (offsF i).2 ∧ (p.2 : ℤ) + (offsF i).2 < n
  · rw [ite_eq_left hin, hc]
    simp only [key q, key r, (inb_iff m n p hp.1 hp.2 i).mpr hin, ite_true]
    have hzp : ¬ ((((p.1 : ℤ) + (offsF i).1).toNat, ((p.2 : ℤ) + (offsF i).2).toNat) = p) := by
      intro h
      apply hne0
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only at h1 h2
      apply Prod.ext <;> simp only <;> omega
    have eqv : ∀ x : ℕ × ℕ, ((((p.1 : ℤ) + (offsF i).1).toNat, ((p.2 : ℤ) + (offsF i).2).toNat) =
        x ↔ ((x.1 : ℤ) = p.1 + (offsF i).1 ∧ (x.2 : ℤ) = p.2 + (offsF i).2)) := by
      intro x
      constructor
      · intro h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only at h1 h2
        omega
      · intro ⟨h1, h2⟩
        apply Prod.ext <;> simp only <;> omega
    simp only [eqv q, eqv r, hzp, false_or]
  · rw [ite_eq_right hin]
    have hq' : ¬ ((q.1 : ℤ) = p.1 + (offsF i).1 ∧ (q.2 : ℤ) = p.2 + (offsF i).2) := by
      intro ⟨h1, h2⟩; apply hin; omega
    have hr' : ¬ ((r.1 : ℤ) = p.1 + (offsF i).1 ∧ (r.2 : ℤ) = p.2 + (offsF i).2) := by
      intro ⟨h1, h2⟩; apply hin; omega
    have hb : inb (bitsOf m n p) i = false := by
      cases h : inb (bitsOf m n p) i
      · rfl
      · exact absurd ((inb_iff m n p hp.1 hp.2 i).mp h) hin
    simp only [key q, key r, hb, hq', hr', or_self, ite_false, Bool.false_eq_true]
    rfl

/-- **The step in the world frame**: every robot applies `Rv` to its view in the world. -/
def wstep (m n : ℕ) (c : GConfig 1 3) : GConfig 1 3 := fun i =>
  moveG m n (c i).pos ((0 : Fin 1), Rv (gWorld m n c (c i).pos)) id

lemma gbot_eta (x : GBot 1) : x = ⟨x.pos, 0⟩ := by
  cases x with
  | mk p c => congr; exact Subsingleton.elim _ _

/-- **One round of three robots in the world frame** is `nextS`. -/
theorem wstep_cfg (m n : ℕ) (s : St) (hv : Valid m n s) :
    wstep m n (cfg s) = cfg (nextS m n s) := by
  obtain ⟨hg, hinj⟩ := hv
  have hc := cls_cfg s hinj
  funext i
  rw [gbot_eta (wstep m n (cfg s) i)]
  show (⟨(moveG m n (s i) ((0 : Fin 1), Rv (gWorld m n (cfg s) (s i))) id).pos, 0⟩ : GBot 1) =
    ⟨robMove m n (s i) (s (o1 i)) (s (o2 i)), 0⟩
  unfold robMove
  rw [gWorld_of m n _ _ _ _ (hg i) (hg _) (hg _)]
  intro z
  rw [hc z]
  fin_cases i <;> simp only [o1, o2] <;>
    by_cases h0 : z = s 0 <;> by_cases h1 : z = s 1 <;> by_cases h2 : z = s 2 <;> simp [h0, h1, h2]


/-! ## The quarter turn of the grid

`sig A B` sends the `A × B` grid onto the `B × A` grid, `(r, c) ↦ (B - 1 - c, r)`.  Since the
rule commutes with the rotations, `nextS` commutes with it (`nextS_sigma`). -/

def sigS (A B : ℕ) (s : St) : St := fun i => sig A B (s i)

lemma offsF_perm1 : ∀ i : Fin 12, offsF (perm 1 i) = ((offsF i).2, -(offsF i).1) := by
  decide +kernel

lemma relIdx_sig' {A B : ℕ} {p q : ℕ × ℕ} (hp : p.2 < B) (hq : q.2 < B) :
    relIdx (sig A B p) (sig A B q) = (relIdx p q).map (perm 3) := by
  cases h : relIdx p q with
  | some j => exact relIdx_sig hp hq h
  | none =>
    cases h' : relIdx (sig A B p) (sig A B q) with
    | none => rfl
    | some j' =>
      exfalso
      obtain ⟨h1, h2⟩ := relIdx_spec h'
      have e := offsF_perm1 j'
      have : relIdx p q = some (perm 1 j') := by
        apply relIdx_eq
        · rw [e]; simp only [sig] at h1 h2 ⊢; omega
        · rw [e]; simp only [sig] at h1 h2 ⊢; omega
      rw [h] at this
      cases this

lemma gW3_rot (jq jr : Option (Fin 12)) (b : Bits) :
    Rv (gW3 (jq.map (perm 3)) (jr.map (perm 3)) (rotB b)) = mvRot 3 (Rv (gW3 jq jr b)) := by
  rw [← Rv_rot (gW3 (jq.map (perm 3)) (jr.map (perm 3)) (rotB b)) 3]
  congr 2
  funext i
  unfold gW3
  rw [inb_rot]
  have e : ∀ o : Option (Fin 12), (o.map (perm 3) = some (perm 3 i)) ↔ o = some i := by
    intro o
    cases o with
    | none => simp
    | some j =>
      simp only [Option.map_some, Option.some.injEq]
      exact ⟨fun h => perm_inj 3 h, fun h => by rw [h]⟩
  simp only [e]

lemma robMove_sig (A B : ℕ) (p q r : ℕ × ℕ) (hp1 : p.1 < A) (hp2 : p.2 < B) (hq : q.2 < B)
    (hr : r.2 < B) :
    robMove B A (sig A B p) (sig A B q) (sig A B r) = sig A B (robMove A B p q r) := by
  unfold robMove
  rw [relIdx_sig' hp2 hq, relIdx_sig' hp2 hr, bits_sig A B p hp1 hp2, gW3_rot]
  generalize Rv (gW3 (relIdx p q) (relIdx p r) (bitsOf A B p)) = mv
  cases mv with
  | stay => rfl
  | step d =>
    simp only [mvRot, moveG, id]
    rw [nbr_sig A B p hp1 hp2]
    cases nbrPos A B p d <;> rfl

lemma valid_sig {A B : ℕ} {s : St} (h : Valid A B s) : Valid B A (sigS A B s) := by
  obtain ⟨hg, hinj⟩ := h
  refine ⟨fun i => sig_lt A B _ (hg i).1 (hg i).2, fun a b hab => hinj ?_⟩
  have h1 := congrArg Prod.fst hab
  have h2 := congrArg Prod.snd hab
  simp only [sigS, sig] at h1 h2
  have := hg a
  have := hg b
  apply Prod.ext <;> omega

/-- **`nextS` commutes with the quarter turn.** -/
theorem nextS_sigma {A B : ℕ} {s : St} (h : Valid A B s) :
    nextS B A (sigS A B s) = sigS A B (nextS A B s) := by
  obtain ⟨hg, -⟩ := h
  funext i
  exact robMove_sig A B _ _ _ (hg i).1 (hg i).2 (hg _).2 (hg _).2

/-! ## Tours

`Tour m n s t V`: from `s`, the run reaches `t` up to the names of the robots, the robots stay
on three distinct nodes all along, and every node of `V` is occupied on the way. -/

def Occ (s : St) (v : ℕ × ℕ) : Prop := ∃ i, s i = v

def Tour (m n : ℕ) (s t : St) (V : ℕ × ℕ → Prop) : Prop :=
  ∃ k, (∃ π : Equiv.Perm (Fin 3), (nextS m n)^[k] s = t ∘ π) ∧
    (∀ i ≤ k, Valid m n ((nextS m n)^[i] s)) ∧ ∀ v, V v → ∃ i ≤ k, Occ ((nextS m n)^[i] s) v

lemma occ_perm {s : St} {v : ℕ × ℕ} (π : Equiv.Perm (Fin 3)) : Occ (s ∘ π) v ↔ Occ s v :=
  ⟨fun ⟨i, h⟩ => ⟨π i, h⟩, fun ⟨i, h⟩ => ⟨π.symm i, by simpa using h⟩⟩

section tours

variable {m n : ℕ}

lemma tour_perm_start {s t : St} {V : ℕ × ℕ → Prop} (π : Equiv.Perm (Fin 3))
    (h : Tour m n s t V) : Tour m n (s ∘ π) t V := by
  obtain ⟨k, ⟨π', hk⟩, hv, hc⟩ := h
  refine ⟨k, ⟨π.trans π', ?_⟩, fun i hi => ?_, fun v hv' => ?_⟩
  · rw [iter_perm, hk]; rfl
  · rw [iter_perm]; exact (valid_perm π).mpr (hv i hi)
  · obtain ⟨i, hi, ho⟩ := hc v hv'
    exact ⟨i, hi, by rw [iter_perm]; exact (occ_perm π).mpr ho⟩

lemma tour_rel {s t u : St} {V : ℕ × ℕ → Prop} (h : Tour m n s t V) (π : Equiv.Perm (Fin 3))
    (e : t = u ∘ π) : Tour m n s u V := by
  obtain ⟨k, ⟨π', hk⟩, hv, hc⟩ := h
  exact ⟨k, ⟨π'.trans π, by rw [hk, e]; rfl⟩, hv, hc⟩

lemma tour_mono {s t : St} {V W : ℕ × ℕ → Prop} (h : Tour m n s t V)
    (hW : ∀ v, W v → V v) : Tour m n s t W := by
  obtain ⟨k, hk, hv, hc⟩ := h
  exact ⟨k, hk, hv, fun v hw => hc v (hW v hw)⟩

lemma tour_trans {s t u : St} {V W : ℕ × ℕ → Prop} (h1 : Tour m n s t V)
    (h2 : Tour m n t u W) : Tour m n s u (fun v => V v ∨ W v) := by
  obtain ⟨k, ⟨π, hk⟩, hv, hc⟩ := h1
  have h2' : Tour m n ((nextS m n)^[k] s) u W := by rw [hk]; exact tour_perm_start π h2
  obtain ⟨l, hl, hw, hd⟩ := h2'
  refine ⟨l + k, ?_, fun i hi => ?_, fun v hvw => ?_⟩
  · rw [Function.iterate_add_apply]; exact hl
  · by_cases hik : i ≤ k
    · exact hv i hik
    · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ i by omega)
      rw [show k + i' = i' + k by omega, Function.iterate_add_apply]
      exact hw i' (by omega)
  · rcases hvw with hV | hW
    · obtain ⟨i, hi, ho⟩ := hc v hV
      exact ⟨i, by omega, ho⟩
    · obtain ⟨i, hi, ho⟩ := hd v hW
      refine ⟨i + k, by omega, ?_⟩
      rw [Function.iterate_add_apply]; exact ho

lemma tour_refl {s : St} (hv : Valid m n s) : Tour m n s s (fun _ => False) :=
  ⟨0, ⟨Equiv.refl _, rfl⟩, fun i hi => by rw [show i = 0 by omega]; exact hv, fun v h => h.elim⟩

/-- A walk through explicit states. -/
lemma tour_walk (st : ℕ → St) (k : ℕ) (h : ∀ i < k, nextS m n (st i) = st (i + 1))
    (hv : ∀ i ≤ k, Valid m n (st i)) :
    Tour m n (st 0) (st k) (fun v => ∃ i ≤ k, Occ (st i) v) := by
  have hit : ∀ i ≤ k, (nextS m n)^[i] (st 0) = st i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega), h i (by omega)]
  refine ⟨k, ⟨Equiv.refl _, hit k le_rfl⟩, fun i hi => ?_, fun v ⟨i, hi, ho⟩ => ⟨i, hi, ?_⟩⟩
  · rw [hit i hi]; exact hv i hi
  · rw [hit i hi]; exact ho

lemma tour_one {s t : St} (hs : Valid m n s) (ht : Valid m n t) (h : nextS m n s = t) :
    Tour m n s t (fun _ => False) :=
  tour_mono (tour_walk (m := m) (n := n) (fun i => if i = 0 then s else t) 1
    (fun i hi => by rw [show i = 0 by omega]; simpa using h)
    (fun i hi => by rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simpa)) (fun _ h => h.elim)

end tours

/-- **Tours are carried by the quarter turn.** -/
theorem tour_sigma {A B : ℕ} {s t : St} {V : ℕ × ℕ → Prop} (h : Tour A B s t V) :
    Tour B A (sigS A B s) (sigS A B t) (fun v => ∃ u, V u ∧ sig A B u = v) := by
  obtain ⟨k, ⟨π, hk⟩, hv, hc⟩ := h
  have hit : ∀ i ≤ k, (nextS B A)^[i] (sigS A B s) = sigS A B ((nextS A B)^[i] s) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega), nextS_sigma (hv i (by omega)),
        Function.iterate_succ_apply']
  refine ⟨k, ⟨π, ?_⟩, fun i hi => ?_, fun v ⟨u, hu, hvu⟩ => ?_⟩
  · rw [hit k le_rfl, hk]; rfl
  · rw [hit i hi]; exact valid_sig (hv i hi)
  · obtain ⟨i, hi, j, hj⟩ := hc u hu
    refine ⟨i, hi, j, ?_⟩
    rw [hit i hi]
    show sig A B _ = _
    rw [hj, hvu]

/-- The half turn of the grid, `(r, c) ↦ (m - 1 - r, n - 1 - c)`. -/
def psiS (m n : ℕ) (s : St) : St := sigS n m (sigS m n s)

lemma tour_psi {m n : ℕ} {s t : St} {V : ℕ × ℕ → Prop} (h : Tour m n s t V) :
    Tour m n (psiS m n s) (psiS m n t)
      (fun v => ∃ u, (∃ w, V w ∧ sig m n w = u) ∧ sig n m u = v) :=
  tour_sigma (tour_sigma h)


/-! ## The rule on the views met on the walk (`decide` on the wall patterns allowed) -/

lemma fE10 : ∀ b : Bits, 1 ≤ b.1.val ∧ 1 ≤ b.2.1.val ∧ b.2.2.2.val = 2 → Rv (gW3 (some 3) (some 10) b) = .step 1 := by decide +kernel
lemma fE11 : ∀ b : Bits, b.2.1.val = 2 ∧ 1 ≤ b.2.2.1.val ∧ 1 ≤ b.2.2.2.val → Rv (gW3 (some 8) (some 11) b) = .step 1 := by decide +kernel
lemma fE12 : ∀ b : Bits, b.1.val = 2 ∧ 1 ≤ b.2.2.1.val ∧ 1 ≤ b.2.2.2.val → Rv (gW3 (some 1) (some 0) b) = .step 1 := by decide +kernel
lemma fE20 : ∀ b : Bits, b.1.val = 2 ∧ 1 ≤ b.2.1.val ∧ 1 ≤ b.2.2.1.val ∧ 1 ≤ b.2.2.2.val → Rv (gW3 (some 3) (some 6) b) = .step 3 := by decide +kernel
lemma fE21 : ∀ b : Bits, 1 ≤ b.1.val ∧ b.2.1.val = 2 ∧ b.2.2.1.val = 2 → Rv (gW3 (some 8) (some 9) b) = .step 3 := by decide +kernel
lemma fE22 : ∀ b : Bits, b.1.val = 2 ∧ 1 ≤ b.2.1.val ∧ b.2.2.1.val = 2 → Rv (gW3 (some 5) (some 2) b) = .step 3 := by decide +kernel
lemma fK10 : ∀ b : Bits, b.1.val = 1 ∧ b.2.1.val = 1 ∧ 1 ≤ b.2.2.1.val ∧ b.2.2.2.val = 1 → Rv (gW3 (some 3) (some 10) b) = .stay := by decide +kernel
lemma fK11 : ∀ b : Bits, b.1.val = 0 ∧ b.2.1.val = 2 ∧ b.2.2.1.val = 2 ∧ b.2.2.2.val = 0 → Rv (gW3 (some 8) (some 11) b) = .step 2 := by decide +kernel
lemma fK12 : ∀ b : Bits, b.1.val = 2 ∧ b.2.1.val = 0 ∧ b.2.2.1.val = 2 ∧ b.2.2.2.val = 0 → Rv (gW3 (some 1) (some 0) b) = .step 3 := by decide +kernel
lemma fK20 : ∀ b : Bits, b.1.val = 1 ∧ b.2.1.val = 1 ∧ 1 ≤ b.2.2.1.val ∧ b.2.2.2.val = 1 → Rv (gW3 (some 6) (some 9) b) = .step 1 := by decide +kernel
lemma fK21 : ∀ b : Bits, b.1.val = 1 ∧ b.2.1.val = 1 ∧ b.2.2.1.val = 2 ∧ b.2.2.2.val = 0 → Rv (gW3 (some 5) (some 8) b) = .step 0 := by decide +kernel
lemma fK22 : ∀ b : Bits, b.1.val = 2 ∧ b.2.1.val = 0 ∧ 1 ≤ b.2.2.1.val ∧ b.2.2.2.val = 1 → Rv (gW3 (some 2) (some 3) b) = .stay := by decide +kernel
lemma fK30 : ∀ b : Bits, b.1.val = 1 ∧ b.2.1.val = 1 ∧ b.2.2.1.val = 2 ∧ b.2.2.2.val = 0 → Rv (gW3 (some 2) (some 8) b) = .stay := by decide +kernel
lemma fK31 : ∀ b : Bits, b.1.val = 0 ∧ b.2.1.val = 2 ∧ b.2.2.1.val = 2 ∧ b.2.2.2.val = 0 → Rv (gW3 (some 9) none b) = .step 3 := by decide +kernel
lemma fK32 : ∀ b : Bits, b.1.val = 2 ∧ b.2.1.val = 0 ∧ 1 ≤ b.2.2.1.val ∧ b.2.2.2.val = 1 → Rv (gW3 (some 3) none b) = .stay := by decide +kernel
lemma fT10 : ∀ b : Bits, 1 ≤ b.1.val ∧ b.2.1.val = 2 ∧ b.2.2.1.val = 2 ∧ b.2.2.2.val = 1 → Rv (gW3 (some 3) (some 10) b) = .step 2 := by decide +kernel
lemma fT11 : ∀ b : Bits, b.2.1.val = 2 ∧ b.2.2.1.val = 2 ∧ b.2.2.2.val = 0 → Rv (gW3 (some 8) (some 11) b) = .step 2 := by decide +kernel
lemma fT12 : ∀ b : Bits, b.1.val = 2 ∧ 1 ≤ b.2.1.val ∧ b.2.2.1.val = 2 ∧ b.2.2.2.val = 0 → Rv (gW3 (some 1) (some 0) b) = .stay := by decide +kernel
lemma fT20 : ∀ b : Bits, b.1.val = 2 ∧ 1 ≤ b.2.1.val ∧ b.2.2.1.val = 0 ∧ b.2.2.2.val = 2 → Rv (gW3 (some 3) (some 6) b) = .step 2 := by decide +kernel
lemma fT21 : ∀ b : Bits, 1 ≤ b.1.val ∧ b.2.1.val = 2 ∧ b.2.2.1.val = 1 ∧ b.2.2.2.val = 2 → Rv (gW3 (some 8) (some 9) b) = .stay := by decide +kernel
lemma fT22 : ∀ b : Bits, b.1.val = 2 ∧ 1 ≤ b.2.1.val ∧ b.2.2.1.val = 1 ∧ b.2.2.2.val = 2 → Rv (gW3 (some 5) (some 2) b) = .step 3 := by decide +kernel
lemma fT30 : ∀ b : Bits, b.1.val = 2 ∧ b.2.2.1.val = 0 ∧ b.2.2.2.val = 2 → Rv (gW3 none (some 2) b) = .step 1 := by decide +kernel
lemma fT31 : ∀ b : Bits, 1 ≤ b.1.val ∧ b.2.1.val = 2 ∧ b.2.2.1.val = 1 ∧ b.2.2.2.val = 2 → Rv (gW3 none (some 8) b) = .stay := by decide +kernel
lemma fT32 : ∀ b : Bits, b.1.val = 2 ∧ 1 ≤ b.2.1.val ∧ b.2.2.1.val = 0 ∧ b.2.2.2.val = 2 → Rv (gW3 (some 9) (some 3) b) = .stay := by decide +kernel
lemma fT40 : ∀ b : Bits, b.1.val = 2 ∧ b.2.1.val = 1 ∧ b.2.2.1.val = 2 ∧ b.2.2.2.val = 1 → Rv (gW3 (some 3) (some 10) b) = .step 0 := by decide +kernel
lemma fT41 : ∀ b : Bits, 1 ≤ b.1.val ∧ b.2.1.val = 2 ∧ b.2.2.1.val = 2 ∧ b.2.2.2.val = 0 → Rv (gW3 (some 8) (some 11) b) = .step 2 := by decide +kernel
lemma fT42 : ∀ b : Bits, b.1.val = 2 ∧ b.2.1.val = 0 ∧ b.2.2.1.val = 2 ∧ b.2.2.2.val = 0 → Rv (gW3 (some 1) (some 0) b) = .step 3 := by decide +kernel

/-! ## One round, robot by robot -/

/-- Three robots, by their positions. -/
def mk (x y z : ℕ × ℕ) : St := ![x, y, z]

lemma nextS_mk {m n : ℕ} {x y z x' y' z' : ℕ × ℕ} (h0 : robMove m n x y z = x')
    (h1 : robMove m n y x z = y') (h2 : robMove m n z x y = z') :
    nextS m n (mk x y z) = mk x' y' z' := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma robMove_step {m n : ℕ} {p q r p' : ℕ × ℕ} {jq jr : Option (Fin 12)} {d : Dir}
    (hq : relIdx p q = jq) (hr : relIdx p r = jr) (ht : Rv (gW3 jq jr (bitsOf m n p)) = .step d)
    (hn : nbrPos m n p d = some p') : robMove m n p q r = p' := by
  unfold robMove
  rw [hq, hr, ht]
  simp only [moveG, id, hn]

lemma robMove_stay {m n : ℕ} {p q r p' : ℕ × ℕ} {jq jr : Option (Fin 12)}
    (hq : relIdx p q = jq) (hr : relIdx p r = jr) (ht : Rv (gW3 jq jr (bitsOf m n p)) = .stay)
    (he : p.1 = p'.1 ∧ p.2 = p'.2) : robMove m n p q r = p' := by
  unfold robMove
  rw [hq, hr, ht]
  exact Prod.ext he.1 he.2

lemma rel_of {p q : ℕ × ℕ} (j : Fin 12) (h1 : (q.1 : ℤ) = p.1 + (offsF j).1)
    (h2 : (q.2 : ℤ) = p.2 + (offsF j).2) : relIdx p q = some j := relIdx_eq h1 h2

lemma offsF_l1 : ∀ i : Fin 12, (offsF i).1 + (offsF i).2 ≤ 2 ∧ (offsF i).1 - (offsF i).2 ≤ 2 ∧
    -(offsF i).1 + (offsF i).2 ≤ 2 ∧ -(offsF i).1 - (offsF i).2 ≤ 2 := by decide +kernel

/-- A robot out of sight (at distance three or more). -/
lemma rel_far {p q : ℕ × ℕ}
    (h : 2 < ((q.1 : ℤ) - p.1) + ((q.2 : ℤ) - p.2) ∨ 2 < ((q.1 : ℤ) - p.1) - ((q.2 : ℤ) - p.2) ∨
      2 < -((q.1 : ℤ) - p.1) + ((q.2 : ℤ) - p.2) ∨ 2 < -((q.1 : ℤ) - p.1) - ((q.2 : ℤ) - p.2)) :
    relIdx p q = none := by
  apply find_none
  intro j
  have := offsF_l1 j
  simp only [decide_eq_false_iff_not]
  intro ⟨h1, h2⟩
  omega

/-- Discharges the side conditions of a robot move: offsets, walls, neighbours. -/
macro "vtwo13_side" : tactic => `(tactic| (
  (try simp only [offsF_vals, vecI, bitsOf, Fin.isValue]) <;> (try norm_num) <;> (try push_cast) <;>
    omega))

/-- A robot that moves in the direction `d`, seeing the others at `j1`, `j2` (or out of sight,
`_`). -/
macro "vtwo13_mv" j1:term:max j2:term:max f:ident d:term:max : tactic =>
  `(tactic| (refine (robMove_step (rel_of $j1 ?_ ?_) (rel_of $j2 ?_ ?_) ($f _ ?_)
    (nbr_eq $d ?_ ?_ ?_ ?_)) <;> vtwo13_side))

/-- A robot that stays, seeing the others at `j1`, `j2`. -/
macro "vtwo13_st" j1:term:max j2:term:max f:ident : tactic =>
  `(tactic| (refine (robMove_stay (rel_of $j1 ?_ ?_) (rel_of $j2 ?_ ?_) ($f _ ?_) ?_) <;>
    vtwo13_side))

/-- The shape `<` moving east: the tip on `(r + 1, c)`, the arms on `(r, c + 1)`, `(r + 2, c + 1)`. -/
def Ast (r c : ℕ) : St := mk (r + 1, c) (r, c + 1) (r + 2, c + 1)

/-- The shape `L` moving west: the leading robot on `(r + 1, c - 1)`, the upper one on `(r, c)`,
the corner on `(r + 1, c)`. -/
def Bst (r c : ℕ) : St := mk (r + 1, c - 1) (r, c) (r + 1, c)

/-- Halfway through the turn at the west wall (Fig. 27). -/
def X1 (r : ℕ) : St := mk (r + 2, 0) (r, 1) (r + 1, 0)

/-- Two relabellings. -/
def sw02 : Equiv.Perm (Fin 3) :=
  ⟨![2, 1, 0], ![2, 1, 0], fun x => by fin_cases x <;> rfl, fun x => by fin_cases x <;> rfl⟩
def sw12 : Equiv.Perm (Fin 3) :=
  ⟨![0, 2, 1], ![0, 2, 1], fun x => by fin_cases x <;> rfl, fun x => by fin_cases x <;> rfl⟩
def cyc : Equiv.Perm (Fin 3) :=
  ⟨![2, 0, 1], ![1, 2, 0], fun x => by fin_cases x <;> rfl, fun x => by fin_cases x <;> rfl⟩

lemma valid_mk {m n : ℕ} {x y z : ℕ × ℕ} (hx : x.1 < m ∧ x.2 < n) (hy : y.1 < m ∧ y.2 < n)
    (hz : z.1 < m ∧ z.2 < n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : Valid m n (mk x y z) := by
  refine ⟨fun i => ?_, fun a b h => ?_⟩
  · fin_cases i
    · exact hx
    · exact hy
    · exact hz
  · fin_cases a <;> fin_cases b <;> simp_all [mk]

/-- A state given by its three positions is valid. -/
macro "vtwo13_valid" : tactic => `(tactic| (apply valid_mk <;>
  (simp only [ne_eq, Prod.mk.injEq]) <;> omega))

section walk

variable {m n : ℕ}

/-- **`<` moves east** (Fig. 23). -/
lemma step_E1 {r c : ℕ} (hr : r + 3 ≤ m) (hc : c + 3 ≤ n) : nextS m n (Ast r c) = Ast r (c + 1) := by
  unfold Ast
  refine nextS_mk ?_ ?_ ?_
  · vtwo13_mv 3 10 fE10 1
  · vtwo13_mv 8 11 fE11 1
  · vtwo13_mv 1 0 fE12 1

/-- **`<` turns at the east wall** into `L` (Figs. 25, 26). -/
lemma step_T1 {r : ℕ} (hr : r + 4 ≤ m) (hn : 4 ≤ n) :
    nextS m n (Ast r (n - 2)) = Bst (r + 1) (n - 1) := by
  unfold Ast Bst
  refine nextS_mk ?_ ?_ ?_
  · vtwo13_mv 3 10 fT10 2
  · vtwo13_mv 8 11 fT11 2
  · vtwo13_st 1 0 fT12

/-- **`L` moves west** (Fig. 24). -/
lemma step_E2 {r c : ℕ} (hr1 : 1 ≤ r) (hr : r + 3 ≤ m) (hc2 : 2 ≤ c) (hc : c < n) :
    nextS m n (Bst r c) = Bst r (c - 1) := by
  unfold Bst
  refine nextS_mk ?_ ?_ ?_
  · vtwo13_mv 3 6 fE20 3
  · vtwo13_mv 8 9 fE21 3
  · vtwo13_mv 5 2 fE22 3

/-- **`L` turns at the west wall** (Figs. 27, 28), round 1. -/
lemma step_T2 {r : ℕ} (hr1 : 1 ≤ r) (hr : r + 3 ≤ m) (hn : 4 ≤ n) :
    nextS m n (Bst r 1) = X1 r := by
  unfold Bst X1
  refine nextS_mk ?_ ?_ ?_
  · vtwo13_mv 3 6 fT20 2
  · vtwo13_st 8 9 fT21
  · vtwo13_mv 5 2 fT22 3

/-- Round 2: the shape `<` again, one row lower. -/
lemma step_T3 {r : ℕ} (hr1 : 1 ≤ r) (hr : r + 3 ≤ m) (hn : 4 ≤ n) :
    nextS m n (X1 r) = Ast r 0 ∘ sw02 := by
  unfold X1
  rw [show Ast r 0 ∘ sw02 = mk (r + 2, 1) (r, 1) (r + 1, 0) by
    funext i; fin_cases i <;> rfl]
  refine nextS_mk ?_ ?_ ?_
  · refine robMove_step (rel_far ?_) (rel_of 2 ?_ ?_) (fT30 _ ?_) (nbr_eq 1 ?_ ?_ ?_ ?_) <;>
      vtwo13_side
  · refine robMove_stay (rel_far ?_) (rel_of 8 ?_ ?_) (fT31 _ ?_) ?_ <;> vtwo13_side
  · vtwo13_st 9 3 fT32

/-- **`<` at the south-east corner** turns back without changing its shape (Figs. 29, 30). -/
lemma step_T4 (hm : 4 ≤ m) (hn : 4 ≤ n) :
    nextS m n (Ast (m - 3) (n - 2)) = mk (m - 3, n - 2) (m - 2, n - 1) (m - 1, n - 2) := by
  unfold Ast
  refine nextS_mk ?_ ?_ ?_
  · vtwo13_mv 3 10 fT40 0
  · vtwo13_mv 8 11 fT41 2
  · vtwo13_mv 1 0 fT42 3

/-- **Three rows**: the corner, round 1. -/
lemma step_K1 (hn : 3 ≤ n) : nextS 3 n (Ast 0 (n - 2)) = mk (1, n - 2) (1, n - 1) (2, n - 2) := by
  unfold Ast
  refine nextS_mk ?_ ?_ ?_
  · vtwo13_st 3 10 fK10
  · vtwo13_mv 8 11 fK11 2
  · vtwo13_mv 1 0 fK12 3

lemma step_K2 (hn : 3 ≤ n) :
    nextS 3 n (mk (1, n - 2) (1, n - 1) (2, n - 2)) = mk (1, n - 1) (0, n - 1) (2, n - 2) :=
  by
  refine nextS_mk ?_ ?_ ?_
  · vtwo13_mv 6 9 fK20 1
  · vtwo13_mv 5 8 fK21 0
  · vtwo13_st 2 3 fK22

lemma step_K3 (hn : 3 ≤ n) :
    nextS 3 n (mk (1, n - 1) (0, n - 1) (2, n - 2)) = mk (1, n - 1) (0, n - 2) (2, n - 2) := by
  refine nextS_mk ?_ ?_ ?_
  · vtwo13_st 2 8 fK30
  · refine robMove_step (rel_of 9 ?_ ?_) (rel_far ?_) (fK31 _ ?_) (nbr_eq 3 ?_ ?_ ?_ ?_) <;>
      vtwo13_side
  · refine robMove_stay (rel_of 3 ?_ ?_) (rel_far ?_) (fK32 _ ?_) ?_ <;> vtwo13_side


/-! ### The tours of the walk -/

/-- The nodes occupied while `<` crosses the rows `r, r + 1, r + 2` eastwards. -/
def Erow (n r : ℕ) (v : ℕ × ℕ) : Prop :=
  ((v.1 = r ∨ v.1 = r + 2) ∧ 1 ≤ v.2 ∧ v.2 < n) ∨ (v.1 = r + 1 ∧ v.2 ≤ n - 2)

lemma valid_A {r c : ℕ} (hr : r + 3 ≤ m) (hc : c + 2 ≤ n) : Valid m n (Ast r c) := by
  unfold Ast; vtwo13_valid

lemma valid_B {r c : ℕ} (hr : r + 2 ≤ m) (hc1 : 1 ≤ c) (hc : c < n) : Valid m n (Bst r c) := by
  unfold Bst; vtwo13_valid

/-- **`<` crosses the grid eastwards.** -/
lemma tour_east {r : ℕ} (hr : r + 3 ≤ m) (hn : 3 ≤ n) :
    Tour m n (Ast r 0) (Ast r (n - 2)) (Erow n r) := by
  have h := tour_walk (m := m) (n := n) (fun i => Ast r i) (n - 2)
    (fun i hi => step_E1 hr (by omega)) (fun i hi => valid_A hr (by omega))
  refine tour_mono h (fun v hv => ?_)
  rcases hv with ⟨h1 | h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact ⟨v.2 - 1, by omega, 1, by simp [Ast, mk]; ext <;> simp <;> omega⟩
  · exact ⟨v.2 - 1, by omega, 2, by simp [Ast, mk]; ext <;> simp <;> omega⟩
  · exact ⟨v.2, by omega, 0, by simp [Ast, mk]; ext <;> simp <;> omega⟩

/-- **The way back westwards** in `L`, one row lower, and the turn into `<` (Figs. 25–28). -/
lemma tour_back {r : ℕ} (hr : r + 4 ≤ m) (hn : 4 ≤ n) :
    Tour m n (Ast r (n - 2)) (Ast (r + 1) 0) (fun _ => False) := by
  have h1 := tour_one (valid_A (m := m) (n := n) (r := r) (c := n - 2) (by omega) (by omega))
    (valid_B (by omega) (by omega) (by omega)) (step_T1 hr hn)
  have h2 := tour_walk (m := m) (n := n) (fun i => Bst (r + 1) (n - 1 - i)) (n - 2)
    (fun i hi => by
      show nextS m n (Bst (r + 1) (n - 1 - i)) = Bst (r + 1) (n - 1 - (i + 1))
      rw [step_E2 (by omega) (by omega) (by omega) (by omega),
        show n - 1 - i - 1 = n - 1 - (i + 1) by omega])
    (fun i hi => valid_B (by omega) (by omega) (by omega))
  simp only [Nat.sub_zero, show n - 1 - (n - 2) = 1 by omega] at h2
  have h3 := tour_one (valid_B (m := m) (n := n) (r := r + 1) (c := 1) (by omega) le_rfl (by omega))
    (by unfold X1; vtwo13_valid) (step_T2 (by omega) (by omega) hn)
  have h4 := tour_rel (tour_one (m := m) (n := n) (by unfold X1; vtwo13_valid)
    ((valid_perm sw02).mpr (valid_A (by omega) (by omega)))
    (step_T3 (r := r + 1) (by omega) (by omega) hn)) sw02 rfl
  exact tour_mono (tour_trans h1 (tour_trans h2 (tour_trans h3 h4))) (fun _ h => h.elim)

/-- **The bands**: from `<` in the top rows to `<` in the rows `r, r + 1, r + 2`. -/
lemma tour_bands (hn : 4 ≤ n) :
    ∀ r, r + 3 ≤ m → Tour m n (Ast 0 0) (Ast r 0) (fun v => ∃ r' < r, Erow n r' v)
  | 0, hr => tour_mono (tour_refl (valid_A hr (by omega))) (fun v ⟨r', h, _⟩ => by omega)
  | r + 1, hr => by
    refine tour_mono (tour_trans (tour_bands hn r (by omega))
      (tour_trans (tour_east (by omega) (by omega)) (tour_back (by omega) hn))) (fun v ⟨r', h, hv⟩ => ?_)
    by_cases h' : r' < r
    · exact Or.inl ⟨r', h', hv⟩
    · rw [show r' = r by omega] at hv
      exact Or.inr (Or.inl hv)

lemma psi_A (hm : 3 ≤ m) (hn : 3 ≤ n) :
    psiS m n (Ast 0 0) = mk (m - 2, n - 1) (m - 1, n - 2) (m - 3, n - 2) := by
  funext i; fin_cases i <;> simp [psiS, sigS, sig, Ast, mk] <;> omega

lemma psi_psi_A (hm : 3 ≤ m) (hn : 3 ≤ n) : psiS m n (psiS m n (Ast 0 0)) = Ast 0 0 := by
  rw [psi_A hm hn]
  funext i; fin_cases i <;> simp [psiS, sigS, sig, Ast, mk] <;> omega

/-- **Half a period** (at least four rows and four columns): the bands down to the bottom rows,
and the corner of Fig. 29, which turns `<` into its image by the half turn `ψ`. -/
lemma tour_half (hm : 4 ≤ m) (hn : 4 ≤ n) :
    Tour m n (Ast 0 0) (psiS m n (Ast 0 0)) (fun v => 1 ≤ v.2 ∧ v.2 < n ∧ v.1 < m) := by
  have h1 := tour_bands (m := m) hn (m - 3) (by omega)
  have h2 := tour_east (m := m) (n := n) (r := m - 3) (by omega) (by omega)
  have h3 := tour_rel (tour_one (m := m) (n := n) (valid_A (by omega) (by omega))
    (by vtwo13_valid) (step_T4 hm hn)) (u := psiS m n (Ast 0 0)) cyc (by
      rw [psi_A (by omega) (by omega)]; funext i; fin_cases i <;> rfl)
  refine tour_mono (tour_trans h1 (tour_trans h2 h3)) (fun v ⟨h1, h2, h3⟩ => ?_)
  have hE : ∃ r' ≤ m - 3, Erow n r' v := by
    by_cases hv : v.1 ≤ m - 3
    · exact ⟨v.1, hv, Or.inl ⟨Or.inl rfl, h1, h2⟩⟩
    · exact ⟨v.1 - 2, by omega, Or.inl ⟨Or.inr (by omega), h1, h2⟩⟩
  obtain ⟨r', hr', hv⟩ := hE
  by_cases h' : r' < m - 3
  · exact Or.inl ⟨r', h', hv⟩
  · rw [show r' = m - 3 by omega] at hv
    exact Or.inr (Or.inl hv)

/-- **A full period** on a grid with at least four rows and four columns: the half period and
its image by `ψ`. -/
theorem tour_full (hm : 4 ≤ m) (hn : 4 ≤ n) :
    Tour m n (Ast 0 0) (Ast 0 0) (fun v => v.1 < m ∧ v.2 < n) := by
  have h1 := tour_half hm hn
  have h2 := tour_psi h1
  rw [psi_psi_A (by omega) (by omega)] at h2
  refine tour_mono (tour_trans h1 h2) (fun v ⟨hv1, hv2⟩ => ?_)
  by_cases hv : 1 ≤ v.2
  · exact Or.inl ⟨hv, hv2, hv1⟩
  · right
    refine ⟨(v.2, m - 1 - v.1), ⟨(m - 1 - v.1, n - 1 - v.2), ⟨by simp; omega, by simp; omega,
      by simp; omega⟩, ?_⟩, ?_⟩
    · ext <;> simp [sig] <;> omega
    · ext <;> simp [sig] <;> omega

/-- **Three rows: half a period**: `<` crosses the grid and turns at the corner (three rounds). -/
lemma tour_half3 (hn : 3 ≤ n) : Tour 3 n (Ast 0 0) (psiS 3 n (Ast 0 0)) (Erow n 0) := by
  have h1 := tour_east (m := 3) (n := n) (r := 0) le_rfl hn
  have h2 := tour_one (m := 3) (n := n) (valid_A le_rfl (by omega)) (by vtwo13_valid) (step_K1 hn)
  have h3 := tour_one (m := 3) (n := n) (by vtwo13_valid) (by vtwo13_valid) (step_K2 hn)
  have h4 := tour_rel (tour_one (m := 3) (n := n) (by vtwo13_valid) (by vtwo13_valid)
    (step_K3 hn)) (u := psiS 3 n (Ast 0 0)) sw12 (by rw [psi_A le_rfl hn]; funext i; fin_cases i <;> rfl)
  exact tour_mono (tour_trans h1 (tour_trans h2 (tour_trans h3 h4))) (fun v hv => Or.inl hv)

/-- **Three rows: a full period.** -/
theorem tour_full3 (hn : 3 ≤ n) : Tour 3 n (Ast 0 0) (Ast 0 0) (fun v => v.1 < 3 ∧ v.2 < n) := by
  have h1 := tour_half3 hn
  have h2 := tour_psi h1
  rw [psi_psi_A le_rfl hn] at h2
  refine tour_mono (tour_trans h1 h2) (fun v ⟨hv1, hv2⟩ => ?_)
  by_cases hv : Erow n 0 v
  · exact Or.inl hv
  · right
    refine ⟨(v.2, 2 - v.1), ⟨(2 - v.1, n - 1 - v.2), ?_, ?_⟩, ?_⟩
    · unfold Erow at hv ⊢; simp only at hv ⊢; omega
    · ext <;> simp [sig] <;> omega
    · ext <;> simp [sig] <;> omega

end walk

/-! ## Every grid -/

/-- The start: `<` in the top-left corner, the tip on `(1, 0)`, the arms on `(0, 1)` and
`(2, 1)` (a configuration of the paper's locally defined set); on a grid with three columns and
more rows, the same start turned by a quarter. -/
def s0 (m n : ℕ) : St := if 4 ≤ m ∧ n = 3 then sigS 3 m (Ast 0 0) else Ast 0 0

/-- **A period of the run from the start, on every grid with three rows and three columns.** -/
theorem tour_s0 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    Tour m n (s0 m n) (s0 m n) (fun v => v.1 < m ∧ v.2 < n) := by
  by_cases h3 : 4 ≤ m ∧ n = 3
  · obtain ⟨hm4, rfl⟩ := h3
    rw [show s0 m 3 = sigS 3 m (Ast 0 0) by simp [s0, hm4]]
    refine tour_mono (tour_sigma (tour_full3 (n := m) hm)) (fun v ⟨hv1, hv2⟩ => ?_)
    refine ⟨(v.2, m - 1 - v.1), ⟨by simp; omega, by simp; omega⟩, ?_⟩
    ext <;> simp [sig] <;> omega
  · rw [show s0 m n = Ast 0 0 by simp [s0, h3]]
    by_cases hm3 : m = 3
    · subst hm3; exact tour_full3 hn
    · exact tour_full (by omega) (by omega)

/-- Three robots do not occupy four nodes. -/
lemma not_four (s : St) (a b c d : Fin 3) (ha : s a = (0, 0)) (hb : s b = (0, 1))
    (hc : s c = (0, 2)) (hd : s d = (1, 0)) : False := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

/-- **The run is periodic up to the names of the robots**: the robots always stand on three
distinct nodes of the grid, and every node is occupied infinitely often. -/
theorem run_often {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (∀ t, Valid m n ((nextS m n)^[t] (s0 m n))) ∧
      ∀ v, v.1 < m → v.2 < n → ∀ t, ∃ t', t ≤ t' ∧ Occ ((nextS m n)^[t'] (s0 m n)) v := by
  obtain ⟨k, ⟨π, hk⟩, hv, hc⟩ := tour_s0 hm hn
  set s := s0 m n
  have hk1 : 1 ≤ k := by
    by_contra h0
    have h0 : k = 0 := by omega
    subst h0
    have occ : ∀ v : ℕ × ℕ, v.1 < m → v.2 < n → ∃ i, s i = v := by
      intro v h1 h2
      obtain ⟨i, hi, ho⟩ := hc v ⟨h1, h2⟩
      rw [show i = 0 by omega] at ho; exact ho
    obtain ⟨a, ha⟩ := occ (0, 0) (by simp; omega) (by simp; omega)
    obtain ⟨b, hb⟩ := occ (0, 1) (by simp; omega) (by simp; omega)
    obtain ⟨c, hc'⟩ := occ (0, 2) (by simp; omega) (by simp; omega)
    obtain ⟨d, hd⟩ := occ (1, 0) (by simp; omega) (by simp; omega)
    exact not_four s a b c d ha hb hc' hd
  have hP : ∀ j, ∃ ρ : Equiv.Perm (Fin 3), (nextS m n)^[k * j] s = s ∘ ρ := by
    intro j
    induction j with
    | zero => exact ⟨Equiv.refl _, rfl⟩
    | succ j ih =>
      obtain ⟨ρ, hρ⟩ := ih
      refine ⟨ρ.trans π, ?_⟩
      rw [show k * (j + 1) = k + k * j by ring, Function.iterate_add_apply, hρ, iter_perm, hk]
      rfl
  have hdec : ∀ i j, ∃ ρ : Equiv.Perm (Fin 3),
      (nextS m n)^[i + k * j] s = (nextS m n)^[i] s ∘ ρ := by
    intro i j
    obtain ⟨ρ, hρ⟩ := hP j
    exact ⟨ρ, by rw [Function.iterate_add_apply, hρ, iter_perm]⟩
  refine ⟨fun t => ?_, fun v h1 h2 t => ?_⟩
  · obtain ⟨ρ, hρ⟩ := hdec (t % k) (t / k)
    rw [Nat.mod_add_div] at hρ
    rw [hρ]
    exact (valid_perm ρ).mpr (hv _ (by have := Nat.mod_lt t (show 0 < k by omega); omega))
  · obtain ⟨i, hi, ho⟩ := hc v ⟨h1, h2⟩
    obtain ⟨ρ, hρ⟩ := hdec i t
    refine ⟨i + k * t, by nlinarith, ?_⟩
    rw [hρ]; exact (occ_perm ρ).mpr ho

/-! ## `V^two_13` in the model -/

/-- **`V^two_13`**: three robots, one colour (oblivious), the rule `Rv` on the classes of the
canonical `φ = 2` view, the start `s0`. -/
def vTwo13 : GridAlgoR2 where
  robots := 3
  colours := 1
  robots_pos := by norm_num
  colours_pos := by norm_num
  rule v := ((0 : Fin 1), Rv (g12 v.nb))
  start m n := cfg (s0 m n)

/-- The step of the model is the step in the world frame. -/
lemma stepR2_world (m n : ℕ) (σ : Fin vTwo13.robots → Dir → Dir) (c : GConfig 1 3)
    (hσ : ∀ i, OkR2 m n c i (σ i)) : stepR2 vTwo13 m n σ c = wstep m n c := by
  funext i
  obtain ⟨hρ, hreal⟩ := hσ i
  exact world_move m n c (c i).pos (σ i) hρ hreal

/-- **The run of `V^two_13` is the walk `nextS`**, for every admissible scheduler. -/
theorem runR2_walk (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) (σ : ℕ → Fin vTwo13.robots → Dir → Dir)
    (hσ : AdmissibleR2 vTwo13 m n σ) :
    ∀ t, runR2 vTwo13 m n σ t = cfg ((nextS m n)^[t] (s0 m n)) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have hσt : ∀ i, OkR2 m n (cfg ((nextS m n)^[t] (s0 m n))) i (σ t i) := by
      intro i; have := hσ t i; rwa [ih] at this
    show stepR2 vTwo13 m n (σ t) (runR2 vTwo13 m n σ t) = _
    rw [ih, stepR2_world m n (σ t) _ hσt, wstep_cfg m n _ ((run_often hm hn).1 t),
      Function.iterate_succ_apply']

/-- **[Bramas2023Chirality], Theorem 7: `V^two_13` (three oblivious robots, `φ = 2`) explores
every grid with at least three rows and three columns perpetually**, with a common chirality,
for every admissible scheduler. -/
theorem vTwo13_solves (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) : PerpR2 vTwo13 m n := by
  obtain ⟨hval, hocc⟩ := run_often hm hn
  refine ⟨fun i => (hval 0).1 i, fun σ hσ => ?_⟩
  intro u hu t
  have hu' : u.1 < m ∧ u.2 < n := by
    obtain ⟨a, b⟩ := u
    simpa [allNodes, Finset.mem_product] using hu
  obtain ⟨t', ht', i, hi⟩ := hocc u hu'.1 hu'.2 t
  refine ⟨t', ht', i, ?_⟩
  rw [runR2_walk m n hm hn σ hσ t']
  exact hi

end MobilityMatters.Theorems.GridPerpetualVTwo13

#print axioms MobilityMatters.Theorems.GridPerpetualVTwo13.vTwo13_solves
