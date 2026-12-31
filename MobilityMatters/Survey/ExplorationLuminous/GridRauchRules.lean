module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo.Base

@[expose] public section

/-!
# [Rauch2021Chirality] `V^one_33` on the egocentric grid engine: rules, program, one round

The row `Rauch2021Chirality_grid_fsync_perpetual_0` (FSYNC, `φ = 1`, no chirality, towers
allowed, designated start, perpetual exploration).  The algorithm is the one of
`search/grid-rauch/VONE33.md`:

the 28 rules of `V^one_33` (the authors' animation, Zenodo 10.5281/zenodo.4640462), each
applied up to the eight symmetries of the square, on every grid: the program is uniform in the
sides (GR3, fixed by hub task #1513, 8 Dec 2026); the variant admits only the grids with
`3 ≤ a, b` (GR4, hub task #375), on which the source proves `V^one_33`.  The thin-grid table
`thinRules` (a leader `F` followed by a tower of two `L`s, our own) is kept for
`GridRauchThin.lean` only; the program no longer selects it by the sides (hub task #1513, item 4:
the thin branch was dead after GR4).

This file holds the cells and codes of a view, the frames as permutations of the four
directions, the rule tables, the program, and **one round** (`round_astep`): whatever the
frames, a round of the engine is a step of the abstract relation `AStep` on the multiset of
`(node, colour)` of the robots.  It also proves that `AStep` commutes with the isometries of
the grids (`astep_map`).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridRauch

open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GridEgo

/-! ## Colours, cells, codes -/

/-- The three colours. -/
abbrev Col := Fin 3

/-- The leader `L`, the follower `F`, the landmark `X`. -/
def cL : Col := 0
def cF : Col := 1
def cX : Col := 2

/-- What a robot reads on a node of its view. -/
inductive Cell
  /-- no node (a wall) -/
  | W
  /-- an empty node -/
  | E
  /-- one robot of a colour -/
  | S (c : Col)
  /-- two robots of colour `L` -/
  | TL
  /-- any other tower -/
  | M
  deriving DecidableEq, Repr

open Cell

/-- The cell of a node from the multiset of the colours of its robots. -/
def cellOfCounts : ℕ → ℕ → ℕ → Cell
  | 0, 0, 0 => E
  | 1, 0, 0 => S cL
  | 0, 1, 0 => S cF
  | 0, 0, 1 => S cX
  | 2, 0, 0 => TL
  | _, _, _ => M

/-- The cell of a node from the multiset of the colours of its robots. -/
def classify (m : Multiset Col) : Cell := cellOfCounts (m.count cL) (m.count cF) (m.count cX)

theorem classify_ne_W (m : Multiset Col) : classify m ≠ W := by
  unfold classify cellOfCounts
  split <;> simp

/-- The colour a robot keeps when no rule is enabled, read on its node: its own colour when it
is alone, `L` in any tower (the engine gives no own light; in a tower of two `L`s it is right). -/
def keep : Cell → Col
  | S c => c
  | _ => cL

/-- A **code**: the cell of the robot's node and of its four neighbours (up, left, down,
right). -/
structure Code where
  c : Cell
  u : Cell
  l : Cell
  d : Cell
  r : Cell
  deriving DecidableEq, Repr

/-- The neighbour cells of a code, by direction. -/
def Code.nb (K : Code) (i : Fin 4) : Cell := ![K.u, K.l, K.d, K.r] i

/-! ## Directions and frames -/

/-- The four directions: up, left, down, right (rows grow downwards). -/
def dirs (i : Fin 4) : ℤ × ℤ := ![(-1, 0), (0, -1), (1, 0), (0, 1)] i

/-- A frame acts on the directions: `fwd f (dirs i) = dirs (perm f i)`. -/
def perm (f : GFrame) (i : Fin 4) : Fin 4 := (if f.mirror then -i else i) + f.turns

/-- The composition of two frames. -/
def comp (f g : GFrame) : GFrame :=
  ⟨(if f.mirror then -g.turns else g.turns) + f.turns, xor f.mirror g.mirror⟩

/-- The inverse of a frame. -/
def inv (f : GFrame) : GFrame := ⟨if f.mirror then f.turns else -f.turns, f.mirror⟩

/-- The eight frames. -/
def allF : List GFrame :=
  [⟨0, false⟩, ⟨1, false⟩, ⟨2, false⟩, ⟨3, false⟩, ⟨0, true⟩, ⟨1, true⟩, ⟨2, true⟩, ⟨3, true⟩]

theorem mem_allF (f : GFrame) : f ∈ allF := by
  obtain ⟨t, m⟩ := f; revert t m; decide

theorem perm_comp (f g : GFrame) (i : Fin 4) : perm (comp f g) i = perm f (perm g i) := by
  obtain ⟨t, m⟩ := f; obtain ⟨t', m'⟩ := g; revert t m t' m' i; decide

theorem perm_inv (f : GFrame) (i : Fin 4) : perm (inv f) (perm f i) = i := by
  obtain ⟨t, m⟩ := f; revert t m i; decide

theorem perm_inv' (f : GFrame) (i : Fin 4) : perm f (perm (inv f) i) = i := by
  obtain ⟨t, m⟩ := f; revert t m i; decide

theorem fwd_dirs (f : GFrame) (i : Fin 4) : f.fwd (dirs i) = dirs (perm f i) := by
  obtain ⟨t, m⟩ := f; revert t m i; decide

theorem bwd_dirs (f : GFrame) (i : Fin 4) : f.bwd (dirs i) = dirs (perm (inv f) i) := by
  conv_lhs => rw [← perm_inv' f i, ← fwd_dirs, GFrame.bwd_fwd]

/-- The code a robot reads through the frame `f`, when `K` is its code in the global frame. -/
def act (f : GFrame) (K : Code) : Code :=
  ⟨K.c, K.nb (perm (inv f) 0), K.nb (perm (inv f) 1), K.nb (perm (inv f) 2),
    K.nb (perm (inv f) 3)⟩

theorem act_nb (f : GFrame) (K : Code) (j : Fin 4) : (act f K).nb j = K.nb (perm (inv f) j) := by
  fin_cases j <;> rfl

theorem act_c (f : GFrame) (K : Code) : (act f K).c = K.c := rfl

theorem code_ext {K K' : Code} (hc : K.c = K'.c) (h : ∀ j, K.nb j = K'.nb j) : K = K' := by
  obtain ⟨c, u, l, d, r⟩ := K
  obtain ⟨c', u', l', d', r'⟩ := K'
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp only [Code.nb] at h0 h1 h2 h3 hc
  simp_all [Matrix.cons_val]

theorem inv_inv_perm (f : GFrame) (i : Fin 4) : perm (inv (inv f)) i = perm f i := by
  obtain ⟨t, m⟩ := f; revert t m i; decide

theorem act_inv_act (f : GFrame) (K : Code) : act (inv f) (act f K) = K := by
  refine code_ext rfl fun j => ?_
  rw [act_nb, act_nb, inv_inv_perm, perm_inv]

/-! ## Rules -/

/-- A rule: a code, the moves it allows (`none`: stay; the paper's ambiguous rules allow two),
and the new colour. -/
structure Rule where
  code : Code
  moves : List (Option (Fin 4))
  col : Col

/-- The rule `R` matches the code `K` through the frame `h`. -/
def matchB (R : Code) (h : GFrame) (K : Code) : Bool :=
  R.c == K.c && K.nb (perm h 0) == R.nb 0 && K.nb (perm h 1) == R.nb 1 &&
    K.nb (perm h 2) == R.nb 2 && K.nb (perm h 3) == R.nb 3

theorem matchB_iff (R : Code) (h : GFrame) (K : Code) :
    matchB R h K = true ↔ R.c = K.c ∧ ∀ i, K.nb (perm h i) = R.nb i := by
  unfold matchB
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
    refine ⟨h0, fun i => ?_⟩
    fin_cases i <;> assumption
  · rintro ⟨h0, h⟩
    exact ⟨⟨⟨⟨h0, h 0⟩, h 1⟩, h 2⟩, h 3⟩

/-- **The outcomes a rule table allows on a code**: every move of every rule that matches the
code through some frame, moved by that frame, with the rule's colour. -/
def allowed (rs : List Rule) (K : Code) : List (Option (Fin 4) × Col) :=
  rs.flatMap fun R => allF.flatMap fun h =>
    if matchB R.code h K then R.moves.map (fun d => (d.map (perm h), R.col)) else []

theorem mem_allowed {rs : List Rule} {K : Code} {o : Option (Fin 4) × Col} :
    o ∈ allowed rs K ↔ ∃ R ∈ rs, ∃ h, matchB R.code h K = true ∧
      ∃ d ∈ R.moves, o = (d.map (perm h), R.col) := by
  unfold allowed
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨R, hR, h, -, ho⟩
    split_ifs at ho with hm
    · simp only [List.mem_map] at ho
      obtain ⟨d, hd, rfl⟩ := ho
      exact ⟨R, hR, h, hm, d, hd, rfl⟩
    · simp at ho
  · rintro ⟨R, hR, h, hm, d, hd, rfl⟩
    refine ⟨R, hR, h, mem_allF h, ?_⟩
    simp only [hm, ↓reduceIte]
    exact List.mem_map_of_mem hd

/-- **The frame lemma**: an outcome on the code `K` is, moved by `g`, an outcome on the code
read through `g`. -/
theorem allowed_act {rs : List Rule} {K : Code} {d : Option (Fin 4)} {c : Col} (g : GFrame)
    (h : (d, c) ∈ allowed rs K) : (d.map (perm g), c) ∈ allowed rs (act g K) := by
  rw [mem_allowed] at h ⊢
  obtain ⟨R, hR, h', hm, d0, hd0, ho⟩ := h
  simp only [Prod.mk.injEq] at ho
  obtain ⟨rfl, rfl⟩ := ho
  refine ⟨R, hR, comp g h', ?_, d0, hd0, ?_⟩
  · rw [matchB_iff] at hm ⊢
    refine ⟨hm.1, fun i => ?_⟩
    rw [act_nb, perm_comp, perm_inv]
    exact hm.2 i
  · simp only [Option.map_map, Prod.mk.injEq, and_true]
    congr 1
    funext i
    simp [perm_comp]

theorem allowed_act_inv {rs : List Rule} {K : Code} {d : Option (Fin 4)} {c : Col} (g : GFrame)
    (h : (d, c) ∈ allowed rs (act g K)) : (d.map (perm (inv g)), c) ∈ allowed rs K := by
  have := allowed_act (inv g) h
  rwa [act_inv_act] at this

theorem allowed_act_nil {rs : List Rule} {K : Code} (g : GFrame) :
    allowed rs (act g K) = [] ↔ allowed rs K = [] := by
  constructor
  · intro h
    rw [List.eq_nil_iff_forall_not_mem] at h ⊢
    rintro ⟨d, c⟩ hm
    exact h _ (allowed_act g hm)
  · intro h
    rw [List.eq_nil_iff_forall_not_mem] at h ⊢
    rintro ⟨d, c⟩ hm
    exact h _ (allowed_act_inv g hm)

/-- A rule table **never moves into a wall**. -/
def NoWallMove (rs : List Rule) : Prop :=
  ∀ R ∈ rs, ∀ d ∈ R.moves, ∀ j, d = some j → R.code.nb j ≠ W

theorem allowed_target {rs : List Rule} (hrs : NoWallMove rs) {K : Code} {j : Fin 4} {c : Col}
    (h : (some j, c) ∈ allowed rs K) : K.nb j ≠ W := by
  rw [mem_allowed] at h
  obtain ⟨R, hR, h', hm, d0, hd0, ho⟩ := h
  simp only [Prod.mk.injEq] at ho
  obtain ⟨hj, -⟩ := ho
  cases d0 with
  | none => simp at hj
  | some j0 =>
    simp only [Option.map_some, Option.some.injEq] at hj
    subst hj
    rw [matchB_iff] at hm
    rw [hm.2 j0]
    exact hrs R hR _ hd0 j0 rfl

/-! ## The rule tables -/

/-- A rule from the view `(centre; up, left, down, right)`. -/
def mk (c u l d r : Cell) (mv : List (Option (Fin 4))) (col : Col) : Rule := ⟨⟨c, u, l, d, r⟩, mv, col⟩

/-- Directions as moves: up, left, down, right; `stay`. -/
def mU : Option (Fin 4) := some 0
def mL : Option (Fin 4) := some 1
def mD : Option (Fin 4) := some 2
def mR : Option (Fin 4) := some 3
def stay : Option (Fin 4) := none

/-- The 28 rules of `V^one_33`, in the order of the authors' animation (`vone33.RULES_RAW`). -/
def voneRules : List Rule :=
  [ mk (S cL) W E E (S cF) [mL] cL,              -- M1w
    mk (S cL) E E E (S cF) [mL] cL,              -- M1
    mk (S cF) E (S cL) E W [mL] cF,              -- M2w
    mk (S cF) E (S cL) E E [mL] cF,              -- M2
    mk (S cL) E W (S cL) (S cF) [mU] cF,         -- U5
    mk (S cL) (S cL) W E E [stay] cX,            -- U6
    mk (S cF) E W (S cF) E [mR] cL,              -- U7
    mk (S cF) (S cF) W (S cX) E [mU] cX,         -- U8
    mk (S cX) (S cF) W W E [mU] cX,              -- U1w
    mk (S cX) (S cF) W E E [mU] cX,              -- U1
    mk (S cX) E W (S cX) (S cL) [mR] cF,         -- U2
    mk (S cX) (S cX) W E E [stay] cL,            -- U3
    mk (S cL) E (S cX) E E [mR] cL,              -- U4
    mk (S cL) E (S cF) E W [mU, mD] cX,          -- T1 (ambiguous)
    mk (S cF) W E (S cX) W [mL] cF,              -- T2w
    mk (S cF) E E (S cX) W [mL] cF,              -- T2
    mk (S cX) E (S cF) E W [mL] cF,              -- T3
    mk (S cF) E E E (S cX) [mL] cL,              -- T4
    mk (S cF) W W (S cF) E [mR] cF,              -- C1
    mk (S cX) W W (S cX) (S cF) [stay] cL,       -- C2
    mk (S cF) (S cL) W (S cF) E [mR] cF,         -- C3
    mk (S cL) W W (S cF) E [stay] cX,            -- C4
    mk (S cL) (S cX) W E (S cF) [mD] cF,         -- U9
    mk (S cL) E (S cL) E E [mR] cL,              -- I1
    mk (S cL) E (S cF) E (S cL) [mR] cL,         -- I2
    mk (S cL) E (S cL) E W [mU, mD] cL,          -- I3 (ambiguous)
    mk (S cL) W (S cF) E (S cL) [stay] cF,       -- I4
    mk (S cF) E E E (S cF) [stay] cL ]           -- G1

/-- The rules of the thin grids: the leader `F` moves away from the tower `TL` behind it
(straight on; round a corner of a `2 × n` grid; back over the tower at the end of a path), and
the tower moves onto the leader's node. -/
def thinRules : List Rule :=
  [ mk (S cF) W TL E E [mR] cF,                  -- straight on along a side
    mk (S cF) W TL W E [mR] cF,                  -- straight on along a path
    mk (S cF) W TL E W [mD] cF,                  -- round a corner
    mk (S cF) W TL W W [mL] cF,                  -- end of a path: over the tower
    mk TL W (S cF) W W [mL] cL, mk TL W (S cF) W E [mL] cL,
    mk TL W (S cF) E W [mL] cL, mk TL W (S cF) E E [mL] cL,
    mk TL E (S cF) W W [mL] cL, mk TL E (S cF) W E [mL] cL,
    mk TL E (S cF) E W [mL] cL, mk TL E (S cF) E E [mL] cL ]

theorem voneRules_noWall : NoWallMove voneRules := by
  unfold NoWallMove; decide

theorem thinRules_noWall : NoWallMove thinRules := by
  unfold NoWallMove; decide

/-! ## The program -/

open Classical in
/-- What a robot reads on the node of local name `δ` of its view. -/
noncomputable def cellV (v : HopView (ℤ × ℤ) Col) (δ : ℤ × ℤ) : Cell :=
  if δ ∈ v.visible then classify (v.colours δ) else W

/-- The code a robot reads on its view. -/
noncomputable def lcode (v : HopView (ℤ × ℤ) Col) : Code :=
  ⟨classify (v.colours 0), cellV v (dirs 0), cellV v (dirs 1), cellV v (dirs 2), cellV v (dirs 3)⟩

/-- **The Compute phase**: the first outcome the table allows on the code read (at an
ambiguous rule the robot's frame decides which), or stay with the colour read on the own node
when no rule is enabled. -/
noncomputable def logic (rs : List Rule) (v : HopView (ℤ × ℤ) Col) : Col × RobotAct (ℤ × ℤ) :=
  match (allowed rs (lcode v)).head? with
  | some (some j, c) => (c, .step (dirs j))
  | some (none, c) => (c, .stay)
  | none => (keep (lcode v).c, .stay)

/-- **The designated start**: on the grids with `3 ≤ a, b`, `L(0,0) L(0,1) F(1,1)` (Fig. 11
round 1 of [Rauch2021Chirality], on the periodic journey); on a thin grid the tower `L L` on
`(0,0)` and the leader `F` next to it. -/
def initNat (a b : ℕ) (i : Fin 3) : ℕ × ℕ :=
  if 3 ≤ a ∧ 3 ≤ b then ![(0, 0), (0, 1), (1, 1)] i
  else if i.val < 2 then (0, 0)
  else if 2 ≤ b then (0, 1) else if 2 ≤ a then (1, 0) else (0, 0)

theorem initNat_lt {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (i : Fin 3) :
    (initNat a b i).1 < a ∧ (initNat a b i).2 < b := by
  unfold initNat
  split_ifs with h1 h2 h3 h4
  · fin_cases i <;> simp <;> omega
  all_goals simp <;> omega

/-- The colours of the designated start: `L`, `L`, `F`. -/
def startCol : Fin 3 → Col := ![cL, cL, cF]

/-- **The program**: three robots, three colours, one state; `V^one_33` on every grid (it does not
read the sides, GR3). -/
noncomputable def program : EgoProgram 3 1 where
  robots := 3
  initPos a b ha hb i := (⟨(initNat a b i).1, (initNat_lt ha hb i).1⟩,
    ⟨(initNat a b i).2, (initNat_lt ha hb i).2⟩)
  init := 0
  initLight := cL
  startLights := startCol
  compute st v := (st, (logic voneRules v).1, (logic voneRules v).2)
  stopped _ := False
  staysWhenStopped _ _ h := h.elim

/-- **The algorithm**: three robots, three colours, one state. -/
noncomputable def alg : EgoAlgorithm := ⟨3, 1, program⟩

/-! ## The abstract configuration: the multiset of `(node, colour)` -/

/-- A robot in the abstract: its node (in the plane) and its colour. -/
abbrev Ent := (ℤ × ℤ) × Col

/-- A point of the plane is a node of the grid. -/
def InG (a b : ℕ) (p : ℤ × ℤ) : Prop := 0 ≤ p.1 ∧ p.1 < a ∧ 0 ≤ p.2 ∧ p.2 < b

instance (a b : ℕ) (p : ℤ × ℤ) : Decidable (InG a b p) := by unfold InG; infer_instance

theorem inG_gAx {a b : ℕ} (w : Fin a × Fin b) : InG a b (gAx w) := by
  have := w.1.isLt; have := w.2.isLt
  simp only [InG, gAx]; omega

/-- The node at a point of the grid. -/
def nodeAt {a b : ℕ} (p : ℤ × ℤ) (h : InG a b p) : Fin a × Fin b :=
  (⟨p.1.toNat, by obtain ⟨h1, h2, -, -⟩ := h; omega⟩, ⟨p.2.toNat, by obtain ⟨-, -, h3, h4⟩ := h; omega⟩)

theorem gAx_nodeAt {a b : ℕ} (p : ℤ × ℤ) (h : InG a b p) : gAx (nodeAt p h) = p := by
  obtain ⟨x, y⟩ := p
  simp only [gAx, nodeAt, Prod.mk.injEq]
  unfold InG at h
  simp only at h
  omega

/-- The colours on the node `q`. -/
def colsAt (S : Multiset Ent) (q : ℤ × ℤ) : Multiset Col := (S.filter (fun e => e.1 = q)).map Prod.snd

/-- The cell of the node `q` in the abstract configuration `S`. -/
def gcell (a b : ℕ) (S : Multiset Ent) (q : ℤ × ℤ) : Cell :=
  if InG a b q then classify (colsAt S q) else W

/-- **The code of a robot on the node `p`**, in the global frame. -/
def gcode (a b : ℕ) (S : Multiset Ent) (p : ℤ × ℤ) : Code :=
  ⟨classify (colsAt S p), gcell a b S (p + dirs 0), gcell a b S (p + dirs 1),
    gcell a b S (p + dirs 2), gcell a b S (p + dirs 3)⟩

theorem gcode_nb (a b : ℕ) (S : Multiset Ent) (p : ℤ × ℤ) (j : Fin 4) :
    (gcode a b S p).nb j = gcell a b S (p + dirs j) := by
  fin_cases j <;> rfl

/-- The displacement of a move. -/
def mv : Option (Fin 4) → ℤ × ℤ
  | none => 0
  | some j => dirs j

/-- **The outcomes on a code**, as displacements and colours: the table's, or stay with the
colour read on the own node. -/
def outsK (rs : List Rule) (K : Code) : List ((ℤ × ℤ) × Col) :=
  match allowed rs K with
  | [] => [(0, keep K.c)]
  | x :: l => ((x :: l).map (fun o => (mv o.1, o.2))).dedup

/-- **The outcomes of a robot on the node `p`** of the abstract configuration `S`. -/
def outs (rs : List Rule) (a b : ℕ) (S : Multiset Ent) (p : ℤ × ℤ) : List Ent :=
  (outsK rs (gcode a b S p)).map (fun o => (p + o.1, o.2))

/-- **The abstract round**: every robot takes one of the outcomes on its node. -/
def AStep (rs : List Rule) (a b : ℕ) (S S' : Multiset Ent) : Prop :=
  Multiset.Rel (fun e e' => e' ∈ outs rs a b S e.1) S S'

/-- The abstract configuration of a configuration of the engine. -/
def msOf {a b : ℕ} (c : Fin 3 → (Fin a × Fin b) × Col) : Multiset Ent :=
  Finset.univ.val.map (fun j => (gAx (c j).1, (c j).2))

theorem colsAt_msOf {a b : ℕ} (c : Fin 3 → (Fin a × Fin b) × Col) (q : ℤ × ℤ) :
    colsAt (msOf c) q = (Finset.univ.filter (fun j => gAx (c j).1 = q)).val.map (fun j => (c j).2) := by
  unfold colsAt msOf
  rw [Multiset.filter_map, Multiset.map_map, Finset.filter_val]
  rfl

/-! ## The view of a robot is its code read through its frame -/

theorem mNorm_bwd (f : GFrame) (v : ℤ × ℤ) : mNorm (f.bwd v) = mNorm v := by
  rw [← GFrame.mNorm_fwd f (f.bwd v), GFrame.fwd_bwd]

theorem fwd_eq_iff (f : GFrame) (x δ : ℤ × ℤ) : f.fwd x = δ ↔ x = f.bwd δ :=
  ⟨fun h => h ▸ (GFrame.bwd_fwd f x).symm, fun h => h ▸ GFrame.fwd_bwd f δ⟩

theorem bwd_zero (f : GFrame) : f.bwd 0 = 0 := by
  have := GFrame.bwd_fwd f 0
  rwa [GFrame.fwd_zero] at this

theorem mNorm_dirs (i : Fin 4) : mNorm (dirs i) = 1 := by fin_cases i <;> rfl

section view
variable {a b : ℕ} (adv : Fin 3 → GFrame) (c : Fin 3 → (Fin a × Fin b) × Col) (i : Fin 3)

theorem view_visible (δ : ℤ × ℤ) (hδ : mNorm δ ≤ 1) :
    δ ∈ (egoView a b 1 adv c i).visible ↔ InG a b (gAx (c i).1 + (adv i).bwd δ) := by
  simp only [egoView, Set.mem_ofPred_eq, fwd_eq_iff]
  constructor
  · rintro ⟨w, -, hw⟩
    rw [← hw, add_sub_cancel]; exact inG_gAx w
  · intro h
    refine ⟨nodeAt _ h, ?_, ?_⟩
    · rw [gAx_nodeAt, add_sub_cancel_left, mNorm_bwd]; exact hδ
    · rw [gAx_nodeAt, add_sub_cancel_left]

theorem view_colours (δ : ℤ × ℤ) (hδ : mNorm δ ≤ 1) :
    (egoView a b 1 adv c i).colours δ = colsAt (msOf c) (gAx (c i).1 + (adv i).bwd δ) := by
  rw [colsAt_msOf]
  simp only [egoView]
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, fwd_eq_iff]
  constructor
  · rintro ⟨-, h⟩; rw [← h, add_sub_cancel]
  · intro h
    have h' : gAx (c j).1 - gAx (c i).1 = (adv i).bwd δ := by rw [h, add_sub_cancel_left]
    exact ⟨by rw [h', mNorm_bwd]; exact hδ, h'⟩

/-- **What a robot reads is its global code through its frame.** -/
theorem lcode_view : lcode (egoView a b 1 adv c i) = act (adv i) (gcode a b (msOf c) (gAx (c i).1)) := by
  refine code_ext ?_ (fun j => ?_)
  · show classify _ = classify _
    rw [view_colours adv c i 0 (by decide), bwd_zero, add_zero]
  · rw [act_nb, gcode_nb]
    have hcell : (lcode (egoView a b 1 adv c i)).nb j = cellV (egoView a b 1 adv c i) (dirs j) := by
      fin_cases j <;> rfl
    rw [hcell]
    unfold cellV gcell
    have hd : mNorm (dirs j) ≤ 1 := by rw [mNorm_dirs]
    rw [view_colours adv c i _ hd, bwd_dirs]
    by_cases hin : InG a b (gAx (c i).1 + dirs (perm (inv (adv i)) j))
    · rw [if_pos ((view_visible adv c i _ hd).2 (by rw [bwd_dirs]; exact hin)), if_pos hin]
    · rw [if_neg (fun h => hin (by have := (view_visible adv c i _ hd).1 h; rwa [bwd_dirs] at this)),
        if_neg hin]

end view

/-! ## One round -/

/-- The system of the program on the grid `a × b` (visibility `1`). -/
noncomputable abbrev RSys (a b : ℕ) := egoSystem a b 1 Col program.robots
/-- The algorithm of the program on that grid. -/
noncomputable abbrev RAlg (a b : ℕ) := program.toAlgorithm a b 1

theorem gcell_ne_W {a b : ℕ} {S : Multiset Ent} {q : ℤ × ℤ} (h : gcell a b S q ≠ W) : InG a b q := by
  unfold gcell at h
  by_contra hq
  exact h (if_neg hq)

theorem mem_outsK_of {rs : List Rule} {K : Code} {d : Option (Fin 4)} {c : Col}
    (h : (d, c) ∈ allowed rs K) : (mv d, c) ∈ outsK rs K := by
  unfold outsK
  rcases hA : allowed rs K with _ | ⟨x, l⟩
  · rw [hA] at h; simp at h
  · rw [hA] at h
    simp only [List.mem_dedup, List.mem_map]
    exact ⟨(d, c), h, rfl⟩

theorem outsK_nil {rs : List Rule} {K : Code} (h : allowed rs K = []) :
    outsK rs K = [(0, keep K.c)] := by
  unfold outsK; rw [h]

theorem mem_outsK {rs : List Rule} {K : Code} {o : (ℤ × ℤ) × Col} (h : o ∈ outsK rs K) :
    (allowed rs K = [] ∧ o = (0, keep K.c)) ∨ ∃ d, (d, o.2) ∈ allowed rs K ∧ o.1 = mv d := by
  unfold outsK at h
  rcases hA : allowed rs K with _ | ⟨x, l⟩
  · rw [hA] at h; left; simpa using h
  · rw [hA] at h
    right
    simp only [List.mem_dedup, List.mem_map] at h
    obtain ⟨⟨d, c⟩, hd, rfl⟩ := h
    exact ⟨d, by simpa using hd, rfl⟩

/-- **One robot, one round**: whatever its frame, the robot takes one of the outcomes on its
node. -/
theorem robot_round {a b : ℕ} (adv : Fin 3 → GFrame)
    (cfg : Fin 3 → ((Fin a × Fin b) × Col) × Fin 1) (i : Fin 3) :
    (gAx (step (RSys a b) (RAlg a b) Set.univ adv cfg i).1.1,
      (step (RSys a b) (RAlg a b) Set.univ adv cfg i).1.2) ∈
      outs voneRules a b (msOf (fun j => (cfg j).1)) (gAx (cfg i).1.1) := by
  have hpos := step_active_position (RSys a b) (RAlg a b) Set.univ adv cfg (Set.mem_univ i)
  have hlight := step_active_light (RSys a b) (RAlg a b) Set.univ adv cfg (Set.mem_univ i)
  change _ = (RSys a b).move adv (fun j => (cfg j).1) i
    (logic voneRules (egoView a b 1 adv (fun j => (cfg j).1) i)).2 at hpos
  change _ = (logic voneRules (egoView a b 1 adv (fun j => (cfg j).1) i)).1 at hlight
  rw [hpos, hlight]
  set c : Fin 3 → (Fin a × Fin b) × Col := fun j => (cfg j).1 with hc
  set K := gcode a b (msOf c) (gAx (c i).1) with hK
  set f := adv i with hf
  have hv : lcode (egoView a b 1 adv c i) = act f K := lcode_view adv c i
  unfold logic outs
  rw [hv]
  rcases hA : allowed voneRules (act f K) with _ | ⟨⟨d, col⟩, rest⟩
  · have hK0 : allowed voneRules K = [] := (allowed_act_nil f).1 hA
    rw [outsK_nil hK0]
    simp only [List.head?_nil, act_c, List.map_cons, List.map_nil, add_zero]
    exact List.mem_singleton.2 rfl
  · have hmem : (d, col) ∈ allowed voneRules (act f K) := by rw [hA]; simp
    have hmK := allowed_act_inv f hmem
    have hout := mem_outsK_of hmK
    simp only [List.head?_cons]
    refine List.mem_map.2 ⟨(mv (d.map (perm (inv f))), col), hout, ?_⟩
    cases d with
    | none => simp only [Option.map_none, mv, add_zero]; rfl
    | some j =>
      simp only [Option.map_some, mv]
      refine Prod.ext ?_ rfl
      have hnw := allowed_target (voneRules_noWall) hmK
      rw [hK, gcode_nb] at hnw
      have hin := gcell_ne_W hnw
      have hex : ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (c i).1) = 1 ∧
          (adv i).fwd (gAx w - gAx (c i).1) = dirs j :=
        ⟨nodeAt _ hin, by rw [gAx_nodeAt, add_sub_cancel_left, mNorm_dirs],
          by rw [gAx_nodeAt, add_sub_cancel_left, ← hf, fwd_dirs, perm_inv']⟩
      show (gAx (c i).1 + dirs (perm (inv f) j)) =
        gAx (if h : _ then Classical.choose h else (c i).1)
      rw [dif_pos hex]
      have h2 := (Classical.choose_spec hex).2
      have h3 : (adv i).fwd (gAx (Classical.choose hex) - gAx (c i).1) =
          (adv i).fwd (dirs (perm (inv (adv i)) j)) := by rw [h2, fwd_dirs, perm_inv']
      have := GFrame.fwd_injective _ h3
      rw [← this, add_sub_cancel]

/-- **One round of the engine is a step of the abstract relation**, whatever the frames. -/
theorem round_astep {a b : ℕ} (adv : Fin 3 → GFrame)
    (cfg : Fin 3 → ((Fin a × Fin b) × Col) × Fin 1) :
    AStep voneRules a b (msOf (fun j => (cfg j).1))
      (msOf (fun j => (step (RSys a b) (RAlg a b) Set.univ adv cfg j).1)) := by
  unfold AStep msOf
  rw [Multiset.rel_map]
  apply Multiset.rel_refl_of_refl_on
  intro i _
  exact robot_round adv cfg i

/-! ## The abstract round commutes with the isometries of the grids -/

/-- An isometry from the grid `a × b` onto the grid `a' × b'`, whose linear part is the frame
`g`. -/
structure Iso (a b a' b' : ℕ) where
  τ : ℤ × ℤ → ℤ × ℤ
  g : GFrame
  hdir : ∀ q i, τ (q + dirs i) = τ q + dirs (perm g i)
  hinj : Function.Injective τ
  hgrid : ∀ q, InG a b q ↔ InG a' b' (τ q)

/-- The image of a robot. -/
def Iso.ent {a b a' b' : ℕ} (T : Iso a b a' b') (e : Ent) : Ent := (T.τ e.1, e.2)

section iso
variable {a b a' b' : ℕ} (T : Iso a b a' b')

theorem colsAt_map (S : Multiset Ent) (q : ℤ × ℤ) : colsAt (S.map T.ent) (T.τ q) = colsAt S q := by
  unfold colsAt
  rw [Multiset.filter_map, Multiset.map_map]
  congr 1
  apply Multiset.filter_congr
  intro e _
  exact T.hinj.eq_iff

theorem gcell_map (S : Multiset Ent) (q : ℤ × ℤ) :
    gcell a' b' (S.map T.ent) (T.τ q) = gcell a b S q := by
  unfold gcell
  rw [colsAt_map]
  by_cases h : InG a b q
  · rw [if_pos h, if_pos ((T.hgrid q).1 h)]
  · rw [if_neg h, if_neg (fun h' => h ((T.hgrid q).2 h'))]

theorem gcode_map (S : Multiset Ent) (p : ℤ × ℤ) :
    gcode a' b' (S.map T.ent) (T.τ p) = act T.g (gcode a b S p) := by
  refine code_ext ?_ (fun j => ?_)
  · show classify _ = classify _
    rw [colsAt_map]
  · rw [act_nb, gcode_nb, gcode_nb]
    have : T.τ p + dirs j = T.τ (p + dirs (perm (inv T.g) j)) := by rw [T.hdir, perm_inv']
    rw [this, gcell_map]

theorem outs_map {rs : List Rule} (S : Multiset Ent) (p : ℤ × ℤ) (e' : Ent)
    (h : e' ∈ outs rs a b S p) : T.ent e' ∈ outs rs a' b' (S.map T.ent) (T.τ p) := by
  unfold outs at h ⊢
  rw [gcode_map]
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 h
  rcases mem_outsK ho with ⟨hA, rfl⟩ | ⟨d, hd, hod⟩
  · rw [outsK_nil ((allowed_act_nil T.g).2 hA)]
    simp [Iso.ent, act_c]
  · have h1 := mem_outsK_of (allowed_act T.g hd)
    refine List.mem_map.2 ⟨_, h1, ?_⟩
    simp only [Iso.ent, hod]
    cases d with
    | none => simp [mv]
    | some j => simp [mv, T.hdir]

/-- **The abstract round commutes with the isometries.** -/
theorem astep_map {rs : List Rule} {S S' : Multiset Ent} (h : AStep rs a b S S') :
    AStep rs a' b' (S.map T.ent) (S'.map T.ent) := by
  unfold AStep at h ⊢
  rw [Multiset.rel_map]
  refine Multiset.Rel.mono h (fun e _ e' _ he => ?_)
  exact outs_map T S e.1 e' he

end iso

/-! ## Evaluating the outcomes on an abstract configuration -/

/-- Where a robot at the displacement `d` stands in the view: on the node (`some none`), on a
neighbour (`some (some i)`), or out of sight (`none`). -/
def near (d : ℤ × ℤ) : Option (Option (Fin 4)) :=
  if d = (0, 0) then some none else if d = (-1, 0) then some (some 0)
  else if d = (0, -1) then some (some 1) else if d = (1, 0) then some (some 2)
  else if d = (0, 1) then some (some 3) else none

theorem near_none_iff (d : ℤ × ℤ) : near d = some none ↔ d = 0 := by
  obtain ⟨u, v⟩ := d
  unfold near
  split_ifs <;> simp_all [Prod.ext_iff]

theorem near_some_iff (d : ℤ × ℤ) (i : Fin 4) : near d = some (some i) ↔ d = dirs i := by
  obtain ⟨u, v⟩ := d
  unfold near
  fin_cases i <;> split_ifs <;> simp_all [Prod.ext_iff, dirs] <;> omega

/-- The code from the walls and the displacements of the robots. -/
def relCode (w : Fin 4 → Bool) (N : Multiset (Option (Option (Fin 4)) × Col)) : Code :=
  let cl := fun k => classify ((N.filter (fun e => e.1 = k)).map Prod.snd)
  ⟨cl (some none), if w 0 then W else cl (some (some 0)), if w 1 then W else cl (some (some 1)),
    if w 2 then W else cl (some (some 2)), if w 3 then W else cl (some (some 3))⟩

/-- The walls around a node. -/
def wl (a b : ℕ) (p : ℤ × ℤ) (i : Fin 4) : Bool := !decide (InG a b (p + dirs i))

theorem gcode_rel (a b : ℕ) (S : Multiset Ent) (p : ℤ × ℤ) :
    gcode a b S p = relCode (wl a b p) (S.map (fun e => (near (e.1 - p), e.2))) := by
  have key : ∀ (k : Option (Option (Fin 4))) (q : ℤ × ℤ), (∀ e : Ent, near (e.1 - p) = k ↔ e.1 = q) →
      colsAt S q = ((S.map (fun e => (near (e.1 - p), e.2))).filter (fun e => e.1 = k)).map Prod.snd := by
    intro k q hk
    unfold colsAt
    rw [Multiset.filter_map, Multiset.map_map]
    congr 1
    apply Multiset.filter_congr
    intro e _
    exact (hk e).symm
  have hc : colsAt S p = ((S.map (fun e => (near (e.1 - p), e.2))).filter
      (fun e => e.1 = some none)).map Prod.snd :=
    key _ _ (fun e => by rw [near_none_iff, sub_eq_zero])
  have hn : ∀ i, colsAt S (p + dirs i) = ((S.map (fun e => (near (e.1 - p), e.2))).filter
      (fun e => e.1 = some (some i))).map Prod.snd :=
    fun i => key _ _ (fun e => by rw [near_some_iff, sub_eq_iff_eq_add'])
  refine code_ext ?_ (fun j => ?_)
  · show classify _ = classify _
    rw [hc]
  · rw [gcode_nb]
    have hj : ∀ N : Multiset (Option (Option (Fin 4)) × Col), (relCode (wl a b p) N).nb j =
        if wl a b p j then W else classify ((N.filter (fun e => e.1 = some (some j))).map Prod.snd) := by
      intro N; fin_cases j <;> rfl
    rw [hj]
    unfold gcell wl
    by_cases h : InG a b (p + dirs j)
    · simp [h, hn]
    · simp [h]

/-- A `Bool` from a decidable proposition (kept folded for `simp`). -/
def bw (P : Prop) [Decidable P] : Bool := decide P

theorem bw_t {P : Prop} [Decidable P] (h : P) : bw P = true := by simp [bw, h]
theorem bw_f {P : Prop} [Decidable P] (h : ¬ P) : bw P = false := by simp [bw, h]

theorem wl_eq {a b : ℕ} {x y : ℤ} (h1 : 0 ≤ x) (h2 : x < a) (h3 : 0 ≤ y) (h4 : y < b) :
    wl a b (x, y) = ![bw (x = 0), bw (y = 0), bw (x + 1 = a), bw (y + 1 = b)] := by
  funext i
  fin_cases i <;> (simp [wl, InG, dirs, bw]; rw [Bool.eq_iff_iff]; simp; omega)

theorem near_00 {u v : ℤ} (hu : u = 0) (hv : v = 0) : near (u, v) = some none := by
  subst hu hv; rfl
theorem near_U {u v : ℤ} (hu : u = -1) (hv : v = 0) : near (u, v) = some (some 0) := by
  subst hu hv; rfl
theorem near_L {u v : ℤ} (hu : u = 0) (hv : v = -1) : near (u, v) = some (some 1) := by
  subst hu hv; rfl
theorem near_D {u v : ℤ} (hu : u = 1) (hv : v = 0) : near (u, v) = some (some 2) := by
  subst hu hv; rfl
theorem near_R {u v : ℤ} (hu : u = 0) (hv : v = 1) : near (u, v) = some (some 3) := by
  subst hu hv; rfl
theorem near_far {u v : ℤ} (h : 2 ≤ u ∨ u ≤ -2 ∨ 2 ≤ v ∨ v ≤ -2 ∨ (u ≠ 0 ∧ v ≠ 0)) :
    near (u, v) = none := by
  unfold near
  split_ifs <;> simp_all [Prod.ext_iff] <;> omega

theorem outs_rel (rs : List Rule) (a b : ℕ) (S : Multiset Ent) (p : ℤ × ℤ) :
    outs rs a b S p = (outsK rs (relCode (wl a b p) (S.map (fun e => (near (e.1 - p), e.2))))).map
      (fun o => (p + o.1, o.2)) := by
  rw [outs, gcode_rel]

/-- Reading off the outcomes once the code is computed. -/
theorem outs_check {rs : List Rule} {K : Code} {p : ℤ × ℤ} (Vs : List ((ℤ × ℤ) × Col))
    (h : ∀ o ∈ outsK rs K, o ∈ Vs) :
    ∀ o ∈ (outsK rs K).map (fun o => (p + o.1, o.2)), ∃ v ∈ Vs, o = (p + v.1, v.2) := by
  intro o ho
  obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
  exact ⟨o', h o' ho', rfl⟩

theorem rel3 {r : Ent → Ent → Prop} {e1 e2 e3 : Ent} {S' : Multiset Ent}
    (h : Multiset.Rel r {e1, e2, e3} S') :
    ∃ o1 o2 o3, r e1 o1 ∧ r e2 o2 ∧ r e3 o3 ∧ S' = {o1, o2, o3} := by
  simp only [Multiset.insert_eq_cons] at h ⊢
  rw [Multiset.rel_cons_left] at h
  obtain ⟨o1, t1, h1, h, rfl⟩ := h
  rw [Multiset.rel_cons_left] at h
  obtain ⟨o2, t2, h2, h, rfl⟩ := h
  rw [← Multiset.cons_zero, Multiset.rel_cons_left] at h
  obtain ⟨o3, t3, h3, h, rfl⟩ := h
  rw [Multiset.rel_zero_left] at h
  subst h
  exact ⟨o1, o2, o3, h1, h2, h3, by rw [Multiset.cons_zero]⟩

/-- **A step of three robots**, from the outcomes of each. -/
theorem step3 {rs : List Rule} {a b : ℕ} {e1 e2 e3 : Ent} {S' : Multiset Ent}
    (V1 V2 V3 : List ((ℤ × ℤ) × Col)) (h : AStep rs a b {e1, e2, e3} S')
    (h1 : ∀ o ∈ outs rs a b {e1, e2, e3} e1.1, ∃ v ∈ V1, o = (e1.1 + v.1, v.2))
    (h2 : ∀ o ∈ outs rs a b {e1, e2, e3} e2.1, ∃ v ∈ V2, o = (e2.1 + v.1, v.2))
    (h3 : ∀ o ∈ outs rs a b {e1, e2, e3} e3.1, ∃ v ∈ V3, o = (e3.1 + v.1, v.2)) :
    ∃ v1 ∈ V1, ∃ v2 ∈ V2, ∃ v3 ∈ V3,
      S' = {(e1.1 + v1.1, v1.2), (e2.1 + v2.1, v2.2), (e3.1 + v3.1, v3.2)} := by
  obtain ⟨o1, o2, o3, r1, r2, r3, rfl⟩ := rel3 h
  obtain ⟨v1, hv1, rfl⟩ := h1 o1 r1
  obtain ⟨v2, hv2, rfl⟩ := h2 o2 r2
  obtain ⟨v3, hv3, rfl⟩ := h3 o3 r3
  exact ⟨v1, hv1, v2, hv2, v3, hv3, rfl⟩

end MobilityMatters.Survey.ExplorationLuminous.GridRauch
