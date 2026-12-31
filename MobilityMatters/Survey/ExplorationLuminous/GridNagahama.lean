module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo.Base

@[expose] public section

/-!
# [Nagahama2022Grid] Algorithm 1 on the egocentric grid engine

Two robots, two colours (`G`, `W`), the light as the only memory, FSYNC, `φ = 2`, a common
chirality, terminating exploration of every grid.  The program is the paper's rule table R1–R10
(read off the pictures of the IJNC version, p. 82), used literally: a rule is enabled when its
guard matches one of the four rotations of the view; two rules (R11, R12) are added for the
2 × 2 grid, outside the paper's range (no start works there with R1–R10:
`search/grid-ego/README.md`), and the designated start is chosen per grid.  Simulated first on
every grid `1 ≤ a, b ≤ 16`.

**Rows** (rows go south, columns go east; the guard coordinates are `(row, column)` offsets).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridNagahama

open MobilityMatters.Assemble.GridEgo

/-! ## A. Cells, guards, rules -/

/-- What a robot sees on a cell of its diamond: outside the grid (`none`), or a node with the
numbers of robots coloured `G` and `W` on it. -/
abbrev Cell := Option (ℕ × ℕ)

/-- A guard entry: grey (no robot: empty or outside), white (an empty node), black (outside),
or a node with exactly the given robots. -/
inductive Spec | grey | white | black | has (nG nW : ℕ)
  deriving DecidableEq

/-- A cell matches a guard entry. -/
def Spec.ok : Spec → Cell → Bool
  | .grey, c => c = none || c = some (0, 0)
  | .white, c => c = some (0, 0)
  | .black, c => c = none
  | .has g w, c => c = some (g, w)

/-- The colours: `G` is `0`, `W` is `1`. -/
abbrev Col := Fin 2
def cG : Col := 0
def cW : Col := 1

/-- A robot alone on its node. -/
def own (k : Col) : Spec := if k = cG then .has 1 0 else .has 0 1

/-- The thirteen cells of the diamond of radius two. -/
def diamond : List (ℤ × ℤ) :=
  [(-2, 0), (-1, -1), (-1, 0), (-1, 1), (0, -2), (0, -1), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0),
    (1, 1), (2, 0)]

/-- A **rule**: the colour of the robot, its guard (the cells not listed are grey; the centre is
the robot alone), the new colour and the move. -/
structure Rule where
  col : Col
  spec : List ((ℤ × ℤ) × Spec)
  newc : Col
  mv : ℤ × ℤ

/-- The guard entry of a rule at a cell. -/
def Rule.at (r : Rule) (c : ℤ × ℤ) : Spec :=
  if c = (0, 0) then own r.col else ((r.spec.find? (fun e => e.1 = c)).map Prod.snd).getD .grey

def mL : ℤ × ℤ := (0, -1)
def mR : ℤ × ℤ := (0, 1)
def mD : ℤ × ℤ := (1, 0)
def hG : Spec := .has 1 0
def hW : Spec := .has 0 1

/-- **The rules of Algorithm 1** (R1–R10), and R11, R12 for the 2 × 2 grid. -/
def rules : List Rule := [
  ⟨cW, [((0, -1), hG), ((0, 1), .white)], cW, mR⟩,
  ⟨cG, [((0, 1), hW), ((0, 2), .white)], cG, mR⟩,
  ⟨cG, [((0, -1), .white), ((0, 1), hW), ((0, 2), .black), ((1, -1), .white), ((1, 0), .white),
    ((1, 1), .white)], cG, mD⟩,
  ⟨cW, [((-1, 1), .black), ((0, -1), .white), ((0, 1), .black), ((0, 2), .black), ((1, -1), hG),
    ((1, 0), .white), ((1, 1), .black)], cW, mD⟩,
  ⟨cG, [((-1, -1), .white), ((-1, 0), .white), ((-1, 1), hW), ((0, -1), .white), ((0, 1), .white),
    ((0, 2), .black)], cG, mL⟩,
  ⟨cG, [((-1, -1), .white), ((-1, 0), .white), ((-1, 1), .white), ((0, -1), .white),
    ((0, 1), .white), ((0, 2), hW)], cG, mL⟩,
  ⟨cW, [((-1, -1), .white), ((-1, 0), .white), ((0, -2), hG), ((0, -1), .white)], cW, mL⟩,
  ⟨cG, [((-1, -1), .black), ((-1, 0), .white), ((-1, 1), .white), ((0, -2), .black),
    ((0, -1), .black), ((0, 1), .white), ((0, 2), hW), ((1, -1), .black), ((1, 0), .white),
    ((1, 1), .white)], cG, mD⟩,
  ⟨cW, [((-1, -1), .white), ((-1, 0), .white), ((-1, 1), .white), ((0, -2), .black),
    ((0, -1), .white), ((0, 1), .white), ((1, -1), hG), ((1, 0), .white), ((1, 1), .white)], cW, mD⟩,
  ⟨cG, [((-1, -1), .black), ((-1, 0), .white), ((-1, 1), .white), ((0, -2), .black),
    ((0, -1), .black), ((0, 1), .white), ((0, 2), hW), ((1, -1), .black), ((1, 0), .black),
    ((1, 1), .black), ((2, 0), .black)], cG, mR⟩,
  -- R11, R12: the 2 × 2 grid only
  ⟨cG, [((-2, 0), .black), ((-1, -1), .black), ((-1, 0), .black), ((-1, 1), .black),
    ((0, -2), .black), ((0, -1), .black), ((0, 1), hW), ((0, 2), .black), ((1, -1), .black),
    ((1, 0), .white), ((1, 1), .white), ((2, 0), .black)], cG, mD⟩,
  ⟨cW, [((-2, 0), .black), ((-1, -1), .black), ((-1, 0), .black), ((-1, 1), .black),
    ((0, -2), .black), ((0, -1), hG), ((0, 1), .black), ((0, 2), .black), ((1, -1), .white),
    ((1, 0), .white), ((1, 1), .black), ((2, 0), .black)], cW, mD⟩]

/-- The quarter turn of `GridEgo` (on `(row, column)` offsets). -/
def rot (k : ℕ) (v : ℤ × ℤ) : ℤ × ℤ := qRot^[k] v

/-- A rule matches a cell function in the rotation `k`. -/
def Rule.matches (r : Rule) (k : ℕ) (cell : ℤ × ℤ → Cell) : Bool :=
  diamond.all (fun c => (r.at c).ok (cell (rot k c)))

/-- **The decision**: the first rule and rotation whose guard matches, for a robot of colour `col`
(`none`: no rule enabled). -/
def decideN (col : Col) (cell : ℤ × ℤ → Cell) : Option (Col × (ℤ × ℤ)) :=
  (((rules.filter (fun r => r.col = col)).flatMap (fun r =>
      ([0, 1, 2, 3] : List ℕ).filterMap (fun k =>
        if r.matches k cell then some (r.newc, rot k r.mv) else none))).head?)

/-- All the outcomes of enabled rules (for the uniqueness). -/
def outcomes (col : Col) (cell : ℤ × ℤ → Cell) : List (Col × (ℤ × ℤ)) :=
  (rules.filter (fun r => r.col = col)).flatMap (fun r =>
      ([0, 1, 2, 3] : List ℕ).filterMap (fun k =>
        if r.matches k cell then some (r.newc, rot k r.mv) else none))

/-! ## B. The local situation: distances to the walls, the partner -/

/-- The cell at the offset `δ` of a robot whose distances to the north, south, west and east
walls are `n s w e` and whose partner (of colour `pc`) is at the offset `po`; the robot has
colour `col`. -/
def cellAt (n s w e : ℕ) (col pc : Col) (po : ℤ × ℤ) (δ : ℤ × ℤ) : Cell :=
  if -(n : ℤ) ≤ δ.1 ∧ δ.1 ≤ s ∧ -(w : ℤ) ≤ δ.2 ∧ δ.2 ≤ e then
    some ((if δ = 0 ∧ col = cG then 1 else 0) + (if δ = po ∧ pc = cG then 1 else 0),
      (if δ = 0 ∧ col = cW then 1 else 0) + (if δ = po ∧ pc = cW then 1 else 0))
  else none

/-- A first test: in the middle of an east pass, `G` follows `W`. -/
example : outcomes cG (cellAt 2 2 2 2 cG cW (0, 1)) = [(cG, (0, 1))] := by decide

theorem rot_diamond : ∀ k ∈ ([0, 1, 2, 3] : List ℕ), ∀ c ∈ diamond, rot k c ∈ diamond := by
  decide

theorem matches_congr (r : Rule) (k : ℕ) (hk : k ∈ ([0, 1, 2, 3] : List ℕ))
    (cell cell' : ℤ × ℤ → Cell) (h : ∀ δ ∈ diamond, cell δ = cell' δ) :
    r.matches k cell = r.matches k cell' := by
  unfold Rule.matches
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro H c hc; rw [← h _ (rot_diamond k hk c hc)]; exact H c hc
  · intro H c hc; rw [h _ (rot_diamond k hk c hc)]; exact H c hc

theorem outcomes_congr (col : Col) (cell cell' : ℤ × ℤ → Cell)
    (h : ∀ δ ∈ diamond, cell δ = cell' δ) : outcomes col cell = outcomes col cell' := by
  unfold outcomes
  congr 1
  funext r
  apply List.filterMap_congr
  intro k hk
  rw [matches_congr r k hk cell cell' h]

/-- Clip a distance to the wall at two (the diamond sees no further). -/
def clip (n : ℕ) : ℕ := min n 2

/-- The partner's offset, or a far sentinel when it is outside the diamond. -/
def clipPo (po : ℤ × ℤ) : ℤ × ℤ := if po ∈ diamond then po else (9, 9)

theorem cellAt_clip (n s w e : ℕ) (col pc : Col) (po δ : ℤ × ℤ) (hδ : δ ∈ diamond) :
    cellAt n s w e col pc po δ = cellAt (clip n) (clip s) (clip w) (clip e) col pc (clipPo po) δ := by
  have hb : -2 ≤ δ.1 ∧ δ.1 ≤ 2 ∧ -2 ≤ δ.2 ∧ δ.2 ≤ 2 := by
    simp only [diamond, List.mem_cons, List.not_mem_nil, or_false] at hδ
    rcases hδ with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide
  have h9 : δ ≠ (9, 9) := by intro h; rw [h] at hδ; exact absurd hδ (by decide)
  have hpo : δ = po ↔ δ = clipPo po := by
    unfold clipPo; split_ifs with h
    · exact Iff.rfl
    · constructor
      · rintro rfl; exact absurd hδ h
      · intro h'; exact absurd h' h9
  unfold cellAt clip
  by_cases hin : -(n : ℤ) ≤ δ.1 ∧ δ.1 ≤ s ∧ -(w : ℤ) ≤ δ.2 ∧ δ.2 ≤ e
  · have hin' : -((min n 2 : ℕ) : ℤ) ≤ δ.1 ∧ δ.1 ≤ ((min s 2 : ℕ) : ℤ) ∧
        -((min w 2 : ℕ) : ℤ) ≤ δ.2 ∧ δ.2 ≤ ((min e 2 : ℕ) : ℤ) := by omega
    rw [if_pos hin, if_pos hin']
    by_cases hp : δ = po
    · subst hp
      have hp' := hpo.1 rfl
      rw [← hp']
    · have hp' : ¬ δ = clipPo po := fun h => hp (hpo.2 h)
      simp only [hp, hp', false_and, if_false]
  · have hin' : ¬ (-((min n 2 : ℕ) : ℤ) ≤ δ.1 ∧ δ.1 ≤ ((min s 2 : ℕ) : ℤ) ∧
        -((min w 2 : ℕ) : ℤ) ≤ δ.2 ∧ δ.2 ≤ ((min e 2 : ℕ) : ℤ)) := by omega
    rw [if_neg hin, if_neg hin']

/-- The outcomes of a robot depend only on the clipped situation. -/
theorem outcomes_clip (col : Col) (n s w e : ℕ) (pc : Col) (po : ℤ × ℤ) :
    outcomes col (cellAt n s w e col pc po) =
      outcomes col (cellAt (clip n) (clip s) (clip w) (clip e) col pc (clipPo po)) :=
  outcomes_congr col _ _ (fun δ hδ => cellAt_clip n s w e col pc po δ hδ)

/-! ### The situations of the run, decided -/

/-- East pass: `G` follows `W`. -/
theorem sit_eastG : ∀ n s w : Fin 3,
    outcomes cG (cellAt n s w 2 cG cW (0, 1)) = [(cG, (0, 1))] := by decide

/-- East pass: `W` steps east while the east node exists. -/
theorem sit_eastW : ∀ n s w : Fin 3, 1 ≤ w.val → ∀ e : Fin 3, 1 ≤ e.val →
    outcomes cW (cellAt n s w e cW cG (0, -1)) = [(cW, (0, 1))] := by decide

/-- East end, not the last row: `G` steps south (R3). -/
theorem sit_endG : ∀ n s w : Fin 3, 1 ≤ s.val → 1 ≤ w.val →
    outcomes cG (cellAt n s w 1 cG cW (0, 1)) = [(cG, (1, 0))] := by decide

/-- East end of the last row: `G` is not enabled. -/
theorem sit_endG_last : ∀ n w : Fin 3, 1 ≤ w.val →
    outcomes cG (cellAt n 0 w 1 cG cW (0, 1)) = [] := by decide

/-- East end: `W` waits. -/
theorem sit_endW : ∀ n s : Fin 3, ∀ w : Fin 3, 2 ≤ w.val →
    outcomes cW (cellAt n s w 0 cW cG (0, -1)) = [] := by decide

/-- After R3: `G` steps west (R5). -/
theorem sit_turn1G : ∀ n s w : Fin 3, 1 ≤ n.val → 1 ≤ w.val →
    outcomes cG (cellAt n s w 1 cG cW (-1, 1)) = [(cG, (0, -1))] := by decide

/-- After R3: `W` steps south (R4). -/
theorem sit_turn1W : ∀ n s w : Fin 3, 1 ≤ s.val → 2 ≤ w.val →
    outcomes cW (cellAt n s w 0 cW cG (1, -1)) = [(cW, (1, 0))] := by decide

/-- West pass: `G` steps west (R6). -/
theorem sit_westG : ∀ n s w e : Fin 3, 1 ≤ n.val → 1 ≤ w.val → 2 ≤ e.val →
    outcomes cG (cellAt n s w e cG cW (0, 2)) = [(cG, (0, -1))] := by decide

/-- West pass: `W` follows (R7). -/
theorem sit_westW : ∀ n s w e : Fin 3, 1 ≤ n.val → 2 ≤ w.val →
    outcomes cW (cellAt n s w e cW cG (0, -2)) = [(cW, (0, -1))] := by decide

/-- West end, not the last row: `G` steps south (R8). -/
theorem sit_wendG : ∀ n s e : Fin 3, 1 ≤ n.val → 1 ≤ s.val → 2 ≤ e.val →
    outcomes cG (cellAt n s 0 e cG cW (0, 2)) = [(cG, (1, 0))] := by decide

/-- West end of the last row: `G` steps east (R10). -/
theorem sit_wendG_last : ∀ n e : Fin 3, 1 ≤ n.val → 2 ≤ e.val →
    outcomes cG (cellAt n 0 0 e cG cW (0, 2)) = [(cG, (0, 1))] := by decide

/-- After R8: `W` steps south (R9). -/
theorem sit_turn2W : ∀ n s e : Fin 3, 1 ≤ n.val → 1 ≤ s.val → 1 ≤ e.val →
    outcomes cW (cellAt n s 1 e cW cG (1, -1)) = [(cW, (1, 0))] := by decide

/-- After R8: `G` waits. -/
theorem sit_turn2G : ∀ n s e : Fin 3, 2 ≤ n.val → 2 ≤ e.val →
    outcomes cG (cellAt n s 0 e cG cW (-1, 1)) = [] := by decide

/-- Two robots on one node: nobody is enabled (a guard asks the robot to be alone). -/
theorem sit_towerG : ∀ n s w e : Fin 3, outcomes cG (cellAt n s w e cG cW (0, 0)) = [] := by decide
theorem sit_towerW : ∀ n s w e : Fin 3, outcomes cW (cellAt n s w e cW cG (0, 0)) = [] := by decide

/-! ## C. The abstract run -/

/-- The outcomes of the robot of colour `col` at `p`, its partner of colour `pc` at `q`, on the
grid of `a` rows and `b` columns, read in the global frame. -/
def outR (a b : ℕ) (p q : ℤ × ℤ) (col pc : Col) : List (Col × (ℤ × ℤ)) :=
  outcomes col (cellAt p.1.toNat ((a : ℤ) - 1 - p.1).toNat p.2.toNat ((b : ℤ) - 1 - p.2).toNat
    col pc (q - p))

/-- The move of an outcome list (`0` when no rule is enabled). -/
def mvOf (l : List (Col × (ℤ × ℤ))) : ℤ × ℤ := ((l.head?).map Prod.snd).getD 0

/-- **One round of the abstract run**: `G` (first) and `W` (second) each take the outcome of
their rule. -/
def stepA (a b : ℕ) (s : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  (s.1 + mvOf (outR a b s.1 s.2 cG cW), s.2 + mvOf (outR a b s.2 s.1 cW cG))

theorem clip_lt (n : ℕ) : clip n < 3 := by unfold clip; omega

/-- Read a clipped situation lemma at the real distances. -/
theorem outR_eq (a b : ℕ) (p q : ℤ × ℤ) (col pc : Col) :
    outR a b p q col pc = outcomes col (cellAt (clip p.1.toNat) (clip ((a : ℤ) - 1 - p.1).toNat)
      (clip p.2.toNat) (clip ((b : ℤ) - 1 - p.2).toNat) col pc (clipPo (q - p))) :=
  outcomes_clip _ _ _ _ _ _ _

/-- A node of the east pass: `G` on `(r, c)`, `W` east of it. -/
def E (r c : ℤ) : (ℤ × ℤ) × (ℤ × ℤ) := ((r, c), (r, c + 1))

theorem stepA_east {a b : ℕ} {r c : ℤ} (hr : 0 ≤ r ∧ r < a) (hc : 0 ≤ c ∧ c + 2 ≤ (b : ℤ) - 1) :
    stepA a b (E r c) = E r (c + 1) := by
  have hG : outR a b (r, c) (r, c + 1) cG cW = [(cG, (0, 1))] := by
    rw [outR_eq]
    have h2 : clip ((b : ℤ) - 1 - c).toNat = 2 := by unfold clip; omega
    have hpo : clipPo ((r, c + 1) - (r, c)) = (0, 1) := by
      simp only [Prod.mk_sub_mk, sub_self, add_sub_cancel_left]; decide
    simp only [h2, hpo]
    exact sit_eastG ⟨_, clip_lt _⟩ ⟨_, clip_lt _⟩ ⟨_, clip_lt _⟩
  have hW : outR a b (r, c + 1) (r, c) cW cG = [(cW, (0, 1))] := by
    rw [outR_eq]
    have hpo : clipPo ((r, c) - (r, c + 1)) = (0, -1) := by
      simp only [Prod.mk_sub_mk, sub_self, sub_add_cancel_left]; decide
    simp only [hpo]
    exact sit_eastW ⟨_, clip_lt _⟩ ⟨_, clip_lt _⟩ ⟨_, clip_lt _⟩ (by simp only [clip]; omega)
      ⟨_, clip_lt _⟩ (by simp only [clip]; omega)
  simp only [stepA, E, hG, hW, mvOf, List.head?_cons, Option.map_some, Option.getD_some,
    Prod.mk_add_mk, add_zero]

theorem clipPo_of (d : ℤ × ℤ) (h : d ∈ diamond) : clipPo d = d := if_pos h

/-- The other configurations of the run. -/
def T1 (b : ℕ) (r : ℤ) : (ℤ × ℤ) × (ℤ × ℤ) := ((r + 1, (b : ℤ) - 2), (r, (b : ℤ) - 1))
def Wp (r c : ℤ) : (ℤ × ℤ) × (ℤ × ℤ) := ((r, c), (r, c + 2))
def T2 (r : ℤ) : (ℤ × ℤ) × (ℤ × ℤ) := ((r + 1, 0), (r, 1))
def Tw (r : ℤ) : (ℤ × ℤ) × (ℤ × ℤ) := ((r, 1), (r, 1))

/-- Unfold one abstract round once both outcome lists are known. -/
theorem stepA_of {a b : ℕ} {s : (ℤ × ℤ) × (ℤ × ℤ)} {lG lW : List (Col × (ℤ × ℤ))}
    (hG : outR a b s.1 s.2 cG cW = lG) (hW : outR a b s.2 s.1 cW cG = lW) :
    stepA a b s = (s.1 + mvOf lG, s.2 + mvOf lW) := by
  simp only [stepA, hG, hW]

theorem mvOf_one (c : Col) (m : ℤ × ℤ) : mvOf [(c, m)] = m := rfl
theorem mvOf_nil : mvOf [] = 0 := rfl

/-- Clip a distance known to be at least `k ≤ 2`. -/
theorem clip_ge {x : ℤ} {k : ℕ} (hk : k ≤ 2) (h : (k : ℤ) ≤ x) : k ≤ clip x.toNat := by
  unfold clip; omega

theorem clip_eq {x : ℤ} {k : ℕ} (hk : k < 2) (h : x = k) : clip x.toNat = k := by
  unfold clip; omega

theorem clip_two {x : ℤ} (h : 2 ≤ x) : clip x.toNat = 2 := by unfold clip; omega

/-- Read a situation lemma at a robot: its offset to the partner, its clipped distances. -/
theorem outR_at (a b : ℕ) (p q : ℤ × ℤ) (col pc : Col) (n s w e : ℕ) (d : ℤ × ℤ)
    (hd : q - p = d) (hdm : d ∈ diamond) (hn : clip p.1.toNat = n)
    (hs : clip ((a : ℤ) - 1 - p.1).toNat = s) (hw : clip p.2.toNat = w)
    (he : clip ((b : ℤ) - 1 - p.2).toNat = e) :
    outR a b p q col pc = outcomes col (cellAt n s w e col pc d) := by
  rw [outR_eq, hd, clipPo_of d hdm, hn, hs, hw, he]

theorem stepA_pos {a b : ℕ} {pG pW : ℤ × ℤ} {lG lW : List (Col × (ℤ × ℤ))}
    (hG : outR a b pG pW cG cW = lG) (hW : outR a b pW pG cW cG = lW) :
    stepA a b (pG, pW) = (pG + mvOf lG, pW + mvOf lW) := by
  simp only [stepA, hG, hW]

/-- A clipped distance as an element of `Fin 3`. -/
def cl (x : ℤ) : Fin 3 := ⟨clip x.toNat, clip_lt _⟩

theorem cl_val (x : ℤ) : clip x.toNat = (cl x : ℕ) := rfl

theorem stepA_endE {a b : ℕ} {r : ℤ} (hb : 3 ≤ b) (hr : 0 ≤ r ∧ r + 1 < a) :
    stepA a b (E r ((b : ℤ) - 2)) = T1 b r := by
  have hG := outR_at a b (r, (b : ℤ) - 2) (r, (b : ℤ) - 2 + 1) cG cW (cl r) (cl ((a : ℤ) - 1 - r))
    (cl ((b : ℤ) - 2)) 1 (0, 1) (by ext <;> simp) (by decide) rfl rfl rfl
    (clip_eq (by norm_num) (by simp only; push_cast; ring))
  rw [sit_endG _ _ _ (clip_ge (by norm_num) (by omega)) (clip_ge (by norm_num) (by omega))] at hG
  have hW := outR_at a b (r, (b : ℤ) - 2 + 1) (r, (b : ℤ) - 2) cW cG (cl r) (cl ((a : ℤ) - 1 - r))
    (cl ((b : ℤ) - 2 + 1)) 0 (0, -1) (by ext <;> simp) (by decide) rfl rfl rfl
    (clip_eq (by norm_num) (by simp only; push_cast; ring))
  rw [sit_endW _ _ _ (clip_ge (by norm_num) (by omega))] at hW
  show stepA a b ((r, (b : ℤ) - 2), (r, (b : ℤ) - 2 + 1)) = _
  rw [stepA_pos hG hW, mvOf_one, mvOf_nil]
  simp only [T1, Prod.mk_add_mk, add_zero]
  congr 1 <;> ext <;> simp <;> ring

theorem stepA_endE_last {a b : ℕ} {r : ℤ} (hb : 3 ≤ b) (hr : 0 ≤ r ∧ r + 1 = a) :
    stepA a b (E r ((b : ℤ) - 2)) = E r ((b : ℤ) - 2) := by
  have hG := outR_at a b (r, (b : ℤ) - 2) (r, (b : ℤ) - 2 + 1) cG cW (cl r) 0
    (cl ((b : ℤ) - 2)) 1 (0, 1) (by ext <;> simp) (by decide) rfl
    (clip_eq (by norm_num) (by omega)) rfl (clip_eq (by norm_num) (by simp only; push_cast; ring))
  rw [sit_endG_last _ _ (clip_ge (by norm_num) (by omega))] at hG
  have hW := outR_at a b (r, (b : ℤ) - 2 + 1) (r, (b : ℤ) - 2) cW cG (cl r) (cl ((a : ℤ) - 1 - r))
    (cl ((b : ℤ) - 2 + 1)) 0 (0, -1) (by ext <;> simp) (by decide) rfl rfl rfl
    (clip_eq (by norm_num) (by simp only; push_cast; ring))
  rw [sit_endW _ _ _ (clip_ge (by norm_num) (by omega))] at hW
  show stepA a b ((r, (b : ℤ) - 2), (r, (b : ℤ) - 2 + 1)) = _
  rw [stepA_pos hG hW, mvOf_nil]
  simp [E]

theorem stepA_T1 {a b : ℕ} {r : ℤ} (hb : 3 ≤ b) (hr : 0 ≤ r ∧ r + 1 < a) :
    stepA a b (T1 b r) = Wp (r + 1) ((b : ℤ) - 3) := by
  have hG := outR_at a b (r + 1, (b : ℤ) - 2) (r, (b : ℤ) - 1) cG cW (cl (r + 1))
    (cl ((a : ℤ) - 1 - (r + 1))) (cl ((b : ℤ) - 2)) 1 (-1, 1) (by ext <;> simp <;> ring)
    (by decide) rfl rfl rfl (clip_eq (by norm_num) (by simp only; push_cast; ring))
  rw [sit_turn1G _ _ _ (clip_ge (by norm_num) (by omega)) (clip_ge (by norm_num) (by omega))] at hG
  have hW := outR_at a b (r, (b : ℤ) - 1) (r + 1, (b : ℤ) - 2) cW cG (cl r) (cl ((a : ℤ) - 1 - r))
    (cl ((b : ℤ) - 1)) 0 (1, -1) (by ext <;> simp <;> ring) (by decide) rfl rfl rfl
    (clip_eq (by norm_num) (by simp only; push_cast; ring))
  rw [sit_turn1W _ _ _ (clip_ge (by norm_num) (by omega)) (clip_ge (by norm_num) (by omega))] at hW
  show stepA a b ((r + 1, (b : ℤ) - 2), (r, (b : ℤ) - 1)) = _
  rw [stepA_pos hG hW, mvOf_one, mvOf_one]
  simp only [Wp, Prod.mk_add_mk]
  congr 1 <;> ext <;> simp <;> ring

theorem stepA_west {a b : ℕ} {r c : ℤ} (hr : 1 ≤ r ∧ r < a) (hc : 1 ≤ c ∧ c + 2 ≤ (b : ℤ) - 1) :
    stepA a b (Wp r c) = Wp r (c - 1) := by
  have hG := outR_at a b (r, c) (r, c + 2) cG cW (cl r) (cl ((a : ℤ) - 1 - r)) (cl c)
    (cl ((b : ℤ) - 1 - c)) (0, 2) (by ext <;> simp) (by decide) rfl rfl rfl rfl
  rw [sit_westG _ _ _ _ (clip_ge (by norm_num) (by omega)) (clip_ge (by norm_num) (by omega))
    (clip_ge (by norm_num) (by omega))] at hG
  have hW := outR_at a b (r, c + 2) (r, c) cW cG (cl r) (cl ((a : ℤ) - 1 - r)) (cl (c + 2))
    (cl ((b : ℤ) - 1 - (c + 2))) (0, -2) (by ext <;> simp) (by decide) rfl rfl rfl rfl
  rw [sit_westW _ _ _ _ (clip_ge (by norm_num) (by omega)) (clip_ge (by norm_num) (by omega))] at hW
  show stepA a b ((r, c), (r, c + 2)) = _
  rw [stepA_pos hG hW, mvOf_one, mvOf_one]
  simp only [Wp, Prod.mk_add_mk, add_zero]
  congr 1 <;> ext <;> simp <;> ring

theorem stepA_wend {a b : ℕ} {r : ℤ} (hb : 3 ≤ b) (hr : 1 ≤ r ∧ r + 1 < a) :
    stepA a b (Wp r 0) = T2 r := by
  have hG := outR_at a b (r, 0) (r, 0 + 2) cG cW (cl r) (cl ((a : ℤ) - 1 - r)) 0
    (cl ((b : ℤ) - 1 - 0)) (0, 2) (by ext <;> simp) (by decide) rfl rfl
    (clip_eq (by norm_num) (by simp)) rfl
  rw [sit_wendG _ _ _ (clip_ge (by norm_num) (by omega))
    (clip_ge (by norm_num) (by omega)) (clip_ge (by norm_num) (by omega))] at hG
  have hW := outR_at a b (r, 0 + 2) (r, 0) cW cG (cl r) (cl ((a : ℤ) - 1 - r)) (cl (0 + 2))
    (cl ((b : ℤ) - 1 - (0 + 2))) (0, -2) (by ext <;> simp) (by decide) rfl rfl rfl rfl
  rw [sit_westW _ _ _ _ (clip_ge (by norm_num) (by omega)) (clip_ge (by norm_num) (by omega))] at hW
  show stepA a b ((r, 0), (r, 0 + 2)) = _
  rw [stepA_pos hG hW, mvOf_one, mvOf_one]
  simp only [T2, Prod.mk_add_mk, add_zero]
  congr 1 <;> ext <;> simp

theorem stepA_wend_last {a b : ℕ} {r : ℤ} (hb : 3 ≤ b) (hr : 1 ≤ r ∧ r + 1 = a) :
    stepA a b (Wp r 0) = Tw r := by
  have hG := outR_at a b (r, 0) (r, 0 + 2) cG cW (cl r) 0 0 (cl ((b : ℤ) - 1 - 0)) (0, 2)
    (by ext <;> simp) (by decide) rfl (clip_eq (by norm_num) (by omega))
    (clip_eq (by norm_num) (by simp)) rfl
  rw [sit_wendG_last _ _ (clip_ge (by norm_num) (by omega))
    (clip_ge (by norm_num) (by omega))] at hG
  have hW := outR_at a b (r, 0 + 2) (r, 0) cW cG (cl r) (cl ((a : ℤ) - 1 - r)) (cl (0 + 2))
    (cl ((b : ℤ) - 1 - (0 + 2))) (0, -2) (by ext <;> simp) (by decide) rfl rfl rfl rfl
  rw [sit_westW _ _ _ _ (clip_ge (by norm_num) (by omega)) (clip_ge (by norm_num) (by omega))] at hW
  show stepA a b ((r, 0), (r, 0 + 2)) = _
  rw [stepA_pos hG hW, mvOf_one, mvOf_one]
  simp only [Tw, Prod.mk_add_mk]
  congr 1 <;> ext <;> simp

theorem stepA_T2 {a b : ℕ} {r : ℤ} (hb : 3 ≤ b) (hr : 1 ≤ r ∧ r + 1 < a) :
    stepA a b (T2 r) = E (r + 1) 0 := by
  have hG := outR_at a b (r + 1, 0) (r, 1) cG cW (cl (r + 1)) (cl ((a : ℤ) - 1 - (r + 1))) 0
    (cl ((b : ℤ) - 1 - 0)) (-1, 1) (by ext <;> simp) (by decide) rfl rfl
    (clip_eq (by norm_num) (by simp)) rfl
  rw [sit_turn2G _ _ _ (clip_ge (by norm_num) (by omega))
    (clip_ge (by norm_num) (by omega))] at hG
  have hW := outR_at a b (r, 1) (r + 1, 0) cW cG (cl r) (cl ((a : ℤ) - 1 - r)) 1
    (cl ((b : ℤ) - 1 - 1)) (1, -1) (by ext <;> simp) (by decide) rfl rfl
    (clip_eq (by norm_num) (by simp)) rfl
  rw [sit_turn2W _ _ _ (clip_ge (by norm_num) (by omega)) (clip_ge (by norm_num) (by omega))
    (clip_ge (by norm_num) (by omega))] at hW
  show stepA a b ((r + 1, 0), (r, 1)) = _
  rw [stepA_pos hG hW, mvOf_nil, mvOf_one]
  simp only [E, Prod.mk_add_mk, add_zero]
  congr 1 <;> ext <;> simp

theorem stepA_Tw {a b : ℕ} {r : ℤ} : stepA a b (Tw r) = Tw r := by
  have hG := outR_at a b (r, 1) (r, 1) cG cW (cl r) (cl ((a : ℤ) - 1 - r)) (cl 1)
    (cl ((b : ℤ) - 1 - 1)) (0, 0) (by ext <;> simp) (by decide) rfl rfl rfl rfl
  rw [sit_towerG] at hG
  have hW := outR_at a b (r, 1) (r, 1) cW cG (cl r) (cl ((a : ℤ) - 1 - r)) (cl 1)
    (cl ((b : ℤ) - 1 - 1)) (0, 0) (by ext <;> simp) (by decide) rfl rfl rfl rfl
  rw [sit_towerW] at hW
  show stepA a b ((r, 1), (r, 1)) = _
  rw [stepA_pos hG hW, mvOf_nil]
  simp [Tw]

/-! ### The main run (`b ≥ 3`): passes, the period of two rows, coverage, the end -/

theorem iter_east {a b : ℕ} {r : ℤ} (hr : 0 ≤ r ∧ r < a) (k : ℕ) (hk : (k : ℤ) ≤ (b : ℤ) - 2) :
    (stepA a b)^[k] (E r 0) = E r k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), stepA_east hr ⟨by omega, by omega⟩]
    push_cast; rfl

theorem iter_west {a b : ℕ} {r : ℤ} (hr : 1 ≤ r ∧ r < a) (k : ℕ) (hk : (k : ℤ) ≤ (b : ℤ) - 3) :
    (stepA a b)^[k] (Wp r ((b : ℤ) - 3)) = Wp r ((b : ℤ) - 3 - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), stepA_west hr ⟨by omega, by omega⟩]
    push_cast; congr 1; ring

/-- The rounds of two rows. -/
def P (b : ℕ) : ℕ := 2 * b - 1

/-- From the start of an east pass, the start of the west pass on the next row. -/
theorem to_west {a b : ℕ} (hb : 3 ≤ b) {r : ℤ} (hr : 0 ≤ r ∧ r + 1 < a) :
    (stepA a b)^[b] (E r 0) = Wp (r + 1) ((b : ℤ) - 3) := by
  have e : (stepA a b)^[b] (E r 0) = (stepA a b)^[1 + 1 + (b - 2)] (E r 0) := by
    rw [show 1 + 1 + (b - 2) = b by omega]
  rw [e, Function.iterate_add_apply, Function.iterate_add_apply,
    iter_east ⟨hr.1, by omega⟩ (b - 2) (by omega)]
  push_cast [Nat.cast_sub (by omega : 2 ≤ b)]
  simp only [Function.iterate_one]
  rw [stepA_endE hb hr, stepA_T1 hb hr]

/-- Two rows. -/
theorem two_rows {a b : ℕ} (hb : 3 ≤ b) {r : ℤ} (hr : 0 ≤ r ∧ r + 2 < a) :
    (stepA a b)^[P b] (E r 0) = E (r + 2) 0 := by
  have e : (stepA a b)^[P b] (E r 0) = (stepA a b)^[1 + 1 + (b - 3) + b] (E r 0) := by
    rw [show 1 + 1 + (b - 3) + b = P b by unfold P; omega]
  rw [e, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
    to_west hb ⟨hr.1, by omega⟩, iter_west ⟨by omega, by omega⟩ (b - 3) (by omega)]
  push_cast [Nat.cast_sub (by omega : 3 ≤ b)]
  rw [show (b : ℤ) - 3 - ((b : ℤ) - 3) = 0 by ring]
  simp only [Function.iterate_one]
  rw [stepA_wend hb ⟨by omega, by omega⟩, stepA_T2 hb ⟨by omega, by omega⟩]
  congr 1; ring

theorem rows {a b : ℕ} (hb : 3 ≤ b) (k : ℕ) (hk : 2 * (k : ℤ) < a) :
    (stepA a b)^[k * P b] (E 0 0) = E (2 * k) 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) * P b = P b + k * P b by ring, Function.iterate_add_apply, ih (by omega),
      two_rows hb ⟨by omega, by push_cast at hk; omega⟩]
    rw [show (2 : ℤ) * k + 2 = 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring]

/-- Some robot stands on the node. -/
def OccA (s : (ℤ × ℤ) × (ℤ × ℤ)) (p : ℤ × ℤ) : Prop := s.1 = p ∨ s.2 = p

/-- **Every node is visited** (`b ≥ 3`). -/
theorem cover_main {a b : ℕ} (hb : 3 ≤ b) {X : ℤ} {y : ℕ} (hX : 0 ≤ X ∧ X < a) (hy : y < b) :
    ∃ n, OccA ((stepA a b)^[n] (E 0 0)) (X, y) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, X = 2 * k ∨ X = 2 * k + 1 := ⟨(X / 2).toNat, by omega⟩
  have hk' : 2 * (k : ℤ) < a := by omega
  have hrows := rows (a := a) hb k hk'
  rcases hk with rfl | rfl
  · rcases (by omega : y ≤ b - 2 ∨ y = b - 1) with hY2 | hY2
    · refine ⟨y + k * P b, Or.inl ?_⟩
      rw [Function.iterate_add_apply, hrows, iter_east ⟨by omega, by omega⟩ _ (by omega)]
      simp [E]
    · refine ⟨(b - 2) + k * P b, Or.inr ?_⟩
      rw [Function.iterate_add_apply, hrows, iter_east ⟨by omega, by omega⟩ _ (by omega)]
      simp only [E, Prod.mk.injEq, true_and]
      push_cast [Nat.cast_sub (by omega : 2 ≤ b)]; omega
  · have hw := to_west (a := a) hb (r := 2 * k) ⟨by omega, by omega⟩
    rcases (by omega : y ≤ b - 3 ∨ y = b - 2 ∨ y = b - 1) with hY2 | hY2 | hY2
    · have hle : ((b - 3 - y : ℕ) : ℤ) ≤ (b : ℤ) - 3 := by omega
      have hval : (b : ℤ) - 3 - ((b - 3 - y : ℕ) : ℤ) = y := by omega
      refine ⟨(b - 3 - y) + (b + k * P b), Or.inl ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_add_apply, hrows, hw,
        iter_west ⟨by omega, by omega⟩ _ hle, hval]
      rfl
    · refine ⟨1 + ((b - 2) + k * P b), Or.inl ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_add_apply, hrows,
        iter_east ⟨by omega, by omega⟩ _ (by omega)]
      push_cast [Nat.cast_sub (by omega : 2 ≤ b)]
      simp only [Function.iterate_one]
      rw [stepA_endE hb ⟨by omega, by omega⟩]
      subst hY2
      simp only [T1, Prod.mk.injEq]
      push_cast [Nat.cast_sub (by omega : 2 ≤ b)]; simp
    · refine ⟨b + k * P b, Or.inr ?_⟩
      rw [Function.iterate_add_apply, hrows, hw]
      subst hY2
      simp only [Wp, Prod.mk.injEq]
      push_cast [Nat.cast_sub (by omega : 1 ≤ b)]; simp; ring

/-- **The main run ends** in a configuration no rule changes (`b ≥ 3`, `a ≥ 1`). -/
theorem end_main {a b : ℕ} (ha : 1 ≤ a) (hb : 3 ≤ b) :
    ∃ T s, (stepA a b)^[T] (E 0 0) = s ∧ stepA a b s = s := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, a = 2 * K + 1 ∨ a = 2 * K + 2 := ⟨(a - 1) / 2, by omega⟩
  have hrows := rows (a := a) hb K (by omega)
  rcases hK with hK | hK
  · refine ⟨(b - 2) + K * P b, E (2 * K) ((b : ℤ) - 2), ?_, stepA_endE_last hb ⟨by omega, by omega⟩⟩
    rw [Function.iterate_add_apply, hrows, iter_east ⟨by omega, by omega⟩ _ (by omega)]
    push_cast [Nat.cast_sub (by omega : 2 ≤ b)]; rfl
  · refine ⟨1 + ((b - 3) + (b + K * P b)), Tw (2 * K + 1), ?_, stepA_Tw⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply, hrows,
      to_west hb ⟨by omega, by omega⟩, iter_west ⟨by omega, by omega⟩ _ (by omega)]
    push_cast [Nat.cast_sub (by omega : 3 ≤ b)]
    rw [show (b : ℤ) - 3 - ((b : ℤ) - 3) = 0 by ring]
    simp only [Function.iterate_one]
    exact stepA_wend_last hb ⟨by omega, by omega⟩

theorem iterate_fixed {f : (ℤ × ℤ) × (ℤ × ℤ) → (ℤ × ℤ) × (ℤ × ℤ)} {x s : (ℤ × ℤ) × (ℤ × ℤ)}
    {T : ℕ} (h : f^[T] x = s) (hs : f s = s) (n : ℕ) : f^[T + n] x = s := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [← add_assoc, Function.iterate_succ_apply', ih, hs]

/-! ### The narrow grids, decided -/

-- two columns, `a ≥ 3`: the run of a 2 × a grid turned by a quarter
theorem sitV_G : ∀ n s : Fin 3, 2 ≤ s.val → outcomes cG (cellAt n s 1 0 cG cW (1, 0)) = [(cG, (1, 0))] := by
  decide
theorem sitV_W : ∀ n s : Fin 3, 1 ≤ n.val → 1 ≤ s.val →
    outcomes cW (cellAt n s 1 0 cW cG (-1, 0)) = [(cW, (1, 0))] := by
  decide
theorem sitV_endG : ∀ n : Fin 3, outcomes cG (cellAt n 1 1 0 cG cW (1, 0)) = [(cG, (0, -1))] := by decide
theorem sitV_endW : ∀ n : Fin 3, 2 ≤ n.val → outcomes cW (cellAt n 0 1 0 cW cG (-1, 0)) = [] := by decide
theorem sitVT1_G : ∀ n : Fin 3, 1 ≤ n.val → outcomes cG (cellAt n 1 0 1 cG cW (1, 1)) = [(cG, (-1, 0))] := by
  decide
theorem sitVT1_W : ∀ n : Fin 3, 2 ≤ n.val → outcomes cW (cellAt n 0 1 0 cW cG (-1, -1)) = [(cW, (0, -1))] := by
  decide
theorem sitVW_G : ∀ n : Fin 3, 1 ≤ n.val → outcomes cG (cellAt n 2 0 1 cG cW (2, 0)) = [(cG, (-1, 0))] := by
  decide
theorem sitVW_G0 : outcomes cG (cellAt 0 2 0 1 cG cW (2, 0)) = [(cG, (1, 0))] := by decide
theorem sitVW_W : ∀ n s : Fin 3, 2 ≤ n.val → outcomes cW (cellAt n s 0 1 cW cG (-2, 0)) = [(cW, (-1, 0))] := by
  decide

-- one column
theorem sitC_G : ∀ n : Fin 3, outcomes cG (cellAt n 2 0 0 cG cW (1, 0)) = [(cG, (1, 0))] := by decide
theorem sitC_G1 : ∀ n : Fin 3, outcomes cG (cellAt n 1 0 0 cG cW (1, 0)) = [] := by decide
theorem sitC_W : ∀ n s : Fin 3, 1 ≤ n.val → 1 ≤ s.val →
    outcomes cW (cellAt n s 0 0 cW cG (-1, 0)) = [(cW, (1, 0))] := by decide
theorem sitC_W0 : ∀ n : Fin 3, 1 ≤ n.val → outcomes cW (cellAt n 0 0 0 cW cG (-1, 0)) = [] := by decide

-- the grids 1 × 2 and 2 × 2
theorem sit12 : outcomes cG (cellAt 0 0 0 1 cG cW (0, 1)) = [] ∧
    outcomes cW (cellAt 0 0 1 0 cW cG (0, -1)) = [] := by decide
theorem sit22 : outcomes cG (cellAt 0 1 0 1 cG cW (0, 1)) = [(cG, (1, 0))] ∧
    outcomes cW (cellAt 0 1 1 0 cW cG (0, -1)) = [(cW, (1, 0))] ∧
    outcomes cG (cellAt 1 0 0 1 cG cW (0, 1)) = [] ∧
    outcomes cW (cellAt 1 0 1 0 cW cG (0, -1)) = [] := by decide

/-! ### The narrow runs -/

def V (r : ℤ) : (ℤ × ℤ) × (ℤ × ℤ) := ((r, 1), (r + 1, 1))
def VW (r : ℤ) : (ℤ × ℤ) × (ℤ × ℤ) := ((r, 0), (r + 2, 0))
def C (r : ℤ) : (ℤ × ℤ) × (ℤ × ℤ) := ((r, 0), (r + 1, 0))

theorem stepA_V {a : ℕ} {r : ℤ} (hr : 0 ≤ r ∧ r + 2 ≤ (a : ℤ) - 1) : stepA a 2 (V r) = V (r + 1) := by
  have hG := outR_at a 2 (r, 1) (r + 1, 1) cG cW (cl r) (cl ((a : ℤ) - 1 - r)) 1 0 (1, 0)
    (by ext <;> simp) (by decide) rfl rfl (clip_eq (by norm_num) (by simp)) (clip_eq (by norm_num) (by simp))
  rw [sitV_G _ _ (clip_ge (by norm_num) (by omega))] at hG
  have hW := outR_at a 2 (r + 1, 1) (r, 1) cW cG (cl (r + 1)) (cl ((a : ℤ) - 1 - (r + 1))) 1 0 (-1, 0)
    (by ext <;> simp) (by decide) rfl rfl (clip_eq (by norm_num) (by simp)) (clip_eq (by norm_num) (by simp))
  rw [sitV_W _ _ (clip_ge (by norm_num) (by omega)) (clip_ge (by norm_num) (by omega))] at hW
  show stepA a 2 ((r, 1), (r + 1, 1)) = _
  rw [stepA_pos hG hW, mvOf_one, mvOf_one]
  simp only [V, Prod.mk_add_mk, add_zero]

theorem stepA_Vend {a : ℕ} (ha : 3 ≤ a) :
    stepA a 2 (V ((a : ℤ) - 2)) = (((a : ℤ) - 2, 0), ((a : ℤ) - 1, 1)) := by
  have hG := outR_at a 2 ((a : ℤ) - 2, 1) ((a : ℤ) - 2 + 1, 1) cG cW (cl ((a : ℤ) - 2)) 1 1 0 (1, 0)
    (by ext <;> simp) (by decide) rfl (clip_eq (by norm_num) (by ring))
    (clip_eq (by norm_num) (by simp)) (clip_eq (by norm_num) (by simp))
  rw [sitV_endG] at hG
  have hW := outR_at a 2 ((a : ℤ) - 2 + 1, 1) ((a : ℤ) - 2, 1) cW cG (cl ((a : ℤ) - 2 + 1)) 0 1 0
    (-1, 0) (by ext <;> simp) (by decide) rfl (clip_eq (by norm_num) (by ring))
    (clip_eq (by norm_num) (by simp)) (clip_eq (by norm_num) (by simp))
  rw [sitV_endW _ (clip_ge (by norm_num) (by omega))] at hW
  show stepA a 2 (((a : ℤ) - 2, 1), ((a : ℤ) - 2 + 1, 1)) = _
  rw [stepA_pos hG hW, mvOf_one, mvOf_nil]
  simp only [Prod.mk_add_mk, add_zero]
  congr 1 <;> ext <;> simp <;> ring

theorem stepA_VT1 {a : ℕ} (ha : 3 ≤ a) :
    stepA a 2 (((a : ℤ) - 2, 0), ((a : ℤ) - 1, 1)) = VW ((a : ℤ) - 3) := by
  have hG := outR_at a 2 ((a : ℤ) - 2, 0) ((a : ℤ) - 1, 1) cG cW (cl ((a : ℤ) - 2)) 1 0 1 (1, 1)
    (by ext <;> simp <;> ring) (by decide) rfl (clip_eq (by norm_num) (by ring))
    (clip_eq (by norm_num) (by simp)) (clip_eq (by norm_num) (by simp))
  rw [sitVT1_G _ (clip_ge (by norm_num) (by omega))] at hG
  have hW := outR_at a 2 ((a : ℤ) - 1, 1) ((a : ℤ) - 2, 0) cW cG (cl ((a : ℤ) - 1)) 0 1 0 (-1, -1)
    (by ext <;> simp <;> ring) (by decide) rfl (clip_eq (by norm_num) (by ring))
    (clip_eq (by norm_num) (by simp)) (clip_eq (by norm_num) (by simp))
  rw [sitVT1_W _ (clip_ge (by norm_num) (by omega))] at hW
  rw [stepA_pos hG hW, mvOf_one, mvOf_one]
  simp only [VW, Prod.mk_add_mk]
  congr 1 <;> ext <;> simp <;> ring

theorem stepA_VW {a : ℕ} {r : ℤ} (hr : 1 ≤ r ∧ r + 2 ≤ (a : ℤ) - 1) : stepA a 2 (VW r) = VW (r - 1) := by
  have hG := outR_at a 2 (r, 0) (r + 2, 0) cG cW (cl r) 2 0 1 (2, 0)
    (by ext <;> simp) (by decide) rfl (clip_two (by omega)) (clip_eq (by norm_num) (by simp))
    (clip_eq (by norm_num) (by simp))
  rw [sitVW_G _ (clip_ge (by norm_num) (by omega))] at hG
  have hW := outR_at a 2 (r + 2, 0) (r, 0) cW cG (cl (r + 2)) (cl ((a : ℤ) - 1 - (r + 2))) 0 1 (-2, 0)
    (by ext <;> simp) (by decide) rfl rfl (clip_eq (by norm_num) (by simp)) (clip_eq (by norm_num) (by simp))
  rw [sitVW_W _ _ (clip_ge (by norm_num) (by omega))] at hW
  show stepA a 2 ((r, 0), (r + 2, 0)) = _
  rw [stepA_pos hG hW, mvOf_one, mvOf_one]
  simp only [VW, Prod.mk_add_mk, add_zero]
  congr 1 <;> ext <;> simp <;> ring

theorem stepA_VW0 {a : ℕ} (ha : 3 ≤ a) : stepA a 2 (VW 0) = ((1, 0), (1, 0)) := by
  have hG := outR_at a 2 (0, 0) (0 + 2, 0) cG cW 0 2 0 1 (2, 0)
    (by ext <;> simp) (by decide) (clip_eq (by norm_num) (by simp)) (clip_two (by omega))
    (clip_eq (by norm_num) (by simp)) (clip_eq (by norm_num) (by simp))
  rw [sitVW_G0] at hG
  have hW := outR_at a 2 (0 + 2, 0) (0, 0) cW cG 2 (cl ((a : ℤ) - 1 - (0 + 2))) 0 1 (-2, 0)
    (by ext <;> simp) (by decide) (clip_two (by simp)) rfl (clip_eq (by norm_num) (by simp))
    (clip_eq (by norm_num) (by simp))
  rw [show (2 : ℕ) = ((2 : Fin 3) : ℕ) from rfl, sitVW_W _ _ (by decide)] at hW
  show stepA a 2 ((0, 0), (0 + 2, 0)) = _
  rw [stepA_pos hG hW, mvOf_one, mvOf_one]
  congr 1 <;> ext <;> simp

theorem stepA_tower {a b : ℕ} (p : ℤ × ℤ) : stepA a b (p, p) = (p, p) := by
  have hG := outR_at a b p p cG cW (cl p.1) (cl ((a : ℤ) - 1 - p.1)) (cl p.2) (cl ((b : ℤ) - 1 - p.2))
    (0, 0) (by ext <;> simp) (by decide) rfl rfl rfl rfl
  rw [sit_towerG] at hG
  have hW := outR_at a b p p cW cG (cl p.1) (cl ((a : ℤ) - 1 - p.1)) (cl p.2) (cl ((b : ℤ) - 1 - p.2))
    (0, 0) (by ext <;> simp) (by decide) rfl rfl rfl rfl
  rw [sit_towerW] at hW
  rw [stepA_pos hG hW, mvOf_nil]; simp

theorem stepA_C {a : ℕ} {r : ℤ} (hr : 0 ≤ r ∧ r + 2 ≤ (a : ℤ) - 1) : stepA a 1 (C r) = C (r + 1) := by
  have hG := outR_at a 1 (r, 0) (r + 1, 0) cG cW (cl r) 2 0 0 (1, 0)
    (by ext <;> simp) (by decide) rfl (clip_two (by omega)) (clip_eq (by norm_num) (by simp))
    (clip_eq (by norm_num) (by simp))
  rw [sitC_G] at hG
  have hW := outR_at a 1 (r + 1, 0) (r, 0) cW cG (cl (r + 1)) (cl ((a : ℤ) - 1 - (r + 1))) 0 0 (-1, 0)
    (by ext <;> simp) (by decide) rfl rfl (clip_eq (by norm_num) (by simp)) (clip_eq (by norm_num) (by simp))
  rw [sitC_W _ _ (clip_ge (by norm_num) (by omega)) (clip_ge (by norm_num) (by omega))] at hW
  show stepA a 1 ((r, 0), (r + 1, 0)) = _
  rw [stepA_pos hG hW, mvOf_one, mvOf_one]
  simp only [C, Prod.mk_add_mk, add_zero]

theorem stepA_Cend {a : ℕ} (ha : 2 ≤ a) : stepA a 1 (C ((a : ℤ) - 2)) = C ((a : ℤ) - 2) := by
  have hG := outR_at a 1 ((a : ℤ) - 2, 0) ((a : ℤ) - 2 + 1, 0) cG cW (cl ((a : ℤ) - 2)) 1 0 0 (1, 0)
    (by ext <;> simp) (by decide) rfl (clip_eq (by norm_num) (by ring))
    (clip_eq (by norm_num) (by simp)) (clip_eq (by norm_num) (by simp))
  rw [sitC_G1] at hG
  have hW := outR_at a 1 ((a : ℤ) - 2 + 1, 0) ((a : ℤ) - 2, 0) cW cG (cl ((a : ℤ) - 2 + 1)) 0 0 0
    (-1, 0) (by ext <;> simp) (by decide) rfl (clip_eq (by norm_num) (by ring))
    (clip_eq (by norm_num) (by simp)) (clip_eq (by norm_num) (by simp))
  rw [sitC_W0 _ (clip_ge (by norm_num) (by omega))] at hW
  show stepA a 1 (((a : ℤ) - 2, 0), ((a : ℤ) - 2 + 1, 0)) = _
  rw [stepA_pos hG hW, mvOf_nil]; simp [C]

theorem iter_V {a : ℕ} (k : ℕ) (hk : (k : ℤ) ≤ (a : ℤ) - 2) : (stepA a 2)^[k] (V 0) = V k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih (by omega), stepA_V ⟨by omega, by omega⟩]; push_cast; rfl

theorem iter_VW {a : ℕ} (k : ℕ) (hk : (k : ℤ) ≤ (a : ℤ) - 3) :
    (stepA a 2)^[k] (VW ((a : ℤ) - 3)) = VW ((a : ℤ) - 3 - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), stepA_VW ⟨by omega, by omega⟩]
    push_cast; congr 1; ring

theorem iter_C {a : ℕ} (k : ℕ) (hk : (k : ℤ) ≤ (a : ℤ) - 2) : (stepA a 1)^[k] (C 0) = C k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih (by omega), stepA_C ⟨by omega, by omega⟩]; push_cast; rfl

/-- **The designated start** on the grid of `a` rows and `b` columns. -/
def startA (a b : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  if b = 1 then (if a = 1 then ((0, 0), (0, 0)) else C 0)
  else if b = 2 ∧ 3 ≤ a then V 0 else E 0 0

/-- **The abstract run explores every grid and ends.** -/
theorem runA {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∀ X Y : ℤ, 0 ≤ X → X < a → 0 ≤ Y → Y < b → ∃ n, OccA ((stepA a b)^[n] (startA a b)) (X, Y)) ∧
      ∃ T s, (stepA a b)^[T] (startA a b) = s ∧ stepA a b s = s := by
  rcases (by omega : b = 1 ∨ b = 2 ∨ 3 ≤ b) with rfl | rfl | hb3
  · rcases (by omega : a = 1 ∨ 2 ≤ a) with rfl | ha2
    · refine ⟨fun X Y h1 h2 h3 h4 => ⟨0, Or.inl ?_⟩, 0, _, rfl, stepA_tower _⟩
      simp [startA]; omega
    · have hs : startA a 1 = C 0 := by simp [startA]; omega
      rw [hs]
      refine ⟨fun X Y h1 h2 h3 h4 => ?_, (a - 2), C ((a : ℤ) - 2), ?_, stepA_Cend ha2⟩
      · rcases (by omega : X ≤ (a : ℤ) - 2 ∨ X = (a : ℤ) - 1) with hX | hX
        · refine ⟨X.toNat, Or.inl ?_⟩
          rw [iter_C _ (by omega)]; simp [C]; omega
        · refine ⟨a - 2, Or.inr ?_⟩
          rw [iter_C _ (by omega)]; simp only [C, Prod.mk.injEq]
          push_cast [Nat.cast_sub ha2]; omega
      · rw [iter_C _ (by omega)]; push_cast [Nat.cast_sub ha2]; rfl
  · rcases (by omega : a = 1 ∨ a = 2 ∨ 3 ≤ a) with rfl | rfl | ha3
    · have hs : startA 1 2 = E 0 0 := by simp [startA]
      have hfix : stepA 1 2 (E 0 0) = E 0 0 := by
        have hG := outR_at 1 2 (0, 0) (0, 1) cG cW 0 0 0 1 (0, 1) (by ext <;> simp) (by decide)
          (by decide) (by decide) (by decide) (by decide)
        rw [sit12.1] at hG
        have hW := outR_at 1 2 (0, 1) (0, 0) cW cG 0 0 1 0 (0, -1) (by ext <;> simp) (by decide)
          (by decide) (by decide) (by decide) (by decide)
        rw [sit12.2] at hW
        show stepA 1 2 ((0, 0), (0, 0 + 1)) = _
        rw [show ((0 : ℤ), (0 : ℤ) + 1) = (0, 1) by simp, stepA_pos hG hW, mvOf_nil]; simp [E]
      rw [hs]
      refine ⟨fun X Y h1 h2 h3 h4 => ⟨0, ?_⟩, 0, _, rfl, hfix⟩
      simp only [OccA, E, Function.iterate_zero, id, Prod.mk.injEq]; omega
    · have hs : startA 2 2 = E 0 0 := by simp [startA]
      have h1 : stepA 2 2 (E 0 0) = ((1, 0), (1, 1)) := by
        have hG := outR_at 2 2 (0, 0) (0, 1) cG cW 0 1 0 1 (0, 1) (by ext <;> simp) (by decide)
          (by decide) (by decide) (by decide) (by decide)
        rw [sit22.1] at hG
        have hW := outR_at 2 2 (0, 1) (0, 0) cW cG 0 1 1 0 (0, -1) (by ext <;> simp) (by decide)
          (by decide) (by decide) (by decide) (by decide)
        rw [sit22.2.1] at hW
        show stepA 2 2 ((0, 0), (0, 0 + 1)) = _
        rw [show ((0 : ℤ), (0 : ℤ) + 1) = (0, 1) by simp, stepA_pos hG hW, mvOf_one, mvOf_one]
        congr 1
      have h2 : stepA 2 2 ((1, 0), (1, 1)) = ((1, 0), (1, 1)) := by
        have hG := outR_at 2 2 (1, 0) (1, 1) cG cW 1 0 0 1 (0, 1) (by ext <;> simp) (by decide)
          (by decide) (by decide) (by decide) (by decide)
        rw [sit22.2.2.1] at hG
        have hW := outR_at 2 2 (1, 1) (1, 0) cW cG 1 0 1 0 (0, -1) (by ext <;> simp) (by decide)
          (by decide) (by decide) (by decide) (by decide)
        rw [sit22.2.2.2] at hW
        rw [stepA_pos hG hW, mvOf_nil]; simp
      rw [hs]
      refine ⟨fun X Y hX1 hX2 hY1 hY2 => ?_, 1, _, by simpa using h1, h2⟩
      rcases (by omega : X = 0 ∨ X = 1) with rfl | rfl
      · exact ⟨0, by simp [OccA, E]; omega⟩
      · exact ⟨1, by simp [h1, OccA]; omega⟩
    · have hs : startA a 2 = V 0 := by simp [startA]; omega
      rw [hs]
      have hV := iter_V (a := a) (a - 2) (by omega)
      have hVe : (stepA a 2)^[1 + (a - 2)] (V 0) = (((a : ℤ) - 2, 0), ((a : ℤ) - 1, 1)) := by
        rw [Function.iterate_add_apply, hV]; push_cast [Nat.cast_sub (by omega : 2 ≤ a)]
        exact stepA_Vend ha3
      have hVW : (stepA a 2)^[1 + (1 + (a - 2))] (V 0) = VW ((a : ℤ) - 3) := by
        rw [Function.iterate_add_apply, hVe]; exact stepA_VT1 ha3
      have hVW0 : (stepA a 2)^[(a - 3) + (1 + (1 + (a - 2)))] (V 0) = VW 0 := by
        rw [Function.iterate_add_apply, hVW, iter_VW _ (by omega)]
        push_cast [Nat.cast_sub (by omega : 3 ≤ a)]; congr 1; ring
      have hT : (stepA a 2)^[1 + ((a - 3) + (1 + (1 + (a - 2))))] (V 0) = ((1, 0), (1, 0)) := by
        rw [Function.iterate_add_apply, hVW0]; exact stepA_VW0 ha3
      refine ⟨fun X Y hX1 hX2 hY1 hY2 => ?_, _, _, hT, stepA_tower _⟩
      rcases (by omega : Y = 0 ∨ Y = 1) with rfl | rfl
      · rcases (by omega : X ≤ (a : ℤ) - 3 ∨ X = (a : ℤ) - 2 ∨ X = (a : ℤ) - 1) with hX | hX | hX
        · refine ⟨(((a : ℤ) - 3 - X).toNat) + (1 + (1 + (a - 2))), Or.inl ?_⟩
          rw [Function.iterate_add_apply, hVW, iter_VW _ (by omega)]
          simp only [VW, Prod.mk.injEq, and_true]; omega
        · exact ⟨_, Or.inl (by rw [hVe]; simp only [Prod.mk.injEq, and_true]; omega)⟩
        · exact ⟨_, Or.inr (by rw [hVW]; simp only [VW, Prod.mk.injEq, and_true]; omega)⟩
      · rcases (by omega : X ≤ (a : ℤ) - 2 ∨ X = (a : ℤ) - 1) with hX | hX
        · refine ⟨X.toNat, Or.inl ?_⟩
          rw [iter_V _ (by omega)]; simp [V]; omega
        · refine ⟨a - 2, Or.inr ?_⟩
          rw [hV]; simp only [V, Prod.mk.injEq, and_true]
          push_cast [Nat.cast_sub (by omega : 2 ≤ a)]; omega
  · have hs : startA a b = E 0 0 := by
      simp only [startA]; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    rw [hs]
    obtain ⟨T, s, hT, hs'⟩ := end_main (a := a) ha hb3
    refine ⟨fun X Y hX1 hX2 hY1 hY2 => ?_, T, s, hT, hs'⟩
    obtain ⟨y, rfl⟩ : ∃ y : ℕ, Y = y := ⟨Y.toNat, by omega⟩
    exact cover_main hb3 ⟨hX1, hX2⟩ (by omega)

/-! ### The rule table is deterministic, in every situation -/

/-- The partner's offsets a robot may see (the diamond, the robot's own node for a tower), and a
far sentinel. -/
def poList : List (ℤ × ℤ) := diamond ++ [(9, 9)]

/-- The colours of a robot and of its partner. -/
def colOf (g : Bool) : Col := if g then cG else cW
def pcOf (g : Bool) : Col := if g then cW else cG

/-- The check of one situation: at most one outcome, and it is a step to a neighbour on the grid. -/
def detOK (n s w e : ℕ) (po : ℤ × ℤ) (g : Bool) : Bool :=
  let l := outcomes (colOf g) (cellAt n s w e (colOf g) (pcOf g) po)
  decide (l.length ≤ 1) &&
    (match l.head? with
     | none => true
     | some x => decide (mNorm x.2 = 1) && (cellAt n s w e (colOf g) (pcOf g) po x.2).isSome)

set_option maxRecDepth 100000 in
theorem det_n0 : ∀ s w e : Fin 3, ∀ po ∈ poList, ∀ g : Bool, detOK 0 s w e po g = true := by decide

set_option maxRecDepth 100000 in
theorem det_n1 : ∀ s w e : Fin 3, ∀ po ∈ poList, ∀ g : Bool, detOK 1 s w e po g = true := by decide

set_option maxRecDepth 100000 in
theorem det_n2 : ∀ s w e : Fin 3, ∀ po ∈ poList, ∀ g : Bool, detOK 2 s w e po g = true := by decide

/-- **Determinism**: in every situation the rules give at most one outcome, a step to a neighbour
on the grid. -/
theorem det_all (n s w e : Fin 3) (po : ℤ × ℤ) (hpo : po ∈ poList) (g : Bool) :
    detOK n s w e po g = true := by
  obtain ⟨n, hn⟩ := n
  interval_cases n
  · exact det_n0 s w e po hpo g
  · exact det_n1 s w e po hpo g
  · exact det_n2 s w e po hpo g

/-! ## D. Frames: the rotations of the guards -/

theorem qRot4 (v : ℤ × ℤ) : qRot^[4] v = v := by
  obtain ⟨x, y⟩ := v; simp [Function.iterate_succ, qRot]

theorem qRotInv_eq (v : ℤ × ℤ) : qRotInv v = qRot^[3] v := by
  obtain ⟨x, y⟩ := v; simp [Function.iterate_succ, qRot, qRotInv]

theorem rot_mod (k : ℕ) (v : ℤ × ℤ) : rot k v = rot (k % 4) v := by
  unfold rot
  conv_lhs => rw [← Nat.mod_add_div k 4, Function.iterate_add_apply]
  congr 1
  induction k / 4 with
  | zero => rfl
  | succ m ih => rw [Nat.mul_succ, Function.iterate_add_apply, qRot4, ih]

theorem rot_add (j k : ℕ) (v : ℤ × ℤ) : rot j (rot k v) = rot (j + k) v := by
  unfold rot; rw [← Function.iterate_add_apply]

/-- An oriented frame turns by `t` quarter turns. -/
theorem fwd_rot (f : GFrame) (hf : f.mirror = false) (v : ℤ × ℤ) : f.fwd v = rot f.turns.val v := by
  simp [GFrame.fwd, hf, rot]

theorem bwd_rot (f : GFrame) (hf : f.mirror = false) (v : ℤ × ℤ) :
    f.bwd v = rot (4 - f.turns.val) v := by
  have := f.bwd_fwd (rot (4 - f.turns.val) v)
  rw [fwd_rot f hf, rot_add, show f.turns.val + (4 - f.turns.val) = 4 by omega] at this
  rw [← this]; simp [rot, qRot4]

/-- **The outcomes in a rotated frame** are the global outcomes, renamed by the frame. -/
theorem mem_outcomes_frame (f : GFrame) (hf : f.mirror = false) (col : Col) (cell : ℤ × ℤ → Cell)
    (x : Col × (ℤ × ℤ)) :
    x ∈ outcomes col (fun δ => cell (f.bwd δ)) ↔ (x.1, f.bwd x.2) ∈ outcomes col cell := by
  have ht := f.turns.isLt
  have hmatch : ∀ (r : Rule) (k : ℕ), r.matches k (fun δ => cell (f.bwd δ)) =
      r.matches (k + (4 - f.turns.val)) cell := by
    intro r k
    unfold Rule.matches
    congr 1; funext c
    show (r.at c).ok (cell (f.bwd (rot k c))) = _
    rw [bwd_rot f hf, rot_add, Nat.add_comm]
  simp only [outcomes, List.mem_flatMap, List.mem_filter, List.mem_filterMap]
  constructor
  · rintro ⟨r, ⟨hr, hc⟩, k, hk, hm⟩
    split_ifs at hm with hmk
    obtain rfl := Option.some_inj.1 hm
    refine ⟨r, ⟨hr, hc⟩, (k + (4 - f.turns.val)) % 4, by simp; omega, ?_⟩
    rw [hmatch] at hmk
    rw [if_pos (by rw [rot_mod_matches] at hmk; exact hmk)]
    simp only [Option.some.injEq, Prod.mk.injEq, true_and]
    rw [bwd_rot f hf, rot_add, rot_mod (4 - f.turns.val + k), Nat.add_comm]
  · rintro ⟨r, ⟨hr, hc⟩, j, hj, hm⟩
    split_ifs at hm with hmj
    have hm' := Option.some_inj.1 hm
    refine ⟨r, ⟨hr, hc⟩, (j + f.turns.val) % 4, by simp; omega, ?_⟩
    have hmk : r.matches ((j + f.turns.val) % 4) (fun δ => cell (f.bwd δ)) = true := by
      rw [hmatch, rot_mod_matches]
      rw [show ((j + f.turns.val) % 4 + (4 - f.turns.val)) % 4 = j % 4 by omega]
      rw [← rot_mod_matches]; exact hmj
    rw [if_pos hmk]
    simp only [Option.some.injEq]
    obtain ⟨x1, x2⟩ := x
    simp only [Prod.mk.injEq] at hm' ⊢
    refine ⟨hm'.1, ?_⟩
    have h2 := congrArg f.fwd hm'.2
    rw [GFrame.fwd_bwd, fwd_rot f hf, rot_add] at h2
    rw [← h2, rot_mod, rot_mod (f.turns.val + j)]; congr 1; omega
where
  rot_mod_matches {r : Rule} {k : ℕ} {cell : ℤ × ℤ → Cell} :
      r.matches k cell = r.matches (k % 4) cell := by
    unfold Rule.matches; congr 1; funext c; rw [rot_mod]

/-- **The decision in a rotated frame**, when the rules give at most one outcome. -/
theorem head_frame (f : GFrame) (hf : f.mirror = false) (col : Col) (cell : ℤ × ℤ → Cell)
    (hlen : (outcomes col cell).length ≤ 1) :
    (outcomes col (fun δ => cell (f.bwd δ))).head? =
      (outcomes col cell).head?.map (fun x => (x.1, f.fwd x.2)) := by
  have hmem := mem_outcomes_frame f hf col cell
  rcases h : outcomes col cell with _ | ⟨y, _ | ⟨z, l⟩⟩
  · rw [h] at hmem
    have : outcomes col (fun δ => cell (f.bwd δ)) = [] :=
      List.eq_nil_iff_forall_not_mem.2 (fun x hx => by simpa using (hmem x).1 hx)
    simp [this]
  · rw [h] at hmem
    have hy : (y.1, f.fwd y.2) ∈ outcomes col (fun δ => cell (f.bwd δ)) := by
      rw [hmem]; simp [GFrame.bwd_fwd]
    obtain ⟨x, l', hx⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hy)
    rw [hx]
    have hx1 : x ∈ outcomes col (fun δ => cell (f.bwd δ)) := by rw [hx]; simp
    have := (hmem x).1 hx1
    simp only [List.mem_singleton] at this
    simp only [List.head?_cons, Option.map_some, Option.some.injEq]
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    simp only [Prod.mk.injEq] at this ⊢
    refine ⟨this.1, ?_⟩
    rw [← this.2, GFrame.fwd_bwd]
  · rw [h] at hlen; simp at hlen

end MobilityMatters.Survey.ExplorationLuminous.GridNagahama
