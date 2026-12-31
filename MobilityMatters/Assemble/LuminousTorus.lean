module

public import MobilityMatters.Formalization.TeamFromInstance
public import Mathlib.Data.ZMod.Basic

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# The assembler of the luminous torus variants of `exploration-luminous` (`φ = 2`)

The survey's variants "Tori, FSYNC, perpetual, no chirality, `φ = 2`"
(`torus-fsync-perpetual-phi2`) and "Tori, FSYNC, perpetual, chirality, `φ = 2`"
(`torus-fsync-perpetual-chirality-phi2`), on the model of Darwich, Ulucan, Bramas, Lamani,
Durand and Lafourcade (*Perpetual torus exploration by myopic luminous robots*, TCS 2023,
Section 3), as `Model`s.  This follows the pattern of `Assemble/LuminousGrid.lean`.

* **Instances** (`TorusWorld`): the `C × R` tori, `C, R ≥ 3`; the nodes are `ZMod C × ZMod R`,
  two nodes being adjacent when they differ by one step in one coordinate.  An algorithm of
  `k` robots **admits** the tori whose sides are both at least `k φ + 1 = 2k + 1` (the paper's
  assumption, recorded by the survey in every result of the variants: "torus with both sides
  at least `kφ + 1`").
* **Algorithms** (`TorusAlgo`): a team of `robots ≥ 1` robots with a light of `colours ≥ 1`
  colours and no other memory, a **rule table** on the views (a new colour and a move in the
  frame of the canonical view), and a **designated start** on every torus (the paper's `Init`).
  The rule reads only the view, so the robots do not know `C` or `R`.
* **The view** (`φ = 2`, `viewT`): the own colour, the colours on the robot's node, and the
  contents of the twelve nodes at distance at most two (the four neighbours, the four nodes at
  distance two in a straight line, the four diagonal nodes), each the multiset of the colours on
  it (a count per colour).  **Opacity** ("if three robots are aligned, the two at the ends do
  not see each other"): a node at distance two in a straight line is **hidden** when the node
  between it and the robot is occupied (`wcell`).  A diagonal node is never hidden.
* **Frames.**  The scheduler picks, for every robot in every round, a frame among a set `F` of
  symmetries of the square, and the robot sees its neighbourhood in that frame.  The canonical
  view is the least copy of the neighbourhood under the frames of `F` (`canonF`); an
  admissible scheduler gives every robot a frame of `F` that realises it (`AdmissibleT`), and
  the move is read in that frame.  **No chirality, self-inconsistent robots**: `F` is the eight
  symmetries (`allFrames`); **chirality**: `F` is the four rotations (`rotFrames`).
* **FSYNC** (`stepT`, `runT`): every robot moves in every round.
* **Goal** (`SolvesTorus`): the start is exclusive, and for every admissible scheduler, no two
  robots ever share a node, no two robots ever swap along an edge (**exclusivity**: the paper
  calls an algorithm that allows a collision or a swap incorrect), and every node is visited at
  infinitely many rounds (**perpetual exploration**, Definition 1 of the paper).
* **Measures**: the team (`agents`) and the number of colours (`colours`).  Memory and time are
  not measured (`0`); no claim of the two variants bounds them.

`canonSched_admissible`: every algorithm has an admissible scheduler (the canonical frames), so
`SolvesTorus` is not vacuous.
-/

namespace MobilityMatters.Assemble.LuminousTorus

open MobilityMatters.Formalization

/-! ## Geometry -/

/-- The eight symmetries of the square, acting on the offsets: the four rotations
(counterclockwise, `0..3`), then the four reflections (`4..7`). -/
def act (g : Fin 8) (o : ℤ × ℤ) : ℤ × ℤ :=
  match g.val with
  | 0 => (o.1, o.2)
  | 1 => (-o.2, o.1)
  | 2 => (-o.1, -o.2)
  | 3 => (o.2, -o.1)
  | 4 => (-o.1, o.2)
  | 5 => (-o.2, -o.1)
  | 6 => (o.1, -o.2)
  | _ => (o.2, o.1)

/-- The frames of robots **without chirality** (self-inconsistent): the eight symmetries. -/
def allFrames : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]

/-- The frames of robots **with chirality**: the four rotations. -/
def rotFrames : List (Fin 8) := [0, 1, 2, 3]

/-- The twelve nodes a robot sees at `φ = 2`, as offsets: the four neighbours (east, north,
west, south), the four nodes at distance two in a straight line, the four diagonal nodes. -/
def slot (i : Fin 12) : ℤ × ℤ :=
  match i.val with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | 3 => (0, -1)
  | 4 => (2, 0)
  | 5 => (0, 2)
  | 6 => (-2, 0)
  | 7 => (0, -2)
  | 8 => (1, 1)
  | 9 => (-1, 1)
  | 10 => (-1, -1)
  | _ => (1, -1)

/-- A node of the `C × R` torus. -/
abbrev Pos (C R : ℕ) := ZMod C × ZMod R

/-- The node at the offset `o` from the node `p`. -/
def shift {C R : ℕ} (p : Pos C R) (o : ℤ × ℤ) : Pos C R :=
  (p.1 + (o.1 : ZMod C), p.2 + (o.2 : ZMod R))

/-- The offsets at distance two in a straight line. -/
def isFar (o : ℤ × ℤ) : Bool :=
  (o.1 = 2 ∨ o.1 = -2) ∧ o.2 = 0 ∨ o.1 = 0 ∧ (o.2 = 2 ∨ o.2 = -2)

/-- The node between the robot and the node at the offset `o` (for a far offset). -/
def half (o : ℤ × ℤ) : ℤ × ℤ := (o.1 / 2, o.2 / 2)

/-! ## Robots, configurations, views -/

/-- The content of a node as a robot sees it: hidden (opacity), or the multiset of the colours
on the node, as the list of the numbers of robots of each colour (`colours` entries). -/
inductive TCell where
  | hidden
  | node (counts : List ℕ)
  deriving DecidableEq

/-- A robot: its node and the colour of its light (its only memory). -/
structure TBot (C R k : ℕ) where
  pos : Pos C R
  col : Fin k

/-- A configuration of `r` robots with `k` colours on the `C × R` torus. -/
abbrev TConfig (C R k r : ℕ) := Fin r → TBot C R k

/-- The number of robots of colour `j` on the node `q`. -/
def countT {C R k r : ℕ} (c : TConfig C R k r) (q : Pos C R) (j : Fin k) : ℕ :=
  ((Finset.univ : Finset (Fin r)).filter fun i => (c i).pos = q ∧ (c i).col = j).card

/-- The colours on the node `q`. -/
def contentT {C R k r : ℕ} (c : TConfig C R k r) (q : Pos C R) : List ℕ :=
  List.ofFn (countT c q)

/-- Is the node `q` occupied? -/
def occT {C R k r : ℕ} (c : TConfig C R k r) (q : Pos C R) : Prop := ∃ i, (c i).pos = q

instance {C R k r : ℕ} (c : TConfig C R k r) (q : Pos C R) : Decidable (occT c q) := by
  unfold occT; infer_instance

/-- **What the robot at the node `p` sees at the offset `o`** (in the world frame): the node at
distance two in a straight line is hidden when the node between is occupied (opacity);
otherwise the colours on the node. -/
def wcell {C R k r : ℕ} (c : TConfig C R k r) (p : Pos C R) (o : ℤ × ℤ) : TCell :=
  if isFar o ∧ occT c (shift p (half o)) then .hidden else .node (contentT c (shift p o))

/-- The neighbourhood `N` seen in the frame `g`: the place `i` of the view shows the world
offset `g (slot i)`. -/
def viewIn (g : Fin 8) (N : ℤ × ℤ → TCell) : Fin 12 → TCell := fun i => N (act g (slot i))

/-- The lexicographic order on count lists. -/
def lexLt : List ℕ → List ℕ → Bool
  | a :: as, b :: bs => decide (a < b) || (decide (a = b) && lexLt as bs)
  | [], _ :: _ => true
  | _, _ => false

/-- The order on contents: a hidden node is larger than any node. -/
def TCell.lt : TCell → TCell → Bool
  | .hidden, _ => false
  | .node _, .hidden => true
  | .node a, .node b => lexLt a b

/-- The lexicographic order on the views (the twelve places in order). -/
def cellsLt : List TCell → List TCell → Bool
  | a :: as, b :: bs => if a = b then cellsLt as bs else a.lt b
  | _, _ => false

/-- The order on views. -/
def viewLt (a b : Fin 12 → TCell) : Bool := cellsLt (List.ofFn a) (List.ofFn b)

/-- One step of the fold that computes the least copy. -/
def better (N : ℤ × ℤ → TCell) (p : (Fin 12 → TCell) × Fin 8) (g : Fin 8) :
    (Fin 12 → TCell) × Fin 8 :=
  if viewLt (viewIn g N) p.1 then (viewIn g N, g) else p

/-- The least copy of the neighbourhood under the frames `F`, with the frame that gives it. -/
def leastOf (N : ℤ × ℤ → TCell) : List (Fin 8) → (Fin 12 → TCell) × Fin 8
  | [] => (viewIn 0 N, 0)
  | g :: rest => rest.foldl (better N) (viewIn g N, g)

/-- **The canonical view** of a neighbourhood under the frames `F`: the least of its copies.
A robot sees only this. -/
def canonF (F : List (Fin 8)) (N : ℤ × ℤ → TCell) : Fin 12 → TCell := (leastOf N F).1

/-- A frame of `F` that realises the canonical view (the first one of the fold). -/
def canonFrame (F : List (Fin 8)) (N : ℤ × ℤ → TCell) : Fin 8 := (leastOf N F).2

/-- A view: own colour, the colours on its node, the canonical neighbourhood. -/
structure TView (k : ℕ) where
  own : Fin k
  self : List ℕ
  nb : Fin 12 → TCell

/-- The view of robot `i`, under the frames `F`. -/
def viewT (F : List (Fin 8)) {C R k r : ℕ} (c : TConfig C R k r) (i : Fin r) : TView k :=
  ⟨(c i).col, contentT c (c i).pos, canonF F (wcell c (c i).pos)⟩

/-- A move: stay, or one step to the neighbour `slot d` of the frame (`d < 4`). -/
inductive TMove where
  | stay
  | step (d : Fin 4)
  deriving DecidableEq

/-- The offset of a move in the frame of the view. -/
def TMove.vec : TMove → ℤ × ℤ
  | .stay => (0, 0)
  | .step d => slot ⟨d.val, by omega⟩

/-- **An algorithm** of the model: a team of `robots` robots with a light of `colours`
colours, a **rule table** on the views (a new colour and a move in the frame of the canonical
view), and a designated start on every torus.  The rule reads nothing but the view, so the
light is the only memory and the robots do not know `C` or `R`. -/
structure TorusAlgo where
  robots : ℕ
  colours : ℕ
  robots_pos : 0 < robots
  colours_pos : 0 < colours
  rule : TView colours → Fin colours × TMove
  start : ∀ C R : ℕ, TConfig C R colours robots

/-- **One FSYNC round**: every robot looks, computes and moves; the scheduler gives robot `i`
the frame `σ i`, which tells which world offset each place of the canonical view stands for. -/
def stepT (F : List (Fin 8)) (alg : TorusAlgo) {C R : ℕ} (σ : Fin alg.robots → Fin 8)
    (c : TConfig C R alg.colours alg.robots) : TConfig C R alg.colours alg.robots := fun i =>
  let a := alg.rule (viewT F c i)
  ⟨shift (c i).pos (act (σ i) a.2.vec), a.1⟩

/-- The FSYNC execution from the designated start, under the scheduler `σ`. -/
def runT (F : List (Fin 8)) (alg : TorusAlgo) (C R : ℕ) (σ : ℕ → Fin alg.robots → Fin 8) :
    ℕ → TConfig C R alg.colours alg.robots
  | 0 => alg.start C R
  | t + 1 => stepT F alg (σ t) (runT F alg C R σ t)

/-- **An admissible scheduler**: in every round, the frame of every robot is in `F` and
realises the canonical view of the robot (when the view is symmetric, the scheduler chooses
among the frames that realise it: the paper's "ambiguous moves"). -/
def AdmissibleT (F : List (Fin 8)) (alg : TorusAlgo) (C R : ℕ)
    (σ : ℕ → Fin alg.robots → Fin 8) : Prop :=
  ∀ t i, σ t i ∈ F ∧
    viewIn (σ t i) (wcell (runT F alg C R σ t) (runT F alg C R σ t i).pos) =
      canonF F (wcell (runT F alg C R σ t) (runT F alg C R σ t i).pos)

/-- **The algorithm solves perpetual exploration of the `C × R` torus** (with exclusivity):
the start puts the robots on distinct nodes, and for every admissible scheduler, no two robots
ever share a node or swap along an edge, and every node is visited at infinitely many rounds. -/
def SolvesTorus (F : List (Fin 8)) (alg : TorusAlgo) (C R : ℕ) : Prop :=
  (∀ i j, (alg.start C R i).pos = (alg.start C R j).pos → i = j) ∧
  ∀ σ, AdmissibleT F alg C R σ →
    (∀ t i j, (runT F alg C R σ t i).pos = (runT F alg C R σ t j).pos → i = j) ∧
    (∀ t i j, i ≠ j → ¬ ((runT F alg C R σ (t + 1) i).pos = (runT F alg C R σ t j).pos ∧
        (runT F alg C R σ (t + 1) j).pos = (runT F alg C R σ t i).pos)) ∧
    (∀ v : Pos C R, ∀ T, ∃ t, T ≤ t ∧ ∃ i, (runT F alg C R σ t i).pos = v)

/-! ### Admissible schedulers exist -/

lemma foldl_inv (F : List (Fin 8)) (N : ℤ × ℤ → TCell) : ∀ (l : List (Fin 8)),
    (∀ g ∈ l, g ∈ F) → ∀ p : (Fin 12 → TCell) × Fin 8, p.2 ∈ F ∧ viewIn p.2 N = p.1 →
      (l.foldl (better N) p).2 ∈ F ∧ viewIn (l.foldl (better N) p).2 N =
        (l.foldl (better N) p).1 := by
  intro l
  induction l with
  | nil => intro _ p hp; exact hp
  | cons g l ih =>
    intro hs p hp
    apply ih (fun τ hτ => hs τ (List.mem_cons_of_mem _ hτ))
    unfold better
    split
    · exact ⟨hs g List.mem_cons_self, rfl⟩
    · exact hp

/-- The canonical frame is a frame of `F` (when `F` is not empty) and realises the canonical
view. -/
lemma canonFrame_spec (F : List (Fin 8)) (hF : F ≠ []) (N : ℤ × ℤ → TCell) :
    canonFrame F N ∈ F ∧ viewIn (canonFrame F N) N = canonF F N := by
  obtain ⟨g, rest, rfl⟩ : ∃ g rest, F = g :: rest := by
    cases F with
    | nil => exact absurd rfl hF
    | cons g rest => exact ⟨g, rest, rfl⟩
  have h := foldl_inv (g :: rest) N rest (fun τ hτ => List.mem_cons_of_mem _ hτ)
    (viewIn g N, g) ⟨List.mem_cons_self, rfl⟩
  exact ⟨h.1, h.2⟩

/-- The execution under the canonical frames. -/
def crunT (F : List (Fin 8)) (alg : TorusAlgo) (C R : ℕ) :
    ℕ → TConfig C R alg.colours alg.robots
  | 0 => alg.start C R
  | t + 1 => stepT F alg (fun i => canonFrame F (wcell (crunT F alg C R t)
      (crunT F alg C R t i).pos)) (crunT F alg C R t)

/-- The canonical scheduler. -/
def canonSched (F : List (Fin 8)) (alg : TorusAlgo) (C R : ℕ) :
    ℕ → Fin alg.robots → Fin 8 :=
  fun t i => canonFrame F (wcell (crunT F alg C R t) (crunT F alg C R t i).pos)

lemma runT_canon (F : List (Fin 8)) (alg : TorusAlgo) (C R : ℕ) :
    ∀ t, runT F alg C R (canonSched F alg C R) t = crunT F alg C R t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show stepT F alg (canonSched F alg C R t) (runT F alg C R (canonSched F alg C R) t) = _
    rw [ih]; rfl

/-- **Every algorithm has an admissible scheduler** (for a non-empty set of frames), so
`SolvesTorus` is not vacuous. -/
theorem canonSched_admissible (F : List (Fin 8)) (hF : F ≠ []) (alg : TorusAlgo) (C R : ℕ) :
    AdmissibleT F alg C R (canonSched F alg C R) := by
  intro t i
  rw [runT_canon]
  exact canonFrame_spec F hF _

/-! ## The assemblers -/

/-- The instances: the `C × R` tori, `C, R ≥ 3`. -/
def TorusWorld : Type := {CR : ℕ × ℕ // 3 ≤ CR.1 ∧ 3 ≤ CR.2}

/-- **The model of the paper with visibility `φ = 2` and the frames `F`**, with the
assumptions `asm` of a variant: every torus, every algorithm; an algorithm of `k` robots
admits the tori whose sides are at least `2k + 1` (`kφ + 1`). -/
def paperTorusModel (asm : Assumptions) (F : List (Fin 8)) : Model where
  assumptions := asm
  World := TorusWorld
  Algo := TorusAlgo
  goal alg w := SolvesTorus F alg w.1.1 w.1.2
  Solves alg w := SolvesTorus F alg w.1.1 w.1.2
  team _ := 0
  size w := w.1.1 * w.1.2
  edges w := 2 * (w.1.1 * w.1.2)
  degree _ := 4
  agents alg := alg.robots
  colours alg := alg.colours
  bits _ _ := 0
  time _ _ := 0
  admits alg w := 2 * alg.robots + 1 ≤ w.1.1 ∧ 2 * alg.robots + 1 ≤ w.1.2

end MobilityMatters.Assemble.LuminousTorus

#print axioms MobilityMatters.Assemble.LuminousTorus.canonSched_admissible
