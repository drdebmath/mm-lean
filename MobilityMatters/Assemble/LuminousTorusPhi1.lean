module

public import MobilityMatters.Assemble.LuminousTorus

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# The assembler of the luminous torus variants of `exploration-luminous` with `φ = 1`

The survey's variants "Tori, FSYNC, perpetual, no chirality, `φ = 1`" (`torus-fsync-perpetual`)
and "Tori, FSYNC, perpetual, chirality, `φ = 1`" (`torus-fsync-perpetual-chirality`), on the
model of Darwich, Ulucan, Bramas, Lamani, Durand and Lafourcade (*Perpetual torus exploration
by myopic luminous robots*, TCS 2023, Section 3), as `Model`s.  This is the sibling of
`Assemble/LuminousTorus.lean` (`φ = 2`), whose geometry, robots, configurations and node
contents it reuses (`act`, `slot`, `Pos`, `shift`, `TCell`, `TBot`, `TConfig`, `contentT`,
`wcell`, `TMove`, the order `cellsLt`); only the view changes.

* **Instances** (`TorusWorld`): the `C × R` tori, `C, R ≥ 3`.  An algorithm of `k` robots
  **admits** the tori whose sides are both at least `k φ + 1 = k + 1` (the paper's assumption,
  recorded by the survey in the results of the variants: "torus with both sides at least
  `kφ + 1`"; the paper proves `A₁` on the tori with `C, R ≥ 4`).
* **Algorithms** (`TorusAlgo`): a team of `robots ≥ 1` robots with a light of `colours ≥ 1`
  colours and no other memory, a **rule table** on the views (a new colour and a move in the
  frame of the canonical view), and a **designated start** on every torus.  The rule reads only
  the view, so the robots do not know `C` or `R`.
* **The view** (`φ = 1`, `viewT`): the own colour, the colours on the robot's node, and the
  contents of the **four neighbours** (east, north, west, south: the nodes at distance one),
  each the multiset of the colours on it.  A neighbour is never hidden (opacity only matters at
  distance two), so `wcell` shows its content.
* **Frames.**  The scheduler picks, for every robot in every round, a frame among a set `F` of
  symmetries of the square; the canonical view is the least copy of the four neighbours under
  the frames of `F` (`canonF`), and an admissible scheduler gives every robot a frame of `F`
  that realises it (`AdmissibleT`).  **No chirality, self-inconsistent robots**: `F` is the
  eight symmetries (`allFrames`); **chirality**: `F` is the four rotations (`rotFrames`).
* **FSYNC** (`stepT`, `runT`), **exclusivity and perpetual exploration** (`SolvesTorus`), as in
  `Assemble/LuminousTorus.lean`.
* **Measures**: the team (`agents`) and the number of colours (`colours`).

`canonSched_admissible`: every algorithm has an admissible scheduler, so `SolvesTorus` is not
vacuous.
-/

namespace MobilityMatters.Assemble.LuminousTorusPhi1

open MobilityMatters.Formalization
open MobilityMatters.Assemble.LuminousTorus (act allFrames rotFrames slot Pos shift TCell TBot
  TConfig countT contentT occT wcell TMove cellsLt TorusWorld)

/-- The four neighbours, as offsets: east, north, west, south (the first four slots of the
`φ = 2` view). -/
def nb4 (i : Fin 4) : ℤ × ℤ := slot ⟨i.val, by omega⟩

/-- The four neighbours `N` seen in the frame `g`: the place `i` of the view shows the world
offset `g (nb4 i)`. -/
def viewIn (g : Fin 8) (N : ℤ × ℤ → TCell) : Fin 4 → TCell := fun i => N (act g (nb4 i))

/-- The order on views (the four places in order). -/
def viewLt (a b : Fin 4 → TCell) : Bool := cellsLt (List.ofFn a) (List.ofFn b)

/-- One step of the fold that computes the least copy. -/
def better (N : ℤ × ℤ → TCell) (p : (Fin 4 → TCell) × Fin 8) (g : Fin 8) :
    (Fin 4 → TCell) × Fin 8 :=
  if viewLt (viewIn g N) p.1 then (viewIn g N, g) else p

/-- The least copy of the four neighbours under the frames `F`, with the frame that gives it. -/
def leastOf (N : ℤ × ℤ → TCell) : List (Fin 8) → (Fin 4 → TCell) × Fin 8
  | [] => (viewIn 0 N, 0)
  | g :: rest => rest.foldl (better N) (viewIn g N, g)

/-- **The canonical view** of the four neighbours under the frames `F`: the least of its
copies.  A robot sees only this. -/
def canonF (F : List (Fin 8)) (N : ℤ × ℤ → TCell) : Fin 4 → TCell := (leastOf N F).1

/-- A frame of `F` that realises the canonical view (the first one of the fold). -/
def canonFrame (F : List (Fin 8)) (N : ℤ × ℤ → TCell) : Fin 8 := (leastOf N F).2

/-- A view at `φ = 1`: own colour, the colours on its node, the canonical four neighbours. -/
structure TView (k : ℕ) where
  own : Fin k
  self : List ℕ
  nb : Fin 4 → TCell

/-- The view of robot `i`, under the frames `F`. -/
def viewT (F : List (Fin 8)) {C R k r : ℕ} (c : TConfig C R k r) (i : Fin r) : TView k :=
  ⟨(c i).col, contentT c (c i).pos, canonF F (wcell c (c i).pos)⟩

/-- **An algorithm** of the model with `φ = 1`: a team of `robots` robots with a light of
`colours` colours, a rule table on the views, and a designated start on every torus. -/
structure TorusAlgo where
  robots : ℕ
  colours : ℕ
  robots_pos : 0 < robots
  colours_pos : 0 < colours
  rule : TView colours → Fin colours × TMove
  start : ∀ C R : ℕ, TConfig C R colours robots

/-- **One FSYNC round**: the scheduler gives robot `i` the frame `σ i`. -/
def stepT (F : List (Fin 8)) (alg : TorusAlgo) {C R : ℕ} (σ : Fin alg.robots → Fin 8)
    (c : TConfig C R alg.colours alg.robots) : TConfig C R alg.colours alg.robots := fun i =>
  let a := alg.rule (viewT F c i)
  ⟨shift (c i).pos (act (σ i) a.2.vec), a.1⟩

/-- The FSYNC execution from the designated start, under the scheduler `σ`. -/
def runT (F : List (Fin 8)) (alg : TorusAlgo) (C R : ℕ) (σ : ℕ → Fin alg.robots → Fin 8) :
    ℕ → TConfig C R alg.colours alg.robots
  | 0 => alg.start C R
  | t + 1 => stepT F alg (σ t) (runT F alg C R σ t)

/-- **An admissible scheduler**: in every round, the frame of every robot is in `F` and realises
the canonical view of its four neighbours. -/
def AdmissibleT (F : List (Fin 8)) (alg : TorusAlgo) (C R : ℕ)
    (σ : ℕ → Fin alg.robots → Fin 8) : Prop :=
  ∀ t i, σ t i ∈ F ∧
    viewIn (σ t i) (wcell (runT F alg C R σ t) (runT F alg C R σ t i).pos) =
      canonF F (wcell (runT F alg C R σ t) (runT F alg C R σ t i).pos)

/-- **The algorithm solves perpetual exploration of the `C × R` torus** (with exclusivity). -/
def SolvesTorus (F : List (Fin 8)) (alg : TorusAlgo) (C R : ℕ) : Prop :=
  (∀ i j, (alg.start C R i).pos = (alg.start C R j).pos → i = j) ∧
  ∀ σ, AdmissibleT F alg C R σ →
    (∀ t i j, (runT F alg C R σ t i).pos = (runT F alg C R σ t j).pos → i = j) ∧
    (∀ t i j, i ≠ j → ¬ ((runT F alg C R σ (t + 1) i).pos = (runT F alg C R σ t j).pos ∧
        (runT F alg C R σ (t + 1) j).pos = (runT F alg C R σ t i).pos)) ∧
    (∀ v : Pos C R, ∀ T, ∃ t, T ≤ t ∧ ∃ i, (runT F alg C R σ t i).pos = v)

/-! ### Admissible schedulers exist -/

lemma foldl_inv (F : List (Fin 8)) (N : ℤ × ℤ → TCell) : ∀ (l : List (Fin 8)),
    (∀ g ∈ l, g ∈ F) → ∀ p : (Fin 4 → TCell) × Fin 8, p.2 ∈ F ∧ viewIn p.2 N = p.1 →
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

/-- **The model of the paper with visibility `φ = 1` and the frames `F`**, with the
assumptions `asm` of a variant: every torus, every algorithm; an algorithm of `k` robots
admits the tori whose sides are at least `k + 1` (`kφ + 1`). -/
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
  admits alg w := alg.robots + 1 ≤ w.1.1 ∧ alg.robots + 1 ≤ w.1.2

end MobilityMatters.Assemble.LuminousTorusPhi1

#print axioms MobilityMatters.Assemble.LuminousTorusPhi1.canonSched_admissible
